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

def q11EdgeS005G009082P04U : Rat := ((47909170117651431611 : Rat) / 168657192715339445000)
def q11EdgeS005G009082P04LogArgument : Rat := ((39385903567183282352282967600117810055321 : Rat) / 28445248654619148752787401572908025000000)
def q11EdgeS005G009082P04AtanArgument : Rat := ((47909170117651431611 : Rat) / 192589239018750000000)
theorem q11EdgeS005G009082P04U_exact : q11EdgeS005G009082X - pinnedEdge 4 = q11EdgeS005G009082P04U := by
  have hBridge1 : q11EdgeS005G009082X = N3.frac (174402064654156015361) (168657192715339445000) := by simp only [q11EdgeS005G009082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (168657192715339445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (168657192715339445000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((174402064654156015361 : Int) * 32 - (24 : Int) * 168657192715339445000) * (168657192715339445000 : Int) = (47909170117651431611 : Int) * 168657192715339445000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G009082X - pinnedEdge 4) = N3.frac (47909170117651431611) (168657192715339445000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G009082P04U = N3.frac (47909170117651431611) (168657192715339445000) := by simp only [q11EdgeS005G009082P04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (168657192715339445000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (168657192715339445000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (47909170117651431611 : Int) * 168657192715339445000 = (47909170117651431611 : Int) * 168657192715339445000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G009082X - pinnedEdge 4) = q11EdgeS005G009082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G009082P04LogArgument_exact : q11EdgeS005G009082P04U ^ 2 + q11EdgeS005G009082Y ^ 2 = q11EdgeS005G009082P04LogArgument := by
  have hBridge1 : q11EdgeS005G009082P04U = N3.frac (47909170117651431611) (168657192715339445000) := by simp only [q11EdgeS005G009082P04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (168657192715339445000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (168657192715339445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (28445248654619148752787401572908025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (47909170117651431611 : Int) * (47909170117651431611 : Int) * (28445248654619148752787401572908025000000 : Int) = (2295288581362064889431405100117810055321 : Int) * 168657192715339445000 * 168657192715339445000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G009082P04U * q11EdgeS005G009082P04U) = N3.frac (2295288581362064889431405100117810055321) (28445248654619148752787401572908025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082P04U ^ 2) = (q11EdgeS005G009082P04U * q11EdgeS005G009082P04U) := pow_two q11EdgeS005G009082P04U
  have hBridge8 : (q11EdgeS005G009082P04U ^ 2) = N3.frac (2295288581362064889431405100117810055321) (28445248654619148752787401572908025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((2295288581362064889431405100117810055321 : Int) * 1137809946184765950111496062916321 + (1483624599432848698514062500000000 : Int) * 28445248654619148752787401572908025000000) * (28445248654619148752787401572908025000000 : Int) = (39385903567183282352282967600117810055321 : Int) * 28445248654619148752787401572908025000000 * 1137809946184765950111496062916321 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G009082P04U ^ 2) + (q11EdgeS005G009082Y ^ 2)) = N3.frac (39385903567183282352282967600117810055321) (28445248654619148752787401572908025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G009082P04LogArgument = N3.frac (39385903567183282352282967600117810055321) (28445248654619148752787401572908025000000) := by simp only [q11EdgeS005G009082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (28445248654619148752787401572908025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (28445248654619148752787401572908025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (39385903567183282352282967600117810055321 : Int) * 28445248654619148752787401572908025000000 = (39385903567183282352282967600117810055321 : Int) * 28445248654619148752787401572908025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G009082P04U ^ 2) + (q11EdgeS005G009082Y ^ 2)) = q11EdgeS005G009082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G009082P04AtanArgument_exact : q11EdgeS005G009082P04U / q11EdgeS005G009082Y = q11EdgeS005G009082P04AtanArgument := by
  have hBridge1 : q11EdgeS005G009082P04U = N3.frac (47909170117651431611) (168657192715339445000) := by simp only [q11EdgeS005G009082P04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G009082Y = N3.frac (38517847803750000) (33731438543067889) := by simp only [q11EdgeS005G009082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (168657192715339445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (33731438543067889 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (192589239018750000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (38517847803750000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (47909170117651431611 : Int) * 33731438543067889 * (192589239018750000000 : Int) = (47909170117651431611 : Int) * 168657192715339445000 * (38517847803750000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G009082P04U / q11EdgeS005G009082Y) = N3.frac (47909170117651431611) (192589239018750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G009082P04AtanArgument = N3.frac (47909170117651431611) (192589239018750000000) := by simp only [q11EdgeS005G009082P04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (192589239018750000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (192589239018750000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (47909170117651431611 : Int) * 192589239018750000000 = (47909170117651431611 : Int) * 192589239018750000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G009082P04U / q11EdgeS005G009082Y) = q11EdgeS005G009082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G009082P04LogK : Int := 1
def q11EdgeS005G009082P04LogDown : Rat := ((380601866663 : Rat) / 549755813888)
def q11EdgeS005G009082P04LogUp : Rat := ((761203733327 : Rat) / 1099511627776)
def q11EdgeS005G009082P04LogY : Rat := ((-169153947225 : Rat) / 930357680551)
theorem q11EdgeS005G009082P04LogK_exact : logRed q11EdgeS005G009082P04LogArgument = q11EdgeS005G009082P04LogK := by
  have hBridge1 : q11EdgeS005G009082P04LogArgument = N3.frac (39385903567183282352282967600117810055321) (28445248654619148752787401572908025000000) := by simp only [q11EdgeS005G009082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (28445248654619148752787401572908025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-1965488444927618280483130202458131960919 : Int) * 39385903567183282352282967600117810055321 + (2721457607710572279397043509350736713344 : Int) * 28445248654619148752787401572908025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G009082P04LogArgument.num = (39385903567183282352282967600117810055321 : Int) ∧ q11EdgeS005G009082P04LogArgument.den = (28445248654619148752787401572908025000000 : Nat) := N3.canonical hInt2 (-1965488444927618280483130202458131960919) (2721457607710572279397043509350736713344) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 134 ≤ 39385903567183282352282967600117810055321 := by decide +kernel
  have hInt6 : (39385903567183282352282967600117810055321 : Nat) < 2 ^ (134 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 39385903567183282352282967600117810055321 = 134 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 28445248654619148752787401572908025000000 := by decide +kernel
  have hInt9 : (28445248654619148752787401572908025000000 : Nat) < 2 ^ (134 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 28445248654619148752787401572908025000000 = 134 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (28445248654619148752787401572908025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (28445248654619148752787401572908025000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (39385903567183282352282967600117810055321 : Int) * 1 * (28445248654619148752787401572908025000000 : Int) = (39385903567183282352282967600117810055321 : Int) * 28445248654619148752787401572908025000000 * (1 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G009082P04LogArgument / pow2z (0 : Int)) = N3.frac (39385903567183282352282967600117810055321) (28445248654619148752787401572908025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (3 : Int) := by decide +kernel
  have hInt40 : 0 < (28445248654619148752787401572908025000000 : Int) := by decide +kernel
  have hInt41 : (4 : Int) * 28445248654619148752787401572908025000000 < (39385903567183282352282967600117810055321 : Int) * 3 := by decide +kernel
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS005G009082P04LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (134 : Int) - 134 = 0 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G009082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G009082P04LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 39385903567183282352282967600117810055321 : Int) - (Nat.log2 28445248654619148752787401572908025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS005G009082P04LogArgument (0) he hBridge42
theorem q11EdgeS005G009082P04LogDown_exact : rdn (q11EdgeS005G009082P04LogArgument / pow2z q11EdgeS005G009082P04LogK) = q11EdgeS005G009082P04LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G009082P04LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G009082P04LogK]
  have hBridge8 : pow2z q11EdgeS005G009082P04LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G009082P04LogArgument = N3.frac (39385903567183282352282967600117810055321) (28445248654619148752787401572908025000000) := by simp only [q11EdgeS005G009082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (28445248654619148752787401572908025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (56890497309238297505574803145816050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (39385903567183282352282967600117810055321 : Int) * 1 * (56890497309238297505574803145816050000000 : Int) = (39385903567183282352282967600117810055321 : Int) * 28445248654619148752787401572908025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G009082P04LogArgument / pow2z q11EdgeS005G009082P04LogK) = N3.frac (39385903567183282352282967600117810055321) (56890497309238297505574803145816050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (56890497309238297505574803145816050000000 : Nat) := by decide +kernel
  have hInt17 : (761203733326 : Int) * 56890497309238297505574803145816050000000 ≤ (39385903567183282352282967600117810055321 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (39385903567183282352282967600117810055321 : Int) * 1099511627776 < ((761203733326 : Int)+1) * 56890497309238297505574803145816050000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G009082P04LogArgument / pow2z q11EdgeS005G009082P04LogK)) = N3.frac (761203733326) 1099511627776 := root129_rdn_cert (761203733326 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G009082P04LogDown = N3.frac (380601866663) (549755813888) := by simp only [q11EdgeS005G009082P04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (761203733326 : Int) * 549755813888 = (380601866663 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G009082P04LogArgument / pow2z q11EdgeS005G009082P04LogK)) = q11EdgeS005G009082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G009082P04LogUp_exact : rup (q11EdgeS005G009082P04LogArgument / pow2z q11EdgeS005G009082P04LogK) = q11EdgeS005G009082P04LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G009082P04LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G009082P04LogK]
  have hBridge8 : pow2z q11EdgeS005G009082P04LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G009082P04LogArgument = N3.frac (39385903567183282352282967600117810055321) (28445248654619148752787401572908025000000) := by simp only [q11EdgeS005G009082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (28445248654619148752787401572908025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (56890497309238297505574803145816050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (39385903567183282352282967600117810055321 : Int) * 1 * (56890497309238297505574803145816050000000 : Int) = (39385903567183282352282967600117810055321 : Int) * 28445248654619148752787401572908025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G009082P04LogArgument / pow2z q11EdgeS005G009082P04LogK) = N3.frac (39385903567183282352282967600117810055321) (56890497309238297505574803145816050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (56890497309238297505574803145816050000000 : Nat) := by decide +kernel
  have hInt17 : ((761203733327 : Int)-1) * 56890497309238297505574803145816050000000 < (39385903567183282352282967600117810055321 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (39385903567183282352282967600117810055321 : Int) * 1099511627776 ≤ (761203733327 : Int) * 56890497309238297505574803145816050000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G009082P04LogArgument / pow2z q11EdgeS005G009082P04LogK)) = N3.frac (761203733327) 1099511627776 := root129_rup_cert (761203733327 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G009082P04LogUp = N3.frac (761203733327) (1099511627776) := by simp only [q11EdgeS005G009082P04LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (761203733327 : Int) * 1099511627776 = (761203733327 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G009082P04LogArgument / pow2z q11EdgeS005G009082P04LogK)) = q11EdgeS005G009082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G009082P04LogY_exact : logCoordinate q11EdgeS005G009082P04LogDown = q11EdgeS005G009082P04LogY := by
  have hBridge1 : q11EdgeS005G009082P04LogDown = N3.frac (380601866663) (549755813888) := by simp only [q11EdgeS005G009082P04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((380601866663 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-169153947225 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G009082P04LogDown - (1 : Rat)) = N3.frac (-169153947225) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((380601866663 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (930357680551 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G009082P04LogDown + (1 : Rat)) = N3.frac (930357680551) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (930357680551 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (930357680551 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-169153947225 : Int) * 549755813888 * (930357680551 : Int) = (-169153947225 : Int) * 549755813888 * (930357680551 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G009082P04LogDown - (1 : Rat)) / (q11EdgeS005G009082P04LogDown + (1 : Rat))) = N3.frac (-169153947225) (930357680551) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G009082P04LogDown = ((q11EdgeS005G009082P04LogDown - (1 : Rat)) / (q11EdgeS005G009082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G009082P04LogDown = N3.frac (-169153947225) (930357680551) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G009082P04LogY = N3.frac (-169153947225) (930357680551) := by simp only [q11EdgeS005G009082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (930357680551 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (930357680551 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-169153947225 : Int) * 930357680551 = (-169153947225 : Int) * 930357680551 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G009082P04LogDown = q11EdgeS005G009082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G009082P04LogH0 : Rat := ((37830812831435995788652546746283140574648225257090340162368289691604828105990192935277337343478448648330426012087198335452 : Rat) / 37410214478452587829070265126883833558754801789727528031422279278383508377199528288254568876979259296298082510907149686077)
def q11EdgeS005G009082P04LogH1 : Rat := ((44098574330808377461337045704066601208582919808066250001389965037344614119441703563943579717480877 : Rat) / 129661654279598892659023898365210136326016546339148264636333871872725221632278640065086119203726631)
def q11EdgeS005G009082P04LogH2 : Rat := ((51143485404245025068085045663803961862064625931998027769297814707693523552 : Rat) / 249666580592516302181631966736417176029233238668811044254890581131120258385)
def q11EdgeS005G009082P04LogH3 : Rat := ((8458860227990437333901419110679969384719108026711 : Rat) / 57688668383340573039101472985650917137186106114477)
def q11EdgeS005G009082P04LogH4 : Rat := ((9778737072118784967105236 : Rat) / 85690975962263419802696499)
def q11EdgeS005G009082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G009082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G009082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G009082P04LogP1 : Rat := ((28613057861798085200625 : Rat) / 865565413760236563663601)
def q11EdgeS005G009082P04LogP2 : Rat := ((818707080202605211368618776713706646500390625 : Rat) / 749203485497929519988330817995466456327092287201)
def q11EdgeS005G009082P04LogP3 : Rat := ((23425713057700908520187028203523122355338650759386613331093994140625 : Rat) / 648484624915626758913329783730953703972034386152755959103611899041870801)
def q11EdgeS005G009082P04LogP4 : Rat := ((670281283173875042025818236306624220271018700864787625742548278677583545567578277587890625 : Rat) / 561305862682246288567203023226017906173231802333975171585860917197944682390816623658381468414401)
def q11EdgeS005G009082P04LogP5 : Rat := ((19178797139134353873425548350984265205751223039108699224601147880676409610573795015923533505228576755523681640625 : Rat) / 485846941278605036741172274375114721542270153113344519888601029589396212690902964782526868532198172679195876765027918001)
def q11EdgeS005G009082P04LogP6 : Rat := ((548764032261738848995706902092268491244424730002483648524964667398660221047039400125732945853328371043658012305361862242221832275390625 : Rat) / 420532308751961125794870988419666602322423913120723309919208467279934679614336675872814291595342982453634301697366108344769145410275361976381601)
theorem q11EdgeS005G009082P04LogH6_exact : hsum (q11EdgeS005G009082P04LogY ^ 2) 6 0 = q11EdgeS005G009082P04LogH6 := by
  have hBridge1 : q11EdgeS005G009082P04LogY = N3.frac (-169153947225) (930357680551) := by simp only [q11EdgeS005G009082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (930357680551 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (930357680551 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (865565413760236563663601 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-169153947225 : Int) * (-169153947225 : Int) * (865565413760236563663601 : Int) = (28613057861798085200625 : Int) * 930357680551 * 930357680551 := by decide +kernel
  have hBridge6 : (q11EdgeS005G009082P04LogY * q11EdgeS005G009082P04LogY) = N3.frac (28613057861798085200625) (865565413760236563663601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082P04LogY ^ 2) = (q11EdgeS005G009082P04LogY * q11EdgeS005G009082P04LogY) := pow_two q11EdgeS005G009082P04LogY
  have hBridge8 : (q11EdgeS005G009082P04LogY ^ 2) = N3.frac (28613057861798085200625) (865565413760236563663601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G009082P04LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G009082P04LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G009082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G009082P04LogH5_exact : hsum (q11EdgeS005G009082P04LogY ^ 2) 5 1 = q11EdgeS005G009082P04LogH5 := by
  have hBridge1 : q11EdgeS005G009082P04LogY = N3.frac (-169153947225) (930357680551) := by simp only [q11EdgeS005G009082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (930357680551 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (930357680551 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (865565413760236563663601 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-169153947225 : Int) * (-169153947225 : Int) * (865565413760236563663601 : Int) = (28613057861798085200625 : Int) * 930357680551 * 930357680551 := by decide +kernel
  have hBridge6 : (q11EdgeS005G009082P04LogY * q11EdgeS005G009082P04LogY) = N3.frac (28613057861798085200625) (865565413760236563663601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082P04LogY ^ 2) = (q11EdgeS005G009082P04LogY * q11EdgeS005G009082P04LogY) := pow_two q11EdgeS005G009082P04LogY
  have hBridge8 : (q11EdgeS005G009082P04LogY ^ 2) = N3.frac (28613057861798085200625) (865565413760236563663601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G009082P04LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G009082P04LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G009082P04LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G009082P04LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (865565413760236563663601 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (28613057861798085200625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 865565413760236563663601 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G009082P04LogY ^ 2) * q11EdgeS005G009082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G009082P04LogY ^ 2) * q11EdgeS005G009082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G009082P04LogY ^ 2) * q11EdgeS005G009082P04LogH6)) = q11EdgeS005G009082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G009082P04LogY ^ 2) 5 0 q11EdgeS005G009082P04LogH6 q11EdgeS005G009082P04LogH5 q11EdgeS005G009082P04LogH6_exact hBridge32
theorem q11EdgeS005G009082P04LogH4_exact : hsum (q11EdgeS005G009082P04LogY ^ 2) 4 2 = q11EdgeS005G009082P04LogH4 := by
  have hBridge1 : q11EdgeS005G009082P04LogY = N3.frac (-169153947225) (930357680551) := by simp only [q11EdgeS005G009082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (930357680551 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (930357680551 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (865565413760236563663601 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-169153947225 : Int) * (-169153947225 : Int) * (865565413760236563663601 : Int) = (28613057861798085200625 : Int) * 930357680551 * 930357680551 := by decide +kernel
  have hBridge6 : (q11EdgeS005G009082P04LogY * q11EdgeS005G009082P04LogY) = N3.frac (28613057861798085200625) (865565413760236563663601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082P04LogY ^ 2) = (q11EdgeS005G009082P04LogY * q11EdgeS005G009082P04LogY) := pow_two q11EdgeS005G009082P04LogY
  have hBridge8 : (q11EdgeS005G009082P04LogY ^ 2) = N3.frac (28613057861798085200625) (865565413760236563663601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G009082P04LogH4 = N3.frac (9778737072118784967105236) (85690975962263419802696499) := by simp only [q11EdgeS005G009082P04LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G009082P04LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G009082P04LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (865565413760236563663601 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (9521219551362602200299611 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (28613057861798085200625 : Int) * (1 : Int) * (9521219551362602200299611 : Int) = (28613057861798085200625 : Int) * 865565413760236563663601 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G009082P04LogY ^ 2) * q11EdgeS005G009082P04LogH5) = N3.frac (28613057861798085200625) (9521219551362602200299611) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (9521219551362602200299611 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (85690975962263419802696499 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 9521219551362602200299611 + (28613057861798085200625 : Int) * 9) * (85690975962263419802696499 : Int) = (9778737072118784967105236 : Int) * 9 * 9521219551362602200299611 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G009082P04LogY ^ 2) * q11EdgeS005G009082P04LogH5)) = N3.frac (9778737072118784967105236) (85690975962263419802696499) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (85690975962263419802696499 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (85690975962263419802696499 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (9778737072118784967105236 : Int) * 85690975962263419802696499 = (9778737072118784967105236 : Int) * 85690975962263419802696499 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G009082P04LogY ^ 2) * q11EdgeS005G009082P04LogH5)) = q11EdgeS005G009082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G009082P04LogY ^ 2) 4 1 q11EdgeS005G009082P04LogH5 q11EdgeS005G009082P04LogH4 q11EdgeS005G009082P04LogH5_exact hBridge32
theorem q11EdgeS005G009082P04LogH3_exact : hsum (q11EdgeS005G009082P04LogY ^ 2) 3 3 = q11EdgeS005G009082P04LogH3 := by
  have hBridge1 : q11EdgeS005G009082P04LogY = N3.frac (-169153947225) (930357680551) := by simp only [q11EdgeS005G009082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (930357680551 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (930357680551 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (865565413760236563663601 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-169153947225 : Int) * (-169153947225 : Int) * (865565413760236563663601 : Int) = (28613057861798085200625 : Int) * 930357680551 * 930357680551 := by decide +kernel
  have hBridge6 : (q11EdgeS005G009082P04LogY * q11EdgeS005G009082P04LogY) = N3.frac (28613057861798085200625) (865565413760236563663601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082P04LogY ^ 2) = (q11EdgeS005G009082P04LogY * q11EdgeS005G009082P04LogY) := pow_two q11EdgeS005G009082P04LogY
  have hBridge8 : (q11EdgeS005G009082P04LogY ^ 2) = N3.frac (28613057861798085200625) (865565413760236563663601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G009082P04LogH3 = N3.frac (8458860227990437333901419110679969384719108026711) (57688668383340573039101472985650917137186106114477) := by simp only [q11EdgeS005G009082P04LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G009082P04LogH4 = N3.frac (9778737072118784967105236) (85690975962263419802696499) := by simp only [q11EdgeS005G009082P04LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (865565413760236563663601 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (85690975962263419802696499 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (8241238340477224719871638997950131019598015159211 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (28613057861798085200625 : Int) * (9778737072118784967105236 : Int) * (8241238340477224719871638997950131019598015159211 : Int) = (31088841073316087718540016104262623588727552500 : Int) * 865565413760236563663601 * 85690975962263419802696499 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G009082P04LogY ^ 2) * q11EdgeS005G009082P04LogH4) = N3.frac (31088841073316087718540016104262623588727552500) (8241238340477224719871638997950131019598015159211) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (8241238340477224719871638997950131019598015159211 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (57688668383340573039101472985650917137186106114477 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 8241238340477224719871638997950131019598015159211 + (31088841073316087718540016104262623588727552500 : Int) * 7) * (57688668383340573039101472985650917137186106114477 : Int) = (8458860227990437333901419110679969384719108026711 : Int) * 7 * 8241238340477224719871638997950131019598015159211 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G009082P04LogY ^ 2) * q11EdgeS005G009082P04LogH4)) = N3.frac (8458860227990437333901419110679969384719108026711) (57688668383340573039101472985650917137186106114477) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (57688668383340573039101472985650917137186106114477 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (57688668383340573039101472985650917137186106114477 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8458860227990437333901419110679969384719108026711 : Int) * 57688668383340573039101472985650917137186106114477 = (8458860227990437333901419110679969384719108026711 : Int) * 57688668383340573039101472985650917137186106114477 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G009082P04LogY ^ 2) * q11EdgeS005G009082P04LogH4)) = q11EdgeS005G009082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G009082P04LogY ^ 2) 3 2 q11EdgeS005G009082P04LogH4 q11EdgeS005G009082P04LogH3 q11EdgeS005G009082P04LogH4_exact hBridge32
theorem q11EdgeS005G009082P04LogH2_exact : hsum (q11EdgeS005G009082P04LogY ^ 2) 2 4 = q11EdgeS005G009082P04LogH2 := by
  have hBridge1 : q11EdgeS005G009082P04LogY = N3.frac (-169153947225) (930357680551) := by simp only [q11EdgeS005G009082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (930357680551 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (930357680551 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (865565413760236563663601 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-169153947225 : Int) * (-169153947225 : Int) * (865565413760236563663601 : Int) = (28613057861798085200625 : Int) * 930357680551 * 930357680551 := by decide +kernel
  have hBridge6 : (q11EdgeS005G009082P04LogY * q11EdgeS005G009082P04LogY) = N3.frac (28613057861798085200625) (865565413760236563663601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082P04LogY ^ 2) = (q11EdgeS005G009082P04LogY * q11EdgeS005G009082P04LogY) := pow_two q11EdgeS005G009082P04LogY
  have hBridge8 : (q11EdgeS005G009082P04LogY ^ 2) = N3.frac (28613057861798085200625) (865565413760236563663601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G009082P04LogH2 = N3.frac (51143485404245025068085045663803961862064625931998027769297814707693523552) (249666580592516302181631966736417176029233238668811044254890581131120258385) := by simp only [q11EdgeS005G009082P04LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G009082P04LogH3 = N3.frac (8458860227990437333901419110679969384719108026711) (57688668383340573039101472985650917137186106114477) := by simp only [q11EdgeS005G009082P04LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (865565413760236563663601 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (57688668383340573039101472985650917137186106114477 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (49933316118503260436326393347283435205846647733762208850978116226224051677 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (28613057861798085200625 : Int) * (8458860227990437333901419110679969384719108026711 : Int) * (49933316118503260436326393347283435205846647733762208850978116226224051677 : Int) = (242033857148352926351730463304105331243595639647163783663939696293894375 : Int) * 865565413760236563663601 * 57688668383340573039101472985650917137186106114477 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G009082P04LogY ^ 2) * q11EdgeS005G009082P04LogH3) = N3.frac (242033857148352926351730463304105331243595639647163783663939696293894375) (49933316118503260436326393347283435205846647733762208850978116226224051677) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (49933316118503260436326393347283435205846647733762208850978116226224051677 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (249666580592516302181631966736417176029233238668811044254890581131120258385 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 49933316118503260436326393347283435205846647733762208850978116226224051677 + (242033857148352926351730463304105331243595639647163783663939696293894375 : Int) * 5) * (249666580592516302181631966736417176029233238668811044254890581131120258385 : Int) = (51143485404245025068085045663803961862064625931998027769297814707693523552 : Int) * 5 * 49933316118503260436326393347283435205846647733762208850978116226224051677 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G009082P04LogY ^ 2) * q11EdgeS005G009082P04LogH3)) = N3.frac (51143485404245025068085045663803961862064625931998027769297814707693523552) (249666580592516302181631966736417176029233238668811044254890581131120258385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (249666580592516302181631966736417176029233238668811044254890581131120258385 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (249666580592516302181631966736417176029233238668811044254890581131120258385 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (51143485404245025068085045663803961862064625931998027769297814707693523552 : Int) * 249666580592516302181631966736417176029233238668811044254890581131120258385 = (51143485404245025068085045663803961862064625931998027769297814707693523552 : Int) * 249666580592516302181631966736417176029233238668811044254890581131120258385 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G009082P04LogY ^ 2) * q11EdgeS005G009082P04LogH3)) = q11EdgeS005G009082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G009082P04LogY ^ 2) 2 3 q11EdgeS005G009082P04LogH3 q11EdgeS005G009082P04LogH2 q11EdgeS005G009082P04LogH3_exact hBridge32
theorem q11EdgeS005G009082P04LogH1_exact : hsum (q11EdgeS005G009082P04LogY ^ 2) 1 5 = q11EdgeS005G009082P04LogH1 := by
  have hBridge1 : q11EdgeS005G009082P04LogY = N3.frac (-169153947225) (930357680551) := by simp only [q11EdgeS005G009082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (930357680551 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (930357680551 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (865565413760236563663601 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-169153947225 : Int) * (-169153947225 : Int) * (865565413760236563663601 : Int) = (28613057861798085200625 : Int) * 930357680551 * 930357680551 := by decide +kernel
  have hBridge6 : (q11EdgeS005G009082P04LogY * q11EdgeS005G009082P04LogY) = N3.frac (28613057861798085200625) (865565413760236563663601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082P04LogY ^ 2) = (q11EdgeS005G009082P04LogY * q11EdgeS005G009082P04LogY) := pow_two q11EdgeS005G009082P04LogY
  have hBridge8 : (q11EdgeS005G009082P04LogY ^ 2) = N3.frac (28613057861798085200625) (865565413760236563663601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G009082P04LogH1 = N3.frac (44098574330808377461337045704066601208582919808066250001389965037344614119441703563943579717480877) (129661654279598892659023898365210136326016546339148264636333871872725221632278640065086119203726631) := by simp only [q11EdgeS005G009082P04LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G009082P04LogH2 = N3.frac (51143485404245025068085045663803961862064625931998027769297814707693523552) (249666580592516302181631966736417176029233238668811044254890581131120258385) := by simp only [q11EdgeS005G009082P04LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (865565413760236563663601 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (249666580592516302181631966736417176029233238668811044254890581131120258385 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (43220551426532964219674632788403378775338848779716088212111290624241740544092880021695373067908877 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (28613057861798085200625 : Int) * (51143485404245025068085045663803961862064625931998027769297814707693523552 : Int) * (43220551426532964219674632788403378775338848779716088212111290624241740544092880021695373067908877 : Int) = (292674301425137747220804305221074144414690342783387263092891471034291191782941180749402216524000 : Int) * 865565413760236563663601 * 249666580592516302181631966736417176029233238668811044254890581131120258385 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G009082P04LogY ^ 2) * q11EdgeS005G009082P04LogH2) = N3.frac (292674301425137747220804305221074144414690342783387263092891471034291191782941180749402216524000) (43220551426532964219674632788403378775338848779716088212111290624241740544092880021695373067908877) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (43220551426532964219674632788403378775338848779716088212111290624241740544092880021695373067908877 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (129661654279598892659023898365210136326016546339148264636333871872725221632278640065086119203726631 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 43220551426532964219674632788403378775338848779716088212111290624241740544092880021695373067908877 + (292674301425137747220804305221074144414690342783387263092891471034291191782941180749402216524000 : Int) * 3) * (129661654279598892659023898365210136326016546339148264636333871872725221632278640065086119203726631 : Int) = (44098574330808377461337045704066601208582919808066250001389965037344614119441703563943579717480877 : Int) * 3 * 43220551426532964219674632788403378775338848779716088212111290624241740544092880021695373067908877 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G009082P04LogY ^ 2) * q11EdgeS005G009082P04LogH2)) = N3.frac (44098574330808377461337045704066601208582919808066250001389965037344614119441703563943579717480877) (129661654279598892659023898365210136326016546339148264636333871872725221632278640065086119203726631) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (129661654279598892659023898365210136326016546339148264636333871872725221632278640065086119203726631 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (129661654279598892659023898365210136326016546339148264636333871872725221632278640065086119203726631 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (44098574330808377461337045704066601208582919808066250001389965037344614119441703563943579717480877 : Int) * 129661654279598892659023898365210136326016546339148264636333871872725221632278640065086119203726631 = (44098574330808377461337045704066601208582919808066250001389965037344614119441703563943579717480877 : Int) * 129661654279598892659023898365210136326016546339148264636333871872725221632278640065086119203726631 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G009082P04LogY ^ 2) * q11EdgeS005G009082P04LogH2)) = q11EdgeS005G009082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G009082P04LogY ^ 2) 1 4 q11EdgeS005G009082P04LogH2 q11EdgeS005G009082P04LogH1 q11EdgeS005G009082P04LogH2_exact hBridge32
theorem q11EdgeS005G009082P04LogH0_exact : hsum (q11EdgeS005G009082P04LogY ^ 2) 0 6 = q11EdgeS005G009082P04LogH0 := by
  have hBridge1 : q11EdgeS005G009082P04LogY = N3.frac (-169153947225) (930357680551) := by simp only [q11EdgeS005G009082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (930357680551 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (930357680551 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (865565413760236563663601 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-169153947225 : Int) * (-169153947225 : Int) * (865565413760236563663601 : Int) = (28613057861798085200625 : Int) * 930357680551 * 930357680551 := by decide +kernel
  have hBridge6 : (q11EdgeS005G009082P04LogY * q11EdgeS005G009082P04LogY) = N3.frac (28613057861798085200625) (865565413760236563663601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082P04LogY ^ 2) = (q11EdgeS005G009082P04LogY * q11EdgeS005G009082P04LogY) := pow_two q11EdgeS005G009082P04LogY
  have hBridge8 : (q11EdgeS005G009082P04LogY ^ 2) = N3.frac (28613057861798085200625) (865565413760236563663601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G009082P04LogH0 = N3.frac (37830812831435995788652546746283140574648225257090340162368289691604828105990192935277337343478448648330426012087198335452) (37410214478452587829070265126883833558754801789727528031422279278383508377199528288254568876979259296298082510907149686077) := by simp only [q11EdgeS005G009082P04LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G009082P04LogH1 = N3.frac (44098574330808377461337045704066601208582919808066250001389965037344614119441703563943579717480877) (129661654279598892659023898365210136326016546339148264636333871872725221632278640065086119203726631) := by simp only [q11EdgeS005G009082P04LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (865565413760236563663601 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (129661654279598892659023898365210136326016546339148264636333871872725221632278640065086119203726631 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (37410214478452587829070265126883833558754801789727528031422279278383508377199528288254568876979259296298082510907149686077 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (28613057861798085200625 : Int) * (44098574330808377461337045704066601208582919808066250001389965037344614119441703563943579717480877 : Int) * (37410214478452587829070265126883833558754801789727528031422279278383508377199528288254568876979259296298082510907149686077 : Int) = (420598352983407959582281619399307015893423467362812130946010413221319728790664647022768466499189352032343501180048649375 : Int) * 865565413760236563663601 * 129661654279598892659023898365210136326016546339148264636333871872725221632278640065086119203726631 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G009082P04LogY ^ 2) * q11EdgeS005G009082P04LogH1) = N3.frac (420598352983407959582281619399307015893423467362812130946010413221319728790664647022768466499189352032343501180048649375) (37410214478452587829070265126883833558754801789727528031422279278383508377199528288254568876979259296298082510907149686077) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (37410214478452587829070265126883833558754801789727528031422279278383508377199528288254568876979259296298082510907149686077 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (37410214478452587829070265126883833558754801789727528031422279278383508377199528288254568876979259296298082510907149686077 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 37410214478452587829070265126883833558754801789727528031422279278383508377199528288254568876979259296298082510907149686077 + (420598352983407959582281619399307015893423467362812130946010413221319728790664647022768466499189352032343501180048649375 : Int) * 1) * (37410214478452587829070265126883833558754801789727528031422279278383508377199528288254568876979259296298082510907149686077 : Int) = (37830812831435995788652546746283140574648225257090340162368289691604828105990192935277337343478448648330426012087198335452 : Int) * 1 * 37410214478452587829070265126883833558754801789727528031422279278383508377199528288254568876979259296298082510907149686077 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G009082P04LogY ^ 2) * q11EdgeS005G009082P04LogH1)) = N3.frac (37830812831435995788652546746283140574648225257090340162368289691604828105990192935277337343478448648330426012087198335452) (37410214478452587829070265126883833558754801789727528031422279278383508377199528288254568876979259296298082510907149686077) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (37410214478452587829070265126883833558754801789727528031422279278383508377199528288254568876979259296298082510907149686077 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (37410214478452587829070265126883833558754801789727528031422279278383508377199528288254568876979259296298082510907149686077 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (37830812831435995788652546746283140574648225257090340162368289691604828105990192935277337343478448648330426012087198335452 : Int) * 37410214478452587829070265126883833558754801789727528031422279278383508377199528288254568876979259296298082510907149686077 = (37830812831435995788652546746283140574648225257090340162368289691604828105990192935277337343478448648330426012087198335452 : Int) * 37410214478452587829070265126883833558754801789727528031422279278383508377199528288254568876979259296298082510907149686077 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G009082P04LogY ^ 2) * q11EdgeS005G009082P04LogH1)) = q11EdgeS005G009082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G009082P04LogY ^ 2) 0 5 q11EdgeS005G009082P04LogH1 q11EdgeS005G009082P04LogH0 q11EdgeS005G009082P04LogH1_exact hBridge32
theorem q11EdgeS005G009082P04LogP0_exact : (q11EdgeS005G009082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G009082P04LogP0 := by
  have hBridge1 : q11EdgeS005G009082P04LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G009082P04LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G009082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G009082P04LogP1_exact : (q11EdgeS005G009082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G009082P04LogP1 := by
  have hBridge1 : q11EdgeS005G009082P04LogP1 = N3.frac (28613057861798085200625) (865565413760236563663601) := by simp only [q11EdgeS005G009082P04LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G009082P04LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G009082P04LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G009082P04LogY = N3.frac (-169153947225) (930357680551) := by simp only [q11EdgeS005G009082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (930357680551 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (930357680551 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (865565413760236563663601 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-169153947225 : Int) * (-169153947225 : Int) * (865565413760236563663601 : Int) = (28613057861798085200625 : Int) * 930357680551 * 930357680551 := by decide +kernel
  have hBridge8 : (q11EdgeS005G009082P04LogY * q11EdgeS005G009082P04LogY) = N3.frac (28613057861798085200625) (865565413760236563663601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G009082P04LogY ^ 2) = (q11EdgeS005G009082P04LogY * q11EdgeS005G009082P04LogY) := pow_two q11EdgeS005G009082P04LogY
  have hBridge10 : (q11EdgeS005G009082P04LogY ^ 2) = N3.frac (28613057861798085200625) (865565413760236563663601) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (865565413760236563663601 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (865565413760236563663601 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (28613057861798085200625 : Int) * (865565413760236563663601 : Int) = (28613057861798085200625 : Int) * 1 * 865565413760236563663601 := by decide +kernel
  have hBridge15 : (q11EdgeS005G009082P04LogP0 * (q11EdgeS005G009082P04LogY ^ 2)) = N3.frac (28613057861798085200625) (865565413760236563663601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (865565413760236563663601 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (865565413760236563663601 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (28613057861798085200625 : Int) * 865565413760236563663601 = (28613057861798085200625 : Int) * 865565413760236563663601 := by decide +kernel
  have hBridge19 : (q11EdgeS005G009082P04LogP0 * (q11EdgeS005G009082P04LogY ^ 2)) = q11EdgeS005G009082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G009082P04LogY ^ 2) 0 q11EdgeS005G009082P04LogP0 q11EdgeS005G009082P04LogP1 q11EdgeS005G009082P04LogP0_exact hBridge19
theorem q11EdgeS005G009082P04LogP2_exact : (q11EdgeS005G009082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G009082P04LogP2 := by
  have hBridge1 : q11EdgeS005G009082P04LogP2 = N3.frac (818707080202605211368618776713706646500390625) (749203485497929519988330817995466456327092287201) := by simp only [q11EdgeS005G009082P04LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G009082P04LogP1 = N3.frac (28613057861798085200625) (865565413760236563663601) := by simp only [q11EdgeS005G009082P04LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G009082P04LogY = N3.frac (-169153947225) (930357680551) := by simp only [q11EdgeS005G009082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (930357680551 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (930357680551 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (865565413760236563663601 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-169153947225 : Int) * (-169153947225 : Int) * (865565413760236563663601 : Int) = (28613057861798085200625 : Int) * 930357680551 * 930357680551 := by decide +kernel
  have hBridge8 : (q11EdgeS005G009082P04LogY * q11EdgeS005G009082P04LogY) = N3.frac (28613057861798085200625) (865565413760236563663601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G009082P04LogY ^ 2) = (q11EdgeS005G009082P04LogY * q11EdgeS005G009082P04LogY) := pow_two q11EdgeS005G009082P04LogY
  have hBridge10 : (q11EdgeS005G009082P04LogY ^ 2) = N3.frac (28613057861798085200625) (865565413760236563663601) := hBridge9.trans hBridge8
  have hInt11 : (865565413760236563663601 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (865565413760236563663601 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (749203485497929519988330817995466456327092287201 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (28613057861798085200625 : Int) * (28613057861798085200625 : Int) * (749203485497929519988330817995466456327092287201 : Int) = (818707080202605211368618776713706646500390625 : Int) * 865565413760236563663601 * 865565413760236563663601 := by decide +kernel
  have hBridge15 : (q11EdgeS005G009082P04LogP1 * (q11EdgeS005G009082P04LogY ^ 2)) = N3.frac (818707080202605211368618776713706646500390625) (749203485497929519988330817995466456327092287201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (749203485497929519988330817995466456327092287201 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (749203485497929519988330817995466456327092287201 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (818707080202605211368618776713706646500390625 : Int) * 749203485497929519988330817995466456327092287201 = (818707080202605211368618776713706646500390625 : Int) * 749203485497929519988330817995466456327092287201 := by decide +kernel
  have hBridge19 : (q11EdgeS005G009082P04LogP1 * (q11EdgeS005G009082P04LogY ^ 2)) = q11EdgeS005G009082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G009082P04LogY ^ 2) 1 q11EdgeS005G009082P04LogP1 q11EdgeS005G009082P04LogP2 q11EdgeS005G009082P04LogP1_exact hBridge19
theorem q11EdgeS005G009082P04LogP3_exact : (q11EdgeS005G009082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G009082P04LogP3 := by
  have hBridge1 : q11EdgeS005G009082P04LogP3 = N3.frac (23425713057700908520187028203523122355338650759386613331093994140625) (648484624915626758913329783730953703972034386152755959103611899041870801) := by simp only [q11EdgeS005G009082P04LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G009082P04LogP2 = N3.frac (818707080202605211368618776713706646500390625) (749203485497929519988330817995466456327092287201) := by simp only [q11EdgeS005G009082P04LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G009082P04LogY = N3.frac (-169153947225) (930357680551) := by simp only [q11EdgeS005G009082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (930357680551 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (930357680551 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (865565413760236563663601 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-169153947225 : Int) * (-169153947225 : Int) * (865565413760236563663601 : Int) = (28613057861798085200625 : Int) * 930357680551 * 930357680551 := by decide +kernel
  have hBridge8 : (q11EdgeS005G009082P04LogY * q11EdgeS005G009082P04LogY) = N3.frac (28613057861798085200625) (865565413760236563663601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G009082P04LogY ^ 2) = (q11EdgeS005G009082P04LogY * q11EdgeS005G009082P04LogY) := pow_two q11EdgeS005G009082P04LogY
  have hBridge10 : (q11EdgeS005G009082P04LogY ^ 2) = N3.frac (28613057861798085200625) (865565413760236563663601) := hBridge9.trans hBridge8
  have hInt11 : (749203485497929519988330817995466456327092287201 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (865565413760236563663601 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (648484624915626758913329783730953703972034386152755959103611899041870801 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (818707080202605211368618776713706646500390625 : Int) * (28613057861798085200625 : Int) * (648484624915626758913329783730953703972034386152755959103611899041870801 : Int) = (23425713057700908520187028203523122355338650759386613331093994140625 : Int) * 749203485497929519988330817995466456327092287201 * 865565413760236563663601 := by decide +kernel
  have hBridge15 : (q11EdgeS005G009082P04LogP2 * (q11EdgeS005G009082P04LogY ^ 2)) = N3.frac (23425713057700908520187028203523122355338650759386613331093994140625) (648484624915626758913329783730953703972034386152755959103611899041870801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (648484624915626758913329783730953703972034386152755959103611899041870801 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (648484624915626758913329783730953703972034386152755959103611899041870801 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (23425713057700908520187028203523122355338650759386613331093994140625 : Int) * 648484624915626758913329783730953703972034386152755959103611899041870801 = (23425713057700908520187028203523122355338650759386613331093994140625 : Int) * 648484624915626758913329783730953703972034386152755959103611899041870801 := by decide +kernel
  have hBridge19 : (q11EdgeS005G009082P04LogP2 * (q11EdgeS005G009082P04LogY ^ 2)) = q11EdgeS005G009082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G009082P04LogY ^ 2) 2 q11EdgeS005G009082P04LogP2 q11EdgeS005G009082P04LogP3 q11EdgeS005G009082P04LogP2_exact hBridge19
theorem q11EdgeS005G009082P04LogP4_exact : (q11EdgeS005G009082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G009082P04LogP4 := by
  have hBridge1 : q11EdgeS005G009082P04LogP4 = N3.frac (670281283173875042025818236306624220271018700864787625742548278677583545567578277587890625) (561305862682246288567203023226017906173231802333975171585860917197944682390816623658381468414401) := by simp only [q11EdgeS005G009082P04LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G009082P04LogP3 = N3.frac (23425713057700908520187028203523122355338650759386613331093994140625) (648484624915626758913329783730953703972034386152755959103611899041870801) := by simp only [q11EdgeS005G009082P04LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G009082P04LogY = N3.frac (-169153947225) (930357680551) := by simp only [q11EdgeS005G009082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (930357680551 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (930357680551 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (865565413760236563663601 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-169153947225 : Int) * (-169153947225 : Int) * (865565413760236563663601 : Int) = (28613057861798085200625 : Int) * 930357680551 * 930357680551 := by decide +kernel
  have hBridge8 : (q11EdgeS005G009082P04LogY * q11EdgeS005G009082P04LogY) = N3.frac (28613057861798085200625) (865565413760236563663601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G009082P04LogY ^ 2) = (q11EdgeS005G009082P04LogY * q11EdgeS005G009082P04LogY) := pow_two q11EdgeS005G009082P04LogY
  have hBridge10 : (q11EdgeS005G009082P04LogY ^ 2) = N3.frac (28613057861798085200625) (865565413760236563663601) := hBridge9.trans hBridge8
  have hInt11 : (648484624915626758913329783730953703972034386152755959103611899041870801 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (865565413760236563663601 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (561305862682246288567203023226017906173231802333975171585860917197944682390816623658381468414401 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (23425713057700908520187028203523122355338650759386613331093994140625 : Int) * (28613057861798085200625 : Int) * (561305862682246288567203023226017906173231802333975171585860917197944682390816623658381468414401 : Int) = (670281283173875042025818236306624220271018700864787625742548278677583545567578277587890625 : Int) * 648484624915626758913329783730953703972034386152755959103611899041870801 * 865565413760236563663601 := by decide +kernel
  have hBridge15 : (q11EdgeS005G009082P04LogP3 * (q11EdgeS005G009082P04LogY ^ 2)) = N3.frac (670281283173875042025818236306624220271018700864787625742548278677583545567578277587890625) (561305862682246288567203023226017906173231802333975171585860917197944682390816623658381468414401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (561305862682246288567203023226017906173231802333975171585860917197944682390816623658381468414401 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (561305862682246288567203023226017906173231802333975171585860917197944682390816623658381468414401 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (670281283173875042025818236306624220271018700864787625742548278677583545567578277587890625 : Int) * 561305862682246288567203023226017906173231802333975171585860917197944682390816623658381468414401 = (670281283173875042025818236306624220271018700864787625742548278677583545567578277587890625 : Int) * 561305862682246288567203023226017906173231802333975171585860917197944682390816623658381468414401 := by decide +kernel
  have hBridge19 : (q11EdgeS005G009082P04LogP3 * (q11EdgeS005G009082P04LogY ^ 2)) = q11EdgeS005G009082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G009082P04LogY ^ 2) 3 q11EdgeS005G009082P04LogP3 q11EdgeS005G009082P04LogP4 q11EdgeS005G009082P04LogP3_exact hBridge19
theorem q11EdgeS005G009082P04LogP5_exact : (q11EdgeS005G009082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G009082P04LogP5 := by
  have hBridge1 : q11EdgeS005G009082P04LogP5 = N3.frac (19178797139134353873425548350984265205751223039108699224601147880676409610573795015923533505228576755523681640625) (485846941278605036741172274375114721542270153113344519888601029589396212690902964782526868532198172679195876765027918001) := by simp only [q11EdgeS005G009082P04LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G009082P04LogP4 = N3.frac (670281283173875042025818236306624220271018700864787625742548278677583545567578277587890625) (561305862682246288567203023226017906173231802333975171585860917197944682390816623658381468414401) := by simp only [q11EdgeS005G009082P04LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G009082P04LogY = N3.frac (-169153947225) (930357680551) := by simp only [q11EdgeS005G009082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (930357680551 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (930357680551 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (865565413760236563663601 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-169153947225 : Int) * (-169153947225 : Int) * (865565413760236563663601 : Int) = (28613057861798085200625 : Int) * 930357680551 * 930357680551 := by decide +kernel
  have hBridge8 : (q11EdgeS005G009082P04LogY * q11EdgeS005G009082P04LogY) = N3.frac (28613057861798085200625) (865565413760236563663601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G009082P04LogY ^ 2) = (q11EdgeS005G009082P04LogY * q11EdgeS005G009082P04LogY) := pow_two q11EdgeS005G009082P04LogY
  have hBridge10 : (q11EdgeS005G009082P04LogY ^ 2) = N3.frac (28613057861798085200625) (865565413760236563663601) := hBridge9.trans hBridge8
  have hInt11 : (561305862682246288567203023226017906173231802333975171585860917197944682390816623658381468414401 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (865565413760236563663601 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (485846941278605036741172274375114721542270153113344519888601029589396212690902964782526868532198172679195876765027918001 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (670281283173875042025818236306624220271018700864787625742548278677583545567578277587890625 : Int) * (28613057861798085200625 : Int) * (485846941278605036741172274375114721542270153113344519888601029589396212690902964782526868532198172679195876765027918001 : Int) = (19178797139134353873425548350984265205751223039108699224601147880676409610573795015923533505228576755523681640625 : Int) * 561305862682246288567203023226017906173231802333975171585860917197944682390816623658381468414401 * 865565413760236563663601 := by decide +kernel
  have hBridge15 : (q11EdgeS005G009082P04LogP4 * (q11EdgeS005G009082P04LogY ^ 2)) = N3.frac (19178797139134353873425548350984265205751223039108699224601147880676409610573795015923533505228576755523681640625) (485846941278605036741172274375114721542270153113344519888601029589396212690902964782526868532198172679195876765027918001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (485846941278605036741172274375114721542270153113344519888601029589396212690902964782526868532198172679195876765027918001 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (485846941278605036741172274375114721542270153113344519888601029589396212690902964782526868532198172679195876765027918001 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (19178797139134353873425548350984265205751223039108699224601147880676409610573795015923533505228576755523681640625 : Int) * 485846941278605036741172274375114721542270153113344519888601029589396212690902964782526868532198172679195876765027918001 = (19178797139134353873425548350984265205751223039108699224601147880676409610573795015923533505228576755523681640625 : Int) * 485846941278605036741172274375114721542270153113344519888601029589396212690902964782526868532198172679195876765027918001 := by decide +kernel
  have hBridge19 : (q11EdgeS005G009082P04LogP4 * (q11EdgeS005G009082P04LogY ^ 2)) = q11EdgeS005G009082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G009082P04LogY ^ 2) 4 q11EdgeS005G009082P04LogP4 q11EdgeS005G009082P04LogP5 q11EdgeS005G009082P04LogP4_exact hBridge19
theorem q11EdgeS005G009082P04LogP6_exact : (q11EdgeS005G009082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G009082P04LogP6 := by
  have hBridge1 : q11EdgeS005G009082P04LogP6 = N3.frac (548764032261738848995706902092268491244424730002483648524964667398660221047039400125732945853328371043658012305361862242221832275390625) (420532308751961125794870988419666602322423913120723309919208467279934679614336675872814291595342982453634301697366108344769145410275361976381601) := by simp only [q11EdgeS005G009082P04LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G009082P04LogP5 = N3.frac (19178797139134353873425548350984265205751223039108699224601147880676409610573795015923533505228576755523681640625) (485846941278605036741172274375114721542270153113344519888601029589396212690902964782526868532198172679195876765027918001) := by simp only [q11EdgeS005G009082P04LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G009082P04LogY = N3.frac (-169153947225) (930357680551) := by simp only [q11EdgeS005G009082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (930357680551 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (930357680551 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (865565413760236563663601 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-169153947225 : Int) * (-169153947225 : Int) * (865565413760236563663601 : Int) = (28613057861798085200625 : Int) * 930357680551 * 930357680551 := by decide +kernel
  have hBridge8 : (q11EdgeS005G009082P04LogY * q11EdgeS005G009082P04LogY) = N3.frac (28613057861798085200625) (865565413760236563663601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G009082P04LogY ^ 2) = (q11EdgeS005G009082P04LogY * q11EdgeS005G009082P04LogY) := pow_two q11EdgeS005G009082P04LogY
  have hBridge10 : (q11EdgeS005G009082P04LogY ^ 2) = N3.frac (28613057861798085200625) (865565413760236563663601) := hBridge9.trans hBridge8
  have hInt11 : (485846941278605036741172274375114721542270153113344519888601029589396212690902964782526868532198172679195876765027918001 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (865565413760236563663601 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (420532308751961125794870988419666602322423913120723309919208467279934679614336675872814291595342982453634301697366108344769145410275361976381601 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (19178797139134353873425548350984265205751223039108699224601147880676409610573795015923533505228576755523681640625 : Int) * (28613057861798085200625 : Int) * (420532308751961125794870988419666602322423913120723309919208467279934679614336675872814291595342982453634301697366108344769145410275361976381601 : Int) = (548764032261738848995706902092268491244424730002483648524964667398660221047039400125732945853328371043658012305361862242221832275390625 : Int) * 485846941278605036741172274375114721542270153113344519888601029589396212690902964782526868532198172679195876765027918001 * 865565413760236563663601 := by decide +kernel
  have hBridge15 : (q11EdgeS005G009082P04LogP5 * (q11EdgeS005G009082P04LogY ^ 2)) = N3.frac (548764032261738848995706902092268491244424730002483648524964667398660221047039400125732945853328371043658012305361862242221832275390625) (420532308751961125794870988419666602322423913120723309919208467279934679614336675872814291595342982453634301697366108344769145410275361976381601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (420532308751961125794870988419666602322423913120723309919208467279934679614336675872814291595342982453634301697366108344769145410275361976381601 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (420532308751961125794870988419666602322423913120723309919208467279934679614336675872814291595342982453634301697366108344769145410275361976381601 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (548764032261738848995706902092268491244424730002483648524964667398660221047039400125732945853328371043658012305361862242221832275390625 : Int) * 420532308751961125794870988419666602322423913120723309919208467279934679614336675872814291595342982453634301697366108344769145410275361976381601 = (548764032261738848995706902092268491244424730002483648524964667398660221047039400125732945853328371043658012305361862242221832275390625 : Int) * 420532308751961125794870988419666602322423913120723309919208467279934679614336675872814291595342982453634301697366108344769145410275361976381601 := by decide +kernel
  have hBridge19 : (q11EdgeS005G009082P04LogP5 * (q11EdgeS005G009082P04LogY ^ 2)) = q11EdgeS005G009082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G009082P04LogY ^ 2) 5 q11EdgeS005G009082P04LogP5 q11EdgeS005G009082P04LogP6 q11EdgeS005G009082P04LogP5_exact hBridge19
def q11EdgeS005G009082P04LogPositive : QI := ⟨((22363161789 : Rat) / 68719476736), ((178905294853 : Rat) / 549755813888)⟩
theorem q11EdgeS005G009082P04LogPositive_exact : logPos q11EdgeS005G009082P04LogArgument q11EdgeS005G009082P04LogK = q11EdgeS005G009082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G009082P04LogArgument q11EdgeS005G009082P04LogK q11EdgeS005G009082P04LogDown q11EdgeS005G009082P04LogUp q11EdgeS005G009082P04LogY q11EdgeS005G009082P04LogH0 q11EdgeS005G009082P04LogP6 q11EdgeS005G009082P04LogPositive
    q11EdgeS005G009082P04LogDown_exact q11EdgeS005G009082P04LogUp_exact q11EdgeS005G009082P04LogY_exact q11EdgeS005G009082P04LogH0_exact q11EdgeS005G009082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G009082P04LogDown = N3.frac (380601866663) (549755813888) := by simp only [q11EdgeS005G009082P04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G009082P04LogUp = N3.frac (761203733327) (1099511627776) := by simp only [q11EdgeS005G009082P04LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G009082P04LogY = N3.frac (-169153947225) (930357680551) := by simp only [q11EdgeS005G009082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G009082P04LogH0 = N3.frac (37830812831435995788652546746283140574648225257090340162368289691604828105990192935277337343478448648330426012087198335452) (37410214478452587829070265126883833558754801789727528031422279278383508377199528288254568876979259296298082510907149686077) := by simp only [q11EdgeS005G009082P04LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G009082P04LogP6 = N3.frac (548764032261738848995706902092268491244424730002483648524964667398660221047039400125732945853328371043658012305361862242221832275390625) (420532308751961125794870988419666602322423913120723309919208467279934679614336675872814291595342982453634301697366108344769145410275361976381601) := by simp only [q11EdgeS005G009082P04LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 549755813888 < (380601866663 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G009082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (930357680551 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-169153947225 : Int) * 1 < (0 : Int) * 930357680551 := by decide +kernel
  have hBridge16 : q11EdgeS005G009082P04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G009082P04LogY) = N3.frac (169153947225) (930357680551) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-169153947225) (930357680551))
  have hInt18 : (930357680551 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (37410214478452587829070265126883833558754801789727528031422279278383508377199528288254568876979259296298082510907149686077 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (34804880371088587780277424314250265104142253372824646597588866795062630886461231151191832036614896538237888505556393940861165498388427 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-169153947225 : Int) * (37830812831435995788652546746283140574648225257090340162368289691604828105990192935277337343478448648330426012087198335452 : Int) * (34804880371088587780277424314250265104142253372824646597588866795062630886461231151191832036614896538237888505556393940861165498388427 : Int) = (-6399231317167577252599055146182623825671302068077771456882543605507234618995861802141470561737275200584557466010365159333155454520700 : Int) * 930357680551 * 37410214478452587829070265126883833558754801789727528031422279278383508377199528288254568876979259296298082510907149686077 := by decide +kernel
  have hBridge22 : (q11EdgeS005G009082P04LogY * q11EdgeS005G009082P04LogH0) = N3.frac (-6399231317167577252599055146182623825671302068077771456882543605507234618995861802141470561737275200584557466010365159333155454520700) (34804880371088587780277424314250265104142253372824646597588866795062630886461231151191832036614896538237888505556393940861165498388427) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (34804880371088587780277424314250265104142253372824646597588866795062630886461231151191832036614896538237888505556393940861165498388427 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (34804880371088587780277424314250265104142253372824646597588866795062630886461231151191832036614896538237888505556393940861165498388427 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-6399231317167577252599055146182623825671302068077771456882543605507234618995861802141470561737275200584557466010365159333155454520700 : Int) * (34804880371088587780277424314250265104142253372824646597588866795062630886461231151191832036614896538237888505556393940861165498388427 : Int) = (-12798462634335154505198110292365247651342604136155542913765087211014469237991723604282941123474550401169114932020730318666310909041400 : Int) * 1 * 34804880371088587780277424314250265104142253372824646597588866795062630886461231151191832036614896538237888505556393940861165498388427 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G009082P04LogY * q11EdgeS005G009082P04LogH0)) = N3.frac (-12798462634335154505198110292365247651342604136155542913765087211014469237991723604282941123474550401169114932020730318666310909041400) (34804880371088587780277424314250265104142253372824646597588866795062630886461231151191832036614896538237888505556393940861165498388427) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (930357680551 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (420532308751961125794870988419666602322423913120723309919208467279934679614336675872814291595342982453634301697366108344769145410275361976381601 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (391245463367231550567034908998401801129409221667173274667874320820399804548781572971442987805407470628877899827534094905516787957454233050568325550031942151 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (169153947225 : Int) * (548764032261738848995706902092268491244424730002483648524964667398660221047039400125732945853328371043658012305361862242221832275390625 : Int) * (391245463367231550567034908998401801129409221667173274667874320820399804548781572971442987805407470628877899827534094905516787957454233050568325550031942151 : Int) = (92825602152180370649752049568083826448489795354324993201517322444142649066697736931363889087317689866114145584449581030248511983454227447509765625 : Int) * 930357680551 * 420532308751961125794870988419666602322423913120723309919208467279934679614336675872814291595342982453634301697366108344769145410275361976381601 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G009082P04LogY) * q11EdgeS005G009082P04LogP6) = N3.frac (92825602152180370649752049568083826448489795354324993201517322444142649066697736931363889087317689866114145584449581030248511983454227447509765625) (391245463367231550567034908998401801129409221667173274667874320820399804548781572971442987805407470628877899827534094905516787957454233050568325550031942151) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (930357680551 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (930357680551 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (865565413760236563663601 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-169153947225 : Int) * (-169153947225 : Int) * (865565413760236563663601 : Int) = (28613057861798085200625 : Int) * 930357680551 * 930357680551 := by decide +kernel
  have hBridge37 : (q11EdgeS005G009082P04LogY * q11EdgeS005G009082P04LogY) = N3.frac (28613057861798085200625) (865565413760236563663601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G009082P04LogY ^ 2) = (q11EdgeS005G009082P04LogY * q11EdgeS005G009082P04LogY) := pow_two q11EdgeS005G009082P04LogY
  have hBridge39 : (q11EdgeS005G009082P04LogY ^ 2) = N3.frac (28613057861798085200625) (865565413760236563663601) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (865565413760236563663601 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (865565413760236563663601 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 865565413760236563663601 - (28613057861798085200625 : Int) * 1) * (865565413760236563663601 : Int) = (836952355898438478462976 : Int) * 1 * 865565413760236563663601 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G009082P04LogY ^ 2)) = N3.frac (836952355898438478462976) (865565413760236563663601) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (391245463367231550567034908998401801129409221667173274667874320820399804548781572971442987805407470628877899827534094905516787957454233050568325550031942151 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (865565413760236563663601 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (378312034069427418441742118653415285364975349428164796422351238097031880898513977010497412968604367535346310154267404995642713974872042379713425512675147776 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (836952355898438478462976 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (92825602152180370649752049568083826448489795354324993201517322444142649066697736931363889087317689866114145584449581030248511983454227447509765625 : Int) * 865565413760236563663601 * (378312034069427418441742118653415285364975349428164796422351238097031880898513977010497412968604367535346310154267404995642713974872042379713425512675147776 : Int) = (92825602152180370649752049568083826448489795354324993201517322444142649066697736931363889087317689866114145584449581030248511983454227447509765625 : Int) * 391245463367231550567034908998401801129409221667173274667874320820399804548781572971442987805407470628877899827534094905516787957454233050568325550031942151 * (836952355898438478462976 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G009082P04LogY) * q11EdgeS005G009082P04LogP6) / ((1 : Rat) - (q11EdgeS005G009082P04LogY ^ 2))) = N3.frac (92825602152180370649752049568083826448489795354324993201517322444142649066697736931363889087317689866114145584449581030248511983454227447509765625) (378312034069427418441742118653415285364975349428164796422351238097031880898513977010497412968604367535346310154267404995642713974872042379713425512675147776) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (378312034069427418441742118653415285364975349428164796422351238097031880898513977010497412968604367535346310154267404995642713974872042379713425512675147776 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (189156017034713709220871059326707642682487674714082398211175619048515940449256988505248706484302183767673155077133702497821356987436021189856712756337573888 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (92825602152180370649752049568083826448489795354324993201517322444142649066697736931363889087317689866114145584449581030248511983454227447509765625 : Int) * (189156017034713709220871059326707642682487674714082398211175619048515940449256988505248706484302183767673155077133702497821356987436021189856712756337573888 : Int) = (92825602152180370649752049568083826448489795354324993201517322444142649066697736931363889087317689866114145584449581030248511983454227447509765625 : Int) * 1 * 378312034069427418441742118653415285364975349428164796422351238097031880898513977010497412968604367535346310154267404995642713974872042379713425512675147776 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G009082P04LogY) * q11EdgeS005G009082P04LogP6) / ((1 : Rat) - (q11EdgeS005G009082P04LogY ^ 2)))) = N3.frac (92825602152180370649752049568083826448489795354324993201517322444142649066697736931363889087317689866114145584449581030248511983454227447509765625) (189156017034713709220871059326707642682487674714082398211175619048515940449256988505248706484302183767673155077133702497821356987436021189856712756337573888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS005G009082P04LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS005G009082P04LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS005G009082P04LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G009082P04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((761203733327 : Int) * 549755813888 - (380601866663 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge71 : (q11EdgeS005G009082P04LogUp - q11EdgeS005G009082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (761203733326 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (380601866663 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 549755813888 * (761203733326 : Int) = (1 : Int) * 1099511627776 * (380601866663 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G009082P04LogUp - q11EdgeS005G009082P04LogDown) / q11EdgeS005G009082P04LogDown) = N3.frac (1) (761203733326) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (34804880371088587780277424314250265104142253372824646597588866795062630886461231151191832036614896538237888505556393940861165498388427 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (189156017034713709220871059326707642682487674714082398211175619048515940449256988505248706484302183767673155077133702497821356987436021189856712756337573888 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (14565013311672955610007071568156488486551550952984344662260522666735727414592788114904150399291268150110832940939295092332244488032573631618966882237993189376 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-12798462634335154505198110292365247651342604136155542913765087211014469237991723604282941123474550401169114932020730318666310909041400 : Int) * 189156017034713709220871059326707642682487674714082398211175619048515940449256988505248706484302183767673155077133702497821356987436021189856712756337573888 - (92825602152180370649752049568083826448489795354324993201517322444142649066697736931363889087317689866114145584449581030248511983454227447509765625 : Int) * 34804880371088587780277424314250265104142253372824646597588866795062630886461231151191832036614896538237888505556393940861165498388427) * (14565013311672955610007071568156488486551550952984344662260522666735727414592788114904150399291268150110832940939295092332244488032573631618966882237993189376 : Int) = (-5355851733990042724853761511472816983590844573669483792908692425160074231827303046075442994302752896013096909372208027848177709930453185478878420665027556325 : Int) * 34804880371088587780277424314250265104142253372824646597588866795062630886461231151191832036614896538237888505556393940861165498388427 * 189156017034713709220871059326707642682487674714082398211175619048515940449256988505248706484302183767673155077133702497821356987436021189856712756337573888 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G009082P04LogY * q11EdgeS005G009082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS005G009082P04LogY) * q11EdgeS005G009082P04LogP6) / ((1 : Rat) - (q11EdgeS005G009082P04LogY ^ 2))))) = N3.frac (-5355851733990042724853761511472816983590844573669483792908692425160074231827303046075442994302752896013096909372208027848177709930453185478878420665027556325) (14565013311672955610007071568156488486551550952984344662260522666735727414592788114904150399291268150110832940939295092332244488032573631618966882237993189376) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G009082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (14565013311672955610007071568156488486551550952984344662260522666735727414592788114904150399291268150110832940939295092332244488032573631618966882237993189376 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (6945139556728818707469497474745029681468749500744030314569722493522514064117807443096232604642519068770805807561538263479349369064604583558543625945088000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-5355851733990042724853761511472816983590844573669483792908692425160074231827303046075442994302752896013096909372208027848177709930453185478878420665027556325 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 14565013311672955610007071568156488486551550952984344662260522666735727414592788114904150399291268150110832940939295092332244488032573631618966882237993189376) * (6945139556728818707469497474745029681468749500744030314569722493522514064117807443096232604642519068770805807561538263479349369064604583558543625945088000000000000000000000 : Int) = (2260134781748837673165920692925141563584460851619831817424441041031034354274681923218065742167753346199367939429806933664134434275492286413984062196420334468273762482778071 : Int) * 14565013311672955610007071568156488486551550952984344662260522666735727414592788114904150399291268150110832940939295092332244488032573631618966882237993189376 * 1000000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G009082P04LogY * q11EdgeS005G009082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS005G009082P04LogY) * q11EdgeS005G009082P04LogP6) / ((1 : Rat) - (q11EdgeS005G009082P04LogY ^ 2))))) + ((q11EdgeS005G009082P04LogK : Rat) * L2.lo)) = N3.frac (2260134781748837673165920692925141563584460851619831817424441041031034354274681923218065742167753346199367939429806933664134434275492286413984062196420334468273762482778071) (6945139556728818707469497474745029681468749500744030314569722493522514064117807443096232604642519068770805807561538263479349369064604583558543625945088000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (34804880371088587780277424314250265104142253372824646597588866795062630886461231151191832036614896538237888505556393940861165498388427 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (189156017034713709220871059326707642682487674714082398211175619048515940449256988505248706484302183767673155077133702497821356987436021189856712756337573888 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (14565013311672955610007071568156488486551550952984344662260522666735727414592788114904150399291268150110832940939295092332244488032573631618966882237993189376 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-12798462634335154505198110292365247651342604136155542913765087211014469237991723604282941123474550401169114932020730318666310909041400 : Int) * 189156017034713709220871059326707642682487674714082398211175619048515940449256988505248706484302183767673155077133702497821356987436021189856712756337573888 + (92825602152180370649752049568083826448489795354324993201517322444142649066697736931363889087317689866114145584449581030248511983454227447509765625 : Int) * 34804880371088587780277424314250265104142253372824646597588866795062630886461231151191832036614896538237888505556393940861165498388427) * (14565013311672955610007071568156488486551550952984344662260522666735727414592788114904150399291268150110832940939295092332244488032573631618966882237993189376 : Int) = (-5355851719694899993417984431411001350105935300602055308342643472126406575429335089803991506872713976566172669990629607842942231272182340026927393748523650075 : Int) * 34804880371088587780277424314250265104142253372824646597588866795062630886461231151191832036614896538237888505556393940861165498388427 * 189156017034713709220871059326707642682487674714082398211175619048515940449256988505248706484302183767673155077133702497821356987436021189856712756337573888 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G009082P04LogY * q11EdgeS005G009082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G009082P04LogY) * q11EdgeS005G009082P04LogP6) / ((1 : Rat) - (q11EdgeS005G009082P04LogY ^ 2))))) = N3.frac (-5355851719694899993417984431411001350105935300602055308342643472126406575429335089803991506872713976566172669990629607842942231272182340026927393748523650075) (14565013311672955610007071568156488486551550952984344662260522666735727414592788114904150399291268150110832940939295092332244488032573631618966882237993189376) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (14565013311672955610007071568156488486551550952984344662260522666735727414592788114904150399291268150110832940939295092332244488032573631618966882237993189376 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (761203733326 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (14565013311672955610007071568156488486551550952984344662260522666735727414592788114904150399291268150110832940939295092332244488032573631618966882237993189376 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-5355851719694899993417984431411001350105935300602055308342643472126406575429335089803991506872713976566172669990629607842942231272182340026927393748523650075 : Int) * 761203733326 + (1 : Int) * 14565013311672955610007071568156488486551550952984344662260522666735727414592788114904150399291268150110832940939295092332244488032573631618966882237993189376) * (14565013311672955610007071568156488486551550952984344662260522666735727414592788114904150399291268150110832940939295092332244488032573631618966882237993189376 : Int) = (-5355851719675765808082302149371306403387622325833207818759535945434643137946007815061070485821032011763665654927825723734211475910941858248748598910778575899 : Int) * 14565013311672955610007071568156488486551550952984344662260522666735727414592788114904150399291268150110832940939295092332244488032573631618966882237993189376 * 761203733326 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G009082P04LogY * q11EdgeS005G009082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G009082P04LogY) * q11EdgeS005G009082P04LogP6) / ((1 : Rat) - (q11EdgeS005G009082P04LogY ^ 2))))) + ((q11EdgeS005G009082P04LogUp - q11EdgeS005G009082P04LogDown) / q11EdgeS005G009082P04LogDown)) = N3.frac (-5355851719675765808082302149371306403387622325833207818759535945434643137946007815061070485821032011763665654927825723734211475910941858248748598910778575899) (14565013311672955610007071568156488486551550952984344662260522666735727414592788114904150399291268150110832940939295092332244488032573631618966882237993189376) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G009082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (14565013311672955610007071568156488486551550952984344662260522666735727414592788114904150399291268150110832940939295092332244488032573631618966882237993189376 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (6945139556728818707469497474745029681468749500744030314569722493522514064117807443096232604642519068770805807561538263479349369064604583558543625945088000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-5355851719675765808082302149371306403387622325833207818759535945434643137946007815061070485821032011763665654927825723734211475910941858248748598910778575899 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 14565013311672955610007071568156488486551550952984344662260522666735727414592788114904150399291268150110832940939295092332244488032573631618966882237993189376) * (6945139556728818707469497474745029681468749500744030314569722493522514064117807443096232604642519068770805807561538263479349369064604583558543625945088000000000000000000000 : Int) = (2260134788574416799898758548938050277789835244798977851014618591670384977664667843972073194129420250822559489133249303251115762744029913787899766085447717346395599565754409 : Int) * 14565013311672955610007071568156488486551550952984344662260522666735727414592788114904150399291268150110832940939295092332244488032573631618966882237993189376 * 500000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G009082P04LogY * q11EdgeS005G009082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G009082P04LogY) * q11EdgeS005G009082P04LogP6) / ((1 : Rat) - (q11EdgeS005G009082P04LogY ^ 2))))) + ((q11EdgeS005G009082P04LogUp - q11EdgeS005G009082P04LogDown) / q11EdgeS005G009082P04LogDown)) + ((q11EdgeS005G009082P04LogK : Rat) * L2.hi)) = N3.frac (2260134788574416799898758548938050277789835244798977851014618591670384977664667843972073194129420250822559489133249303251115762744029913787899766085447717346395599565754409) (6945139556728818707469497474745029681468749500744030314569722493522514064117807443096232604642519068770805807561538263479349369064604583558543625945088000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (6945139556728818707469497474745029681468749500744030314569722493522514064117807443096232604642519068770805807561538263479349369064604583558543625945088000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (357810588624 : Int) * 6945139556728818707469497474745029681468749500744030314569722493522514064117807443096232604642519068770805807561538263479349369064604583558543625945088000000000000000000000 ≤ (2260134781748837673165920692925141563584460851619831817424441041031034354274681923218065742167753346199367939429806933664134434275492286413984062196420334468273762482778071 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (2260134781748837673165920692925141563584460851619831817424441041031034354274681923218065742167753346199367939429806933664134434275492286413984062196420334468273762482778071 : Int) * 1099511627776 < ((357810588624 : Int)+1) * 6945139556728818707469497474745029681468749500744030314569722493522514064117807443096232604642519068770805807561538263479349369064604583558543625945088000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G009082P04LogY * q11EdgeS005G009082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS005G009082P04LogY) * q11EdgeS005G009082P04LogP6) / ((1 : Rat) - (q11EdgeS005G009082P04LogY ^ 2))))) + ((q11EdgeS005G009082P04LogK : Rat) * L2.lo))) = N3.frac (357810588624) 1099511627776 := root129_rdn_cert (357810588624 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (6945139556728818707469497474745029681468749500744030314569722493522514064117807443096232604642519068770805807561538263479349369064604583558543625945088000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((357810589706 : Int)-1) * 6945139556728818707469497474745029681468749500744030314569722493522514064117807443096232604642519068770805807561538263479349369064604583558543625945088000000000000000000000 < (2260134788574416799898758548938050277789835244798977851014618591670384977664667843972073194129420250822559489133249303251115762744029913787899766085447717346395599565754409 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (2260134788574416799898758548938050277789835244798977851014618591670384977664667843972073194129420250822559489133249303251115762744029913787899766085447717346395599565754409 : Int) * 1099511627776 ≤ (357810589706 : Int) * 6945139556728818707469497474745029681468749500744030314569722493522514064117807443096232604642519068770805807561538263479349369064604583558543625945088000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G009082P04LogY * q11EdgeS005G009082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G009082P04LogY) * q11EdgeS005G009082P04LogP6) / ((1 : Rat) - (q11EdgeS005G009082P04LogY ^ 2))))) + ((q11EdgeS005G009082P04LogUp - q11EdgeS005G009082P04LogDown) / q11EdgeS005G009082P04LogDown)) + ((q11EdgeS005G009082P04LogK : Rat) * L2.hi))) = N3.frac (357810589706) 1099511627776 := root129_rup_cert (357810589706 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G009082P04LogPositive.lo = N3.frac (22363161789) (68719476736) := by simp only [q11EdgeS005G009082P04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G009082P04LogPositive.hi = N3.frac (178905294853) (549755813888) := by simp only [q11EdgeS005G009082P04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (357810588624 : Int) * 68719476736 = (22363161789 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G009082P04LogY * q11EdgeS005G009082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS005G009082P04LogY) * q11EdgeS005G009082P04LogP6) / ((1 : Rat) - (q11EdgeS005G009082P04LogY ^ 2))))) + ((q11EdgeS005G009082P04LogK : Rat) * L2.lo))) = q11EdgeS005G009082P04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (357810589706 : Int) * 549755813888 = (178905294853 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G009082P04LogY * q11EdgeS005G009082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G009082P04LogY) * q11EdgeS005G009082P04LogP6) / ((1 : Rat) - (q11EdgeS005G009082P04LogY ^ 2))))) + ((q11EdgeS005G009082P04LogUp - q11EdgeS005G009082P04LogDown) / q11EdgeS005G009082P04LogDown)) + ((q11EdgeS005G009082P04LogK : Rat) * L2.hi))) = q11EdgeS005G009082P04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G009082P04LogValue : QI := ⟨((22363161789 : Rat) / 68719476736), ((178905294853 : Rat) / 549755813888)⟩
theorem q11EdgeS005G009082P04LogValue_exact : logI q11EdgeS005G009082P04LogArgument = q11EdgeS005G009082P04LogValue := by
  refine q11LogI082_exact q11EdgeS005G009082P04LogArgument q11EdgeS005G009082P04LogK q11EdgeS005G009082P04LogPositive q11EdgeS005G009082P04LogValue q11EdgeS005G009082P04LogK_exact q11EdgeS005G009082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G009082P04LogArgument = N3.frac (39385903567183282352282967600117810055321) (28445248654619148752787401572908025000000) := by simp only [q11EdgeS005G009082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (28445248654619148752787401572908025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 28445248654619148752787401572908025000000 < (39385903567183282352282967600117810055321 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G009082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G009082P04LogPositive.lo = N3.frac (22363161789) (68719476736) := by simp only [q11EdgeS005G009082P04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G009082P04LogPositive.hi = N3.frac (178905294853) (549755813888) := by simp only [q11EdgeS005G009082P04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G009082P04LogValue.lo = N3.frac (22363161789) (68719476736) := by simp only [q11EdgeS005G009082P04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G009082P04LogValue.hi = N3.frac (178905294853) (549755813888) := by simp only [q11EdgeS005G009082P04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (22363161789 : Int) * 68719476736 = (22363161789 : Int) * 68719476736 := by decide +kernel
  have hBridge16 : q11EdgeS005G009082P04LogPositive.lo = q11EdgeS005G009082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (178905294853 : Int) * 549755813888 = (178905294853 : Int) * 549755813888 := by decide +kernel
  have hBridge20 : q11EdgeS005G009082P04LogPositive.hi = q11EdgeS005G009082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G009082P04AtanMagnitude : Rat := ((47909170117651431611 : Rat) / 192589239018750000000)
def q11EdgeS005G009082P04AtanReduced : Rat := ((47909170117651431611 : Rat) / 192589239018750000000)
def q11EdgeS005G009082P04AtanRatio : Rat := ((-952558548144273556 : Rat) / 818266126192651431611)
def q11EdgeS005G009082P04AtanDown : Rat := ((-159995197 : Rat) / 137438953472)
def q11EdgeS005G009082P04AtanUp : Rat := ((-1279961575 : Rat) / 1099511627776)
def q11EdgeS005G009082P04AtanIndex : Nat := 1
theorem q11EdgeS005G009082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G009082P04AtanArgument = q11EdgeS005G009082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS005G009082P04AtanArgument = N3.frac (47909170117651431611) (192589239018750000000) := by simp only [q11EdgeS005G009082P04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (192589239018750000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 192589239018750000000 ≤ (47909170117651431611 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G009082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G009082P04AtanMagnitude = N3.frac (47909170117651431611) (192589239018750000000) := by simp only [q11EdgeS005G009082P04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (192589239018750000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (192589239018750000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (47909170117651431611 : Int) * 192589239018750000000 = (47909170117651431611 : Int) * 192589239018750000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G009082P04AtanArgument = q11EdgeS005G009082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G009082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS005G009082P04AtanMagnitude = q11EdgeS005G009082P04AtanReduced := by
  have hBridge1 : q11EdgeS005G009082P04AtanMagnitude = N3.frac (47909170117651431611) (192589239018750000000) := by simp only [q11EdgeS005G009082P04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (192589239018750000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (47909170117651431611 : Int) * 1 ≤ (1 : Int) * 192589239018750000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G009082P04AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G009082P04AtanReduced = N3.frac (47909170117651431611) (192589239018750000000) := by simp only [q11EdgeS005G009082P04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (192589239018750000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (192589239018750000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (47909170117651431611 : Int) * 192589239018750000000 = (47909170117651431611 : Int) * 192589239018750000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G009082P04AtanMagnitude = q11EdgeS005G009082P04AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G009082P04AtanIndex_exact : atIdx q11EdgeS005G009082P04AtanReduced = q11EdgeS005G009082P04AtanIndex := by
  have hBridge1 : q11EdgeS005G009082P04AtanReduced = N3.frac (47909170117651431611) (192589239018750000000) := by simp only [q11EdgeS005G009082P04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt12 : (1 : Int) * 192589239018750000000 ≤ (47909170117651431611 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G009082P04AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (192589239018750000000 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (47909170117651431611 : Int) * 8 < (3 : Int) * 192589239018750000000 := by decide +kernel
  have hBridge25 : q11EdgeS005G009082P04AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G009082P04AtanIndex]
theorem q11EdgeS005G009082P04AtanRatio_exact : (q11EdgeS005G009082P04AtanReduced - (q11EdgeS005G009082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS005G009082P04AtanReduced * ((q11EdgeS005G009082P04AtanIndex : Rat) / 4)) = q11EdgeS005G009082P04AtanRatio := by
  have hBridge1 : q11EdgeS005G009082P04AtanReduced = N3.frac (47909170117651431611) (192589239018750000000) := by simp only [q11EdgeS005G009082P04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G009082P04AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G009082P04AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G009082P04AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G009082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (192589239018750000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (192589239018750000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((47909170117651431611 : Int) * 4 - (1 : Int) * 192589239018750000000) * (192589239018750000000 : Int) = (-238139637036068389 : Int) * 192589239018750000000 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G009082P04AtanReduced - ((q11EdgeS005G009082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (-238139637036068389) (192589239018750000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (192589239018750000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (770356956075000000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (47909170117651431611 : Int) * (1 : Int) * (770356956075000000000 : Int) = (47909170117651431611 : Int) * 192589239018750000000 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G009082P04AtanReduced * ((q11EdgeS005G009082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (47909170117651431611) (770356956075000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (770356956075000000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (770356956075000000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 770356956075000000000 + (47909170117651431611 : Int) * 1) * (770356956075000000000 : Int) = (818266126192651431611 : Int) * 1 * 770356956075000000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G009082P04AtanReduced * ((q11EdgeS005G009082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (818266126192651431611) (770356956075000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (192589239018750000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (770356956075000000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (818266126192651431611 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (818266126192651431611 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-238139637036068389 : Int) * 770356956075000000000 * (818266126192651431611 : Int) = (-952558548144273556 : Int) * 192589239018750000000 * (818266126192651431611 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G009082P04AtanReduced - ((q11EdgeS005G009082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G009082P04AtanReduced * ((q11EdgeS005G009082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-952558548144273556) (818266126192651431611) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G009082P04AtanRatio = N3.frac (-952558548144273556) (818266126192651431611) := by simp only [q11EdgeS005G009082P04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (818266126192651431611 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (818266126192651431611 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-952558548144273556 : Int) * 818266126192651431611 = (-952558548144273556 : Int) * 818266126192651431611 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G009082P04AtanReduced - ((q11EdgeS005G009082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G009082P04AtanReduced * ((q11EdgeS005G009082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G009082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G009082P04AtanDown_exact : rdn q11EdgeS005G009082P04AtanRatio = q11EdgeS005G009082P04AtanDown := by
  have hBridge1 : q11EdgeS005G009082P04AtanRatio = N3.frac (-952558548144273556) (818266126192651431611) := by simp only [q11EdgeS005G009082P04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (818266126192651431611 : Nat) := by decide +kernel
  have hInt3 : (-1279961576 : Int) * 818266126192651431611 ≤ (-952558548144273556 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-952558548144273556 : Int) * 1099511627776 < ((-1279961576 : Int)+1) * 818266126192651431611 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G009082P04AtanRatio) = N3.frac (-1279961576) 1099511627776 := root129_rdn_cert (-1279961576 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G009082P04AtanDown = N3.frac (-159995197) (137438953472) := by simp only [q11EdgeS005G009082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-1279961576 : Int) * 137438953472 = (-159995197 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G009082P04AtanRatio) = q11EdgeS005G009082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G009082P04AtanUp_exact : rup q11EdgeS005G009082P04AtanRatio = q11EdgeS005G009082P04AtanUp := by
  have hBridge1 : q11EdgeS005G009082P04AtanRatio = N3.frac (-952558548144273556) (818266126192651431611) := by simp only [q11EdgeS005G009082P04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (818266126192651431611 : Nat) := by decide +kernel
  have hInt3 : ((-1279961575 : Int)-1) * 818266126192651431611 < (-952558548144273556 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-952558548144273556 : Int) * 1099511627776 ≤ (-1279961575 : Int) * 818266126192651431611 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G009082P04AtanRatio) = N3.frac (-1279961575) 1099511627776 := root129_rup_cert (-1279961575 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G009082P04AtanUp = N3.frac (-1279961575) (1099511627776) := by simp only [q11EdgeS005G009082P04AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-1279961575 : Int) * 1099511627776 = (-1279961575 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G009082P04AtanRatio) = q11EdgeS005G009082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G009082P04AtanH0 : Rat := ((8333001086281384855189129940907585698085612751156496009271133863779182605724130551061610173967772165942580975827597 : Rat) / (3465 * 2 ^ 370))
def q11EdgeS005G009082P04AtanH1 : Rat := ((147048414976184734671283267619236572862521547037500764759865503259900339631960194984398606107 : Rat) / (3465 * 2 ^ 296))
def q11EdgeS005G009082P04AtanH2 : Rat := ((4670806238839380067551070244113985841885190986574921339012134866857597 : Rat) / (3465 * 2 ^ 222))
def q11EdgeS005G009082P04AtanH3 : Rat := ((35324343161834003318862448421679170037579639535 : Rat) / (693 * 2 ^ 148))
def q11EdgeS005G009082P04AtanH4 : Rat := ((207783894860096821783343 : Rat) / (99 * 2 ^ 74))
def q11EdgeS005G009082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G009082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G009082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G009082P04AtanP1 : Rat := ((25598463063068809 : Rat) / (1 * 2 ^ 74))
def q11EdgeS005G009082P04AtanP2 : Rat := ((655281311191298151258808668678481 : Rat) / (1 * 2 ^ 148))
def q11EdgeS005G009082P04AtanP3 : Rat := ((16774194440449743503760562693040268267130400599129 : Rat) / (1 * 2 ^ 222))
def q11EdgeS005G009082P04AtanP4 : Rat := ((429393596796586927734091872094637374966093984560389752206952467361 : Rat) / (1 * 2 ^ 296))
def q11EdgeS005G009082P04AtanP5 : Rat := ((10991816127115691738071777423573550411075797644289671325737011325996879779069643049 : Rat) / (1 * 2 ^ 370))
def q11EdgeS005G009082P04AtanP6 : Rat := ((281373599126015083560615368852909816594430944520847278864395053674796416690096377395139202155558641 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS005G009082P04AtanH6_exact : hsum (-q11EdgeS005G009082P04AtanDown ^ 2) 6 0 = q11EdgeS005G009082P04AtanH6 := by
  have hBridge1 : q11EdgeS005G009082P04AtanDown = N3.frac (-159995197) (137438953472) := by simp only [q11EdgeS005G009082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-159995197 : Int) * (-159995197 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (25598463063068809 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G009082P04AtanDown * q11EdgeS005G009082P04AtanDown) = N3.frac (25598463063068809) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082P04AtanDown ^ 2) = (q11EdgeS005G009082P04AtanDown * q11EdgeS005G009082P04AtanDown) := pow_two q11EdgeS005G009082P04AtanDown
  have hBridge8 : (q11EdgeS005G009082P04AtanDown ^ 2) = N3.frac (25598463063068809) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G009082P04AtanDown ^ 2)) = N3.frac (-25598463063068809) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (25598463063068809) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G009082P04AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G009082P04AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G009082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G009082P04AtanH5_exact : hsum (-q11EdgeS005G009082P04AtanDown ^ 2) 5 1 = q11EdgeS005G009082P04AtanH5 := by
  have hBridge1 : q11EdgeS005G009082P04AtanDown = N3.frac (-159995197) (137438953472) := by simp only [q11EdgeS005G009082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-159995197 : Int) * (-159995197 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (25598463063068809 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G009082P04AtanDown * q11EdgeS005G009082P04AtanDown) = N3.frac (25598463063068809) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082P04AtanDown ^ 2) = (q11EdgeS005G009082P04AtanDown * q11EdgeS005G009082P04AtanDown) := pow_two q11EdgeS005G009082P04AtanDown
  have hBridge8 : (q11EdgeS005G009082P04AtanDown ^ 2) = N3.frac (25598463063068809) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G009082P04AtanDown ^ 2)) = N3.frac (-25598463063068809) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (25598463063068809) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G009082P04AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G009082P04AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G009082P04AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G009082P04AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-25598463063068809 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G009082P04AtanDown ^ 2)) * q11EdgeS005G009082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G009082P04AtanDown ^ 2)) * q11EdgeS005G009082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G009082P04AtanDown ^ 2)) * q11EdgeS005G009082P04AtanH6)) = q11EdgeS005G009082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G009082P04AtanDown ^ 2) 5 0 q11EdgeS005G009082P04AtanH6 q11EdgeS005G009082P04AtanH5 q11EdgeS005G009082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_00f25a49f3879e75 : q11EdgeS005G009082P04AtanH4 = N3.frac (207783894860096821783343) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS005G009082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082P04AtanH4_exact : hsum (-q11EdgeS005G009082P04AtanDown ^ 2) 4 2 = q11EdgeS005G009082P04AtanH4 := by
  have hBridge1 : q11EdgeS005G009082P04AtanDown = N3.frac (-159995197) (137438953472) := by simp only [q11EdgeS005G009082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-159995197 : Int) * (-159995197 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (25598463063068809 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G009082P04AtanDown * q11EdgeS005G009082P04AtanDown) = N3.frac (25598463063068809) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082P04AtanDown ^ 2) = (q11EdgeS005G009082P04AtanDown * q11EdgeS005G009082P04AtanDown) := pow_two q11EdgeS005G009082P04AtanDown
  have hBridge8 : (q11EdgeS005G009082P04AtanDown ^ 2) = N3.frac (25598463063068809) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G009082P04AtanDown ^ 2)) = N3.frac (-25598463063068809) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (25598463063068809) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G009082P04AtanH4 = N3.frac (207783894860096821783343) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_00f25a49f3879e75
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G009082P04AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G009082P04AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-25598463063068809 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-25598463063068809 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G009082P04AtanDown ^ 2)) * q11EdgeS005G009082P04AtanH5) = N3.frac (-25598463063068809) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-25598463063068809 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (207783894860096821783343 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G009082P04AtanDown ^ 2)) * q11EdgeS005G009082P04AtanH5)) = N3.frac (207783894860096821783343) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (207783894860096821783343 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (207783894860096821783343 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G009082P04AtanDown ^ 2)) * q11EdgeS005G009082P04AtanH5)) = q11EdgeS005G009082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G009082P04AtanDown ^ 2) 4 1 q11EdgeS005G009082P04AtanH5 q11EdgeS005G009082P04AtanH4 q11EdgeS005G009082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_90b6b574092a2306 : q11EdgeS005G009082P04AtanH3 = N3.frac (35324343161834003318862448421679170037579639535) (((693 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS005G009082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082P04AtanH3_exact : hsum (-q11EdgeS005G009082P04AtanDown ^ 2) 3 3 = q11EdgeS005G009082P04AtanH3 := by
  have hBridge1 : q11EdgeS005G009082P04AtanDown = N3.frac (-159995197) (137438953472) := by simp only [q11EdgeS005G009082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-159995197 : Int) * (-159995197 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (25598463063068809 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G009082P04AtanDown * q11EdgeS005G009082P04AtanDown) = N3.frac (25598463063068809) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082P04AtanDown ^ 2) = (q11EdgeS005G009082P04AtanDown * q11EdgeS005G009082P04AtanDown) := pow_two q11EdgeS005G009082P04AtanDown
  have hBridge8 : (q11EdgeS005G009082P04AtanDown ^ 2) = N3.frac (25598463063068809) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G009082P04AtanDown ^ 2)) = N3.frac (-25598463063068809) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (25598463063068809) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G009082P04AtanH3 = N3.frac (35324343161834003318862448421679170037579639535) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_90b6b574092a2306
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G009082P04AtanH4 = N3.frac (207783894860096821783343) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_00f25a49f3879e75
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-25598463063068809 : Int) * (207783894860096821783343 : Int) * (((99 * 2 ^ 148 : Nat) : Int) : Int) = (-5318948357676761447046027976369699048487 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G009082P04AtanDown ^ 2)) * q11EdgeS005G009082P04AtanH4) = N3.frac (-5318948357676761447046027976369699048487) (((99 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 148 : Nat) : Int) + (-5318948357676761447046027976369699048487 : Int) * 7) * (((693 * 2 ^ 148 : Nat) : Int) : Int) = (35324343161834003318862448421679170037579639535 : Int) * 7 * ((99 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G009082P04AtanDown ^ 2)) * q11EdgeS005G009082P04AtanH4)) = N3.frac (35324343161834003318862448421679170037579639535) (((693 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (35324343161834003318862448421679170037579639535 : Int) * ((693 * 2 ^ 148 : Nat) : Int) = (35324343161834003318862448421679170037579639535 : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G009082P04AtanDown ^ 2)) * q11EdgeS005G009082P04AtanH4)) = q11EdgeS005G009082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G009082P04AtanDown ^ 2) 3 2 q11EdgeS005G009082P04AtanH4 q11EdgeS005G009082P04AtanH3 q11EdgeS005G009082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_e9e2281dc3538ded : q11EdgeS005G009082P04AtanH2 = N3.frac (4670806238839380067551070244113985841885190986574921339012134866857597) (((3465 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS005G009082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082P04AtanH2_exact : hsum (-q11EdgeS005G009082P04AtanDown ^ 2) 2 4 = q11EdgeS005G009082P04AtanH2 := by
  have hBridge1 : q11EdgeS005G009082P04AtanDown = N3.frac (-159995197) (137438953472) := by simp only [q11EdgeS005G009082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-159995197 : Int) * (-159995197 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (25598463063068809 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G009082P04AtanDown * q11EdgeS005G009082P04AtanDown) = N3.frac (25598463063068809) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082P04AtanDown ^ 2) = (q11EdgeS005G009082P04AtanDown * q11EdgeS005G009082P04AtanDown) := pow_two q11EdgeS005G009082P04AtanDown
  have hBridge8 : (q11EdgeS005G009082P04AtanDown ^ 2) = N3.frac (25598463063068809) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G009082P04AtanDown ^ 2)) = N3.frac (-25598463063068809) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (25598463063068809) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G009082P04AtanH2 = N3.frac (4670806238839380067551070244113985841885190986574921339012134866857597) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_e9e2281dc3538ded
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G009082P04AtanH3 = N3.frac (35324343161834003318862448421679170037579639535) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_90b6b574092a2306
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-25598463063068809 : Int) * (35324343161834003318862448421679170037579639535 : Int) * (((693 * 2 ^ 222 : Nat) : Int) : Int) = (-904248893655374998023942433034464488856926046568667813121763815 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G009082P04AtanDown ^ 2)) * q11EdgeS005G009082P04AtanH3) = N3.frac (-904248893655374998023942433034464488856926046568667813121763815) (((693 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 222 : Nat) : Int) + (-904248893655374998023942433034464488856926046568667813121763815 : Int) * 5) * (((3465 * 2 ^ 222 : Nat) : Int) : Int) = (4670806238839380067551070244113985841885190986574921339012134866857597 : Int) * 5 * ((693 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G009082P04AtanDown ^ 2)) * q11EdgeS005G009082P04AtanH3)) = N3.frac (4670806238839380067551070244113985841885190986574921339012134866857597) (((3465 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (4670806238839380067551070244113985841885190986574921339012134866857597 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) = (4670806238839380067551070244113985841885190986574921339012134866857597 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G009082P04AtanDown ^ 2)) * q11EdgeS005G009082P04AtanH3)) = q11EdgeS005G009082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G009082P04AtanDown ^ 2) 2 3 q11EdgeS005G009082P04AtanH3 q11EdgeS005G009082P04AtanH2 q11EdgeS005G009082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_6be4b97d69653f39 : q11EdgeS005G009082P04AtanH1 = N3.frac (147048414976184734671283267619236572862521547037500764759865503259900339631960194984398606107) (((3465 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS005G009082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082P04AtanH1_exact : hsum (-q11EdgeS005G009082P04AtanDown ^ 2) 1 5 = q11EdgeS005G009082P04AtanH1 := by
  have hBridge1 : q11EdgeS005G009082P04AtanDown = N3.frac (-159995197) (137438953472) := by simp only [q11EdgeS005G009082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-159995197 : Int) * (-159995197 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (25598463063068809 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G009082P04AtanDown * q11EdgeS005G009082P04AtanDown) = N3.frac (25598463063068809) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082P04AtanDown ^ 2) = (q11EdgeS005G009082P04AtanDown * q11EdgeS005G009082P04AtanDown) := pow_two q11EdgeS005G009082P04AtanDown
  have hBridge8 : (q11EdgeS005G009082P04AtanDown ^ 2) = N3.frac (25598463063068809) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G009082P04AtanDown ^ 2)) = N3.frac (-25598463063068809) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (25598463063068809) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G009082P04AtanH1 = N3.frac (147048414976184734671283267619236572862521547037500764759865503259900339631960194984398606107) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_6be4b97d69653f39
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G009082P04AtanH2 = N3.frac (4670806238839380067551070244113985841885190986574921339012134866857597) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_e9e2281dc3538ded
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-25598463063068809 : Int) * (4670806238839380067551070244113985841885190986574921339012134866857597 : Int) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (-119565460979681220155512815413138381327630259008332930885427869060444705673493215391973 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G009082P04AtanDown ^ 2)) * q11EdgeS005G009082P04AtanH2) = N3.frac (-119565460979681220155512815413138381327630259008332930885427869060444705673493215391973) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) + (-119565460979681220155512815413138381327630259008332930885427869060444705673493215391973 : Int) * 3) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (147048414976184734671283267619236572862521547037500764759865503259900339631960194984398606107 : Int) * 3 * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G009082P04AtanDown ^ 2)) * q11EdgeS005G009082P04AtanH2)) = N3.frac (147048414976184734671283267619236572862521547037500764759865503259900339631960194984398606107) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (147048414976184734671283267619236572862521547037500764759865503259900339631960194984398606107 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) = (147048414976184734671283267619236572862521547037500764759865503259900339631960194984398606107 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G009082P04AtanDown ^ 2)) * q11EdgeS005G009082P04AtanH2)) = q11EdgeS005G009082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G009082P04AtanDown ^ 2) 1 4 q11EdgeS005G009082P04AtanH2 q11EdgeS005G009082P04AtanH1 q11EdgeS005G009082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_b26a7bb72aeac927 : q11EdgeS005G009082P04AtanH0 = N3.frac (8333001086281384855189129940907585698085612751156496009271133863779182605724130551061610173967772165942580975827597) (((3465 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS005G009082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082P04AtanH0_exact : hsum (-q11EdgeS005G009082P04AtanDown ^ 2) 0 6 = q11EdgeS005G009082P04AtanH0 := by
  have hBridge1 : q11EdgeS005G009082P04AtanDown = N3.frac (-159995197) (137438953472) := by simp only [q11EdgeS005G009082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-159995197 : Int) * (-159995197 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (25598463063068809 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G009082P04AtanDown * q11EdgeS005G009082P04AtanDown) = N3.frac (25598463063068809) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082P04AtanDown ^ 2) = (q11EdgeS005G009082P04AtanDown * q11EdgeS005G009082P04AtanDown) := pow_two q11EdgeS005G009082P04AtanDown
  have hBridge8 : (q11EdgeS005G009082P04AtanDown ^ 2) = N3.frac (25598463063068809) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G009082P04AtanDown ^ 2)) = N3.frac (-25598463063068809) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (25598463063068809) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G009082P04AtanH0 = N3.frac (8333001086281384855189129940907585698085612751156496009271133863779182605724130551061610173967772165942580975827597) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_b26a7bb72aeac927
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G009082P04AtanH1 = N3.frac (147048414976184734671283267619236572862521547037500764759865503259900339631960194984398606107) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_6be4b97d69653f39
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-25598463063068809 : Int) * (147048414976184734671283267619236572862521547037500764759865503259900339631960194984398606107 : Int) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (-3764213419250679209533396468368967689041578048223177647669772540168826518543698548064141128755407209428616563 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G009082P04AtanDown ^ 2)) * q11EdgeS005G009082P04AtanH1) = N3.frac (-3764213419250679209533396468368967689041578048223177647669772540168826518543698548064141128755407209428616563) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) + (-3764213419250679209533396468368967689041578048223177647669772540168826518543698548064141128755407209428616563 : Int) * 1) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (8333001086281384855189129940907585698085612751156496009271133863779182605724130551061610173967772165942580975827597 : Int) * 1 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G009082P04AtanDown ^ 2)) * q11EdgeS005G009082P04AtanH1)) = N3.frac (8333001086281384855189129940907585698085612751156496009271133863779182605724130551061610173967772165942580975827597) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8333001086281384855189129940907585698085612751156496009271133863779182605724130551061610173967772165942580975827597 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) = (8333001086281384855189129940907585698085612751156496009271133863779182605724130551061610173967772165942580975827597 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G009082P04AtanDown ^ 2)) * q11EdgeS005G009082P04AtanH1)) = q11EdgeS005G009082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G009082P04AtanDown ^ 2) 0 5 q11EdgeS005G009082P04AtanH1 q11EdgeS005G009082P04AtanH0 q11EdgeS005G009082P04AtanH1_exact hBridge33
theorem q11EdgeS005G009082P04AtanP0_exact : (q11EdgeS005G009082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G009082P04AtanP0 := by
  have hBridge1 : q11EdgeS005G009082P04AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G009082P04AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G009082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_d1245e1f3322b828 : q11EdgeS005G009082P04AtanP1 = N3.frac (25598463063068809) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS005G009082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082P04AtanP1_exact : (q11EdgeS005G009082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G009082P04AtanP1 := by
  have hBridge1 : q11EdgeS005G009082P04AtanP1 = N3.frac (25598463063068809) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_d1245e1f3322b828
  have hBridge2 : q11EdgeS005G009082P04AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G009082P04AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G009082P04AtanDown = N3.frac (-159995197) (137438953472) := by simp only [q11EdgeS005G009082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-159995197 : Int) * (-159995197 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (25598463063068809 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G009082P04AtanDown * q11EdgeS005G009082P04AtanDown) = N3.frac (25598463063068809) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G009082P04AtanDown ^ 2) = (q11EdgeS005G009082P04AtanDown * q11EdgeS005G009082P04AtanDown) := pow_two q11EdgeS005G009082P04AtanDown
  have hBridge10 : (q11EdgeS005G009082P04AtanDown ^ 2) = N3.frac (25598463063068809) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (25598463063068809 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (25598463063068809 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G009082P04AtanP0 * (q11EdgeS005G009082P04AtanDown ^ 2)) = N3.frac (25598463063068809) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (25598463063068809 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (25598463063068809 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G009082P04AtanP0 * (q11EdgeS005G009082P04AtanDown ^ 2)) = q11EdgeS005G009082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G009082P04AtanDown ^ 2) 0 q11EdgeS005G009082P04AtanP0 q11EdgeS005G009082P04AtanP1 q11EdgeS005G009082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_79b6cdabd86ebbec : q11EdgeS005G009082P04AtanP2 = N3.frac (655281311191298151258808668678481) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS005G009082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082P04AtanP2_exact : (q11EdgeS005G009082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G009082P04AtanP2 := by
  have hBridge1 : q11EdgeS005G009082P04AtanP2 = N3.frac (655281311191298151258808668678481) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_79b6cdabd86ebbec
  have hBridge2 : q11EdgeS005G009082P04AtanP1 = N3.frac (25598463063068809) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_d1245e1f3322b828
  have hBridge3 : q11EdgeS005G009082P04AtanDown = N3.frac (-159995197) (137438953472) := by simp only [q11EdgeS005G009082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-159995197 : Int) * (-159995197 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (25598463063068809 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G009082P04AtanDown * q11EdgeS005G009082P04AtanDown) = N3.frac (25598463063068809) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G009082P04AtanDown ^ 2) = (q11EdgeS005G009082P04AtanDown * q11EdgeS005G009082P04AtanDown) := pow_two q11EdgeS005G009082P04AtanDown
  have hBridge10 : (q11EdgeS005G009082P04AtanDown ^ 2) = N3.frac (25598463063068809) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (25598463063068809 : Int) * (25598463063068809 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (655281311191298151258808668678481 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G009082P04AtanP1 * (q11EdgeS005G009082P04AtanDown ^ 2)) = N3.frac (655281311191298151258808668678481) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (655281311191298151258808668678481 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (655281311191298151258808668678481 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G009082P04AtanP1 * (q11EdgeS005G009082P04AtanDown ^ 2)) = q11EdgeS005G009082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G009082P04AtanDown ^ 2) 1 q11EdgeS005G009082P04AtanP1 q11EdgeS005G009082P04AtanP2 q11EdgeS005G009082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_e7dcd34f73f69603 : q11EdgeS005G009082P04AtanP3 = N3.frac (16774194440449743503760562693040268267130400599129) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS005G009082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082P04AtanP3_exact : (q11EdgeS005G009082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G009082P04AtanP3 := by
  have hBridge1 : q11EdgeS005G009082P04AtanP3 = N3.frac (16774194440449743503760562693040268267130400599129) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_e7dcd34f73f69603
  have hBridge2 : q11EdgeS005G009082P04AtanP2 = N3.frac (655281311191298151258808668678481) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_79b6cdabd86ebbec
  have hBridge3 : q11EdgeS005G009082P04AtanDown = N3.frac (-159995197) (137438953472) := by simp only [q11EdgeS005G009082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-159995197 : Int) * (-159995197 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (25598463063068809 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G009082P04AtanDown * q11EdgeS005G009082P04AtanDown) = N3.frac (25598463063068809) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G009082P04AtanDown ^ 2) = (q11EdgeS005G009082P04AtanDown * q11EdgeS005G009082P04AtanDown) := pow_two q11EdgeS005G009082P04AtanDown
  have hBridge10 : (q11EdgeS005G009082P04AtanDown ^ 2) = N3.frac (25598463063068809) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (655281311191298151258808668678481 : Int) * (25598463063068809 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (16774194440449743503760562693040268267130400599129 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G009082P04AtanP2 * (q11EdgeS005G009082P04AtanDown ^ 2)) = N3.frac (16774194440449743503760562693040268267130400599129) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (16774194440449743503760562693040268267130400599129 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (16774194440449743503760562693040268267130400599129 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G009082P04AtanP2 * (q11EdgeS005G009082P04AtanDown ^ 2)) = q11EdgeS005G009082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G009082P04AtanDown ^ 2) 2 q11EdgeS005G009082P04AtanP2 q11EdgeS005G009082P04AtanP3 q11EdgeS005G009082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_6413d0a9cf91be0e : q11EdgeS005G009082P04AtanP4 = N3.frac (429393596796586927734091872094637374966093984560389752206952467361) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS005G009082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082P04AtanP4_exact : (q11EdgeS005G009082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G009082P04AtanP4 := by
  have hBridge1 : q11EdgeS005G009082P04AtanP4 = N3.frac (429393596796586927734091872094637374966093984560389752206952467361) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_6413d0a9cf91be0e
  have hBridge2 : q11EdgeS005G009082P04AtanP3 = N3.frac (16774194440449743503760562693040268267130400599129) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_e7dcd34f73f69603
  have hBridge3 : q11EdgeS005G009082P04AtanDown = N3.frac (-159995197) (137438953472) := by simp only [q11EdgeS005G009082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-159995197 : Int) * (-159995197 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (25598463063068809 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G009082P04AtanDown * q11EdgeS005G009082P04AtanDown) = N3.frac (25598463063068809) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G009082P04AtanDown ^ 2) = (q11EdgeS005G009082P04AtanDown * q11EdgeS005G009082P04AtanDown) := pow_two q11EdgeS005G009082P04AtanDown
  have hBridge10 : (q11EdgeS005G009082P04AtanDown ^ 2) = N3.frac (25598463063068809) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (16774194440449743503760562693040268267130400599129 : Int) * (25598463063068809 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (429393596796586927734091872094637374966093984560389752206952467361 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G009082P04AtanP3 * (q11EdgeS005G009082P04AtanDown ^ 2)) = N3.frac (429393596796586927734091872094637374966093984560389752206952467361) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (429393596796586927734091872094637374966093984560389752206952467361 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (429393596796586927734091872094637374966093984560389752206952467361 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G009082P04AtanP3 * (q11EdgeS005G009082P04AtanDown ^ 2)) = q11EdgeS005G009082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G009082P04AtanDown ^ 2) 3 q11EdgeS005G009082P04AtanP3 q11EdgeS005G009082P04AtanP4 q11EdgeS005G009082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_949ba5a1501665e9 : q11EdgeS005G009082P04AtanP5 = N3.frac (10991816127115691738071777423573550411075797644289671325737011325996879779069643049) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS005G009082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082P04AtanP5_exact : (q11EdgeS005G009082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G009082P04AtanP5 := by
  have hBridge1 : q11EdgeS005G009082P04AtanP5 = N3.frac (10991816127115691738071777423573550411075797644289671325737011325996879779069643049) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_949ba5a1501665e9
  have hBridge2 : q11EdgeS005G009082P04AtanP4 = N3.frac (429393596796586927734091872094637374966093984560389752206952467361) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_6413d0a9cf91be0e
  have hBridge3 : q11EdgeS005G009082P04AtanDown = N3.frac (-159995197) (137438953472) := by simp only [q11EdgeS005G009082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-159995197 : Int) * (-159995197 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (25598463063068809 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G009082P04AtanDown * q11EdgeS005G009082P04AtanDown) = N3.frac (25598463063068809) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G009082P04AtanDown ^ 2) = (q11EdgeS005G009082P04AtanDown * q11EdgeS005G009082P04AtanDown) := pow_two q11EdgeS005G009082P04AtanDown
  have hBridge10 : (q11EdgeS005G009082P04AtanDown ^ 2) = N3.frac (25598463063068809) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (429393596796586927734091872094637374966093984560389752206952467361 : Int) * (25598463063068809 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (10991816127115691738071777423573550411075797644289671325737011325996879779069643049 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G009082P04AtanP4 * (q11EdgeS005G009082P04AtanDown ^ 2)) = N3.frac (10991816127115691738071777423573550411075797644289671325737011325996879779069643049) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10991816127115691738071777423573550411075797644289671325737011325996879779069643049 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (10991816127115691738071777423573550411075797644289671325737011325996879779069643049 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G009082P04AtanP4 * (q11EdgeS005G009082P04AtanDown ^ 2)) = q11EdgeS005G009082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G009082P04AtanDown ^ 2) 4 q11EdgeS005G009082P04AtanP4 q11EdgeS005G009082P04AtanP5 q11EdgeS005G009082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_c3821482624a57c0 : q11EdgeS005G009082P04AtanP6 = N3.frac (281373599126015083560615368852909816594430944520847278864395053674796416690096377395139202155558641) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS005G009082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082P04AtanP6_exact : (q11EdgeS005G009082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G009082P04AtanP6 := by
  have hBridge1 : q11EdgeS005G009082P04AtanP6 = N3.frac (281373599126015083560615368852909816594430944520847278864395053674796416690096377395139202155558641) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_c3821482624a57c0
  have hBridge2 : q11EdgeS005G009082P04AtanP5 = N3.frac (10991816127115691738071777423573550411075797644289671325737011325996879779069643049) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_949ba5a1501665e9
  have hBridge3 : q11EdgeS005G009082P04AtanDown = N3.frac (-159995197) (137438953472) := by simp only [q11EdgeS005G009082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-159995197 : Int) * (-159995197 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (25598463063068809 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G009082P04AtanDown * q11EdgeS005G009082P04AtanDown) = N3.frac (25598463063068809) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G009082P04AtanDown ^ 2) = (q11EdgeS005G009082P04AtanDown * q11EdgeS005G009082P04AtanDown) := pow_two q11EdgeS005G009082P04AtanDown
  have hBridge10 : (q11EdgeS005G009082P04AtanDown ^ 2) = N3.frac (25598463063068809) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10991816127115691738071777423573550411075797644289671325737011325996879779069643049 : Int) * (25598463063068809 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (281373599126015083560615368852909816594430944520847278864395053674796416690096377395139202155558641 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G009082P04AtanP5 * (q11EdgeS005G009082P04AtanDown ^ 2)) = N3.frac (281373599126015083560615368852909816594430944520847278864395053674796416690096377395139202155558641) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (281373599126015083560615368852909816594430944520847278864395053674796416690096377395139202155558641 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (281373599126015083560615368852909816594430944520847278864395053674796416690096377395139202155558641 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G009082P04AtanP5 * (q11EdgeS005G009082P04AtanDown ^ 2)) = q11EdgeS005G009082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G009082P04AtanDown ^ 2) 5 q11EdgeS005G009082P04AtanP5 q11EdgeS005G009082P04AtanP6 q11EdgeS005G009082P04AtanP5_exact hBridge19
def q11EdgeS005G009082P04AtanSeries : QI := ⟨((-327394527193179803821883587913763629440538156940427886470053866497218498941309475600096185910036147663830178462992129854987563072361483198439931733 : Rat) / (45045 * 2 ^ 481)), ((-327394526937395035572699116157558231266723254987850072506134802224656026397945785237444777280710579669230454943062519376053417544704560730893402283 : Rat) / (45045 * 2 ^ 481))⟩
def q11EdgeS005G009082P04AtanShifted : QI := ⟨((6539344293242164330657230637839636939910884654652414972300294166558527561589443328242264624643149964715888564669572147487595942029753685061475526436477921322881723 : Rat) / (4295825958251953125 * 2 ^ 481)), ((6539344293266557867111589799746083480593119522779924138916133311991756719466904436578517875578692160744395461372329944141583040912153431744677158526845635560713541 : Rat) / (4295825958251953125 * 2 ^ 481))⟩
def q11EdgeS005G009082P04AtanPositive : QI := ⟨((6539344293242164330657230637839636939910884654652414972300294166558527561589443328242264624643149964715888564669572147487595942029753685061475526436477921322881723 : Rat) / (4295825958251953125 * 2 ^ 481)), ((6539344293266557867111589799746083480593119522779924138916133311991756719466904436578517875578692160744395461372329944141583040912153431744677158526845635560713541 : Rat) / (4295825958251953125 * 2 ^ 481))⟩
def q11EdgeS005G009082P04AtanValue : QI := ⟨((268076927667 : Rat) / 1099511627776), ((268076927669 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_f8696ccd0671b7a5 : q11EdgeS005G009082P04AtanSeries.lo = N3.frac (-327394527193179803821883587913763629440538156940427886470053866497218498941309475600096185910036147663830178462992129854987563072361483198439931733) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G009082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_df51ef1c55639f92 : q11EdgeS005G009082P04AtanSeries.hi = N3.frac (-327394526937395035572699116157558231266723254987850072506134802224656026397945785237444777280710579669230454943062519376053417544704560730893402283) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G009082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082P04AtanSeries_exact : atser q11EdgeS005G009082P04AtanRatio = q11EdgeS005G009082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G009082P04AtanRatio q11EdgeS005G009082P04AtanDown q11EdgeS005G009082P04AtanUp q11EdgeS005G009082P04AtanH0 q11EdgeS005G009082P04AtanP6 q11EdgeS005G009082P04AtanSeries
    q11EdgeS005G009082P04AtanDown_exact q11EdgeS005G009082P04AtanUp_exact q11EdgeS005G009082P04AtanH0_exact q11EdgeS005G009082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G009082P04AtanDown = N3.frac (-159995197) (137438953472) := by simp only [q11EdgeS005G009082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G009082P04AtanUp = N3.frac (-1279961575) (1099511627776) := by simp only [q11EdgeS005G009082P04AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G009082P04AtanH0 = N3.frac (8333001086281384855189129940907585698085612751156496009271133863779182605724130551061610173967772165942580975827597) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_b26a7bb72aeac927
  have hBridge7 : q11EdgeS005G009082P04AtanP6 = N3.frac (281373599126015083560615368852909816594430944520847278864395053674796416690096377395139202155558641) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_c3821482624a57c0
  have hInt8 : 0 < (137438953472 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-159995197 : Int) * 1 < (0 : Int) * 137438953472 := by decide +kernel
  have hBridge11 : q11EdgeS005G009082P04AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-159995197 : Int) * (8333001086281384855189129940907585698085612751156496009271133863779182605724130551061610173967772165942580975827597 : Int) * (((3465 * 2 ^ 407 : Nat) : Int) : Int) = (-1333240150400804167338801317154107532559590134986995556833048888948721485501805595170820878921177979341099933915988620051609 : Int) * 137438953472 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G009082P04AtanDown * q11EdgeS005G009082P04AtanH0) = N3.frac (-1333240150400804167338801317154107532559590134986995556833048888948721485501805595170820878921177979341099933915988620051609) (((3465 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G009082P04AtanDown) = N3.frac (159995197) (137438953472) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-159995197) (137438953472))
  have hInt18 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (159995197 : Int) * (281373599126015083560615368852909816594430944520847278864395053674796416690096377395139202155558641 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (45018424422765811119252117380848970129259848071509030988822822898524626623226057850321643491301429411847277 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G009082P04AtanDown) * q11EdgeS005G009082P04AtanP6) = N3.frac (45018424422765811119252117380848970129259848071509030988822822898524626623226057850321643491301429411847277) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (45018424422765811119252117380848970129259848071509030988822822898524626623226057850321643491301429411847277 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (45018424422765811119252117380848970129259848071509030988822822898524626623226057850321643491301429411847277 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G009082P04AtanDown) * q11EdgeS005G009082P04AtanP6) / (13 : Rat)) = N3.frac (45018424422765811119252117380848970129259848071509030988822822898524626623226057850321643491301429411847277) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-1333240150400804167338801317154107532559590134986995556833048888948721485501805595170820878921177979341099933915988620051609 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (45018424422765811119252117380848970129259848071509030988822822898524626623226057850321643491301429411847277 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (-327394527193179803821883587913763629440538156940427886470053866497218498941309475600096185910036147663830178462992129854987563072361483198439931733 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G009082P04AtanDown * q11EdgeS005G009082P04AtanH0) - (((-q11EdgeS005G009082P04AtanDown) * q11EdgeS005G009082P04AtanP6) / (13 : Rat))) = N3.frac (-327394527193179803821883587913763629440538156940427886470053866497218498941309475600096185910036147663830178462992129854987563072361483198439931733) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-1333240150400804167338801317154107532559590134986995556833048888948721485501805595170820878921177979341099933915988620051609 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (45018424422765811119252117380848970129259848071509030988822822898524626623226057850321643491301429411847277 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (-327394527193179803821883587913763629128560475690660815413636693047935135945538728464538601157493984977054515964035548952258573677642577374338302123 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G009082P04AtanDown * q11EdgeS005G009082P04AtanH0) + (((-q11EdgeS005G009082P04AtanDown) * q11EdgeS005G009082P04AtanP6) / (13 : Rat))) = N3.frac (-327394527193179803821883587913763629128560475690660815413636693047935135945538728464538601157493984977054515964035548952258573677642577374338302123) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-1279961575 : Int) * 137438953472 - (-159995197 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := by decide +kernel
  have hBridge44 : (q11EdgeS005G009082P04AtanUp - q11EdgeS005G009082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-327394527193179803821883587913763629128560475690660815413636693047935135945538728464538601157493984977054515964035548952258573677642577374338302123 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 481 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (-327394526937395035572699116157558231266723254987850072506134802224656026397945785237444777280710579669230454943062519376053417544704560730893402283 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G009082P04AtanDown * q11EdgeS005G009082P04AtanH0) + (((-q11EdgeS005G009082P04AtanDown) * q11EdgeS005G009082P04AtanP6) / (13 : Rat))) + (q11EdgeS005G009082P04AtanUp - q11EdgeS005G009082P04AtanDown)) = N3.frac (-327394526937395035572699116157558231266723254987850072506134802224656026397945785237444777280710579669230454943062519376053417544704560730893402283) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G009082P04AtanSeries.lo = N3.frac (-327394527193179803821883587913763629440538156940427886470053866497218498941309475600096185910036147663830178462992129854987563072361483198439931733) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_f8696ccd0671b7a5
  have hBridge53 : q11EdgeS005G009082P04AtanSeries.hi = N3.frac (-327394526937395035572699116157558231266723254987850072506134802224656026397945785237444777280710579669230454943062519376053417544704560730893402283) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_df51ef1c55639f92
  have hInt54 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-327394527193179803821883587913763629440538156940427886470053866497218498941309475600096185910036147663830178462992129854987563072361483198439931733 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (-327394527193179803821883587913763629440538156940427886470053866497218498941309475600096185910036147663830178462992129854987563072361483198439931733 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G009082P04AtanDown * q11EdgeS005G009082P04AtanH0) - (((-q11EdgeS005G009082P04AtanDown) * q11EdgeS005G009082P04AtanP6) / (13 : Rat))) = q11EdgeS005G009082P04AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-327394526937395035572699116157558231266723254987850072506134802224656026397945785237444777280710579669230454943062519376053417544704560730893402283 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (-327394526937395035572699116157558231266723254987850072506134802224656026397945785237444777280710579669230454943062519376053417544704560730893402283 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G009082P04AtanDown * q11EdgeS005G009082P04AtanH0) + (((-q11EdgeS005G009082P04AtanDown) * q11EdgeS005G009082P04AtanP6) / (13 : Rat))) + (q11EdgeS005G009082P04AtanUp - q11EdgeS005G009082P04AtanDown)) = q11EdgeS005G009082P04AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_bc72216c3937384c : q11EdgeS005G009082P04AtanShifted.lo = N3.frac (6539344293242164330657230637839636939910884654652414972300294166558527561589443328242264624643149964715888564669572147487595942029753685061475526436477921322881723) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G009082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3479602b8980beec : q11EdgeS005G009082P04AtanShifted.hi = N3.frac (6539344293266557867111589799746083480593119522779924138916133311991756719466904436578517875578692160744395461372329944141583040912153431744677158526845635560713541) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G009082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082P04AtanShifted_exact : atanS q11EdgeS005G009082P04AtanReduced = q11EdgeS005G009082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G009082P04AtanReduced q11EdgeS005G009082P04AtanRatio q11EdgeS005G009082P04AtanIndex q11EdgeS005G009082P04AtanSeries q11EdgeS005G009082P04AtanShifted
    q11EdgeS005G009082P04AtanIndex_exact q11EdgeS005G009082P04AtanRatio_exact q11EdgeS005G009082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G009082P04AtanSeries.lo = N3.frac (-327394527193179803821883587913763629440538156940427886470053866497218498941309475600096185910036147663830178462992129854987563072361483198439931733) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_f8696ccd0671b7a5
  have hBridge9 : q11EdgeS005G009082P04AtanSeries.hi = N3.frac (-327394526937395035572699116157558231266723254987850072506134802224656026397945785237444777280710579669230454943062519376053417544704560730893402283) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_df51ef1c55639f92
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (-327394527193179803821883587913763629440538156940427886470053866497218498941309475600096185910036147663830178462992129854987563072361483198439931733 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) = (6539344293242164330657230637839636939910884654652414972300294166558527561589443328242264624643149964715888564669572147487595942029753685061475526436477921322881723 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G009082P04AtanSeries.lo) = N3.frac (6539344293242164330657230637839636939910884654652414972300294166558527561589443328242264624643149964715888564669572147487595942029753685061475526436477921322881723) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (-327394526937395035572699116157558231266723254987850072506134802224656026397945785237444777280710579669230454943062519376053417544704560730893402283 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) = (6539344293266557867111589799746083480593119522779924138916133311991756719466904436578517875578692160744395461372329944141583040912153431744677158526845635560713541 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G009082P04AtanSeries.hi) = N3.frac (6539344293266557867111589799746083480593119522779924138916133311991756719466904436578517875578692160744395461372329944141583040912153431744677158526845635560713541) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G009082P04AtanShifted.lo = N3.frac (6539344293242164330657230637839636939910884654652414972300294166558527561589443328242264624643149964715888564669572147487595942029753685061475526436477921322881723) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_bc72216c3937384c
  have hBridge21 : q11EdgeS005G009082P04AtanShifted.hi = N3.frac (6539344293266557867111589799746083480593119522779924138916133311991756719466904436578517875578692160744395461372329944141583040912153431744677158526845635560713541) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_3479602b8980beec
  have hInt22 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (6539344293242164330657230637839636939910884654652414972300294166558527561589443328242264624643149964715888564669572147487595942029753685061475526436477921322881723 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (6539344293242164330657230637839636939910884654652414972300294166558527561589443328242264624643149964715888564669572147487595942029753685061475526436477921322881723 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G009082P04AtanSeries.lo) = q11EdgeS005G009082P04AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (6539344293266557867111589799746083480593119522779924138916133311991756719466904436578517875578692160744395461372329944141583040912153431744677158526845635560713541 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (6539344293266557867111589799746083480593119522779924138916133311991756719466904436578517875578692160744395461372329944141583040912153431744677158526845635560713541 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G009082P04AtanSeries.hi) = q11EdgeS005G009082P04AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G009082P04AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_f1e7268c769a266e : q11EdgeS005G009082P04AtanPositive.lo = N3.frac (6539344293242164330657230637839636939910884654652414972300294166558527561589443328242264624643149964715888564669572147487595942029753685061475526436477921322881723) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G009082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c7968b5d2b5231e8 : q11EdgeS005G009082P04AtanPositive.hi = N3.frac (6539344293266557867111589799746083480593119522779924138916133311991756719466904436578517875578692160744395461372329944141583040912153431744677158526845635560713541) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G009082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082P04AtanPositive_exact : atanP q11EdgeS005G009082P04AtanMagnitude = q11EdgeS005G009082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G009082P04AtanMagnitude q11EdgeS005G009082P04AtanReduced q11EdgeS005G009082P04AtanShifted q11EdgeS005G009082P04AtanPositive
    q11EdgeS005G009082P04AtanReduced_exact q11EdgeS005G009082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G009082P04AtanMagnitude = N3.frac (47909170117651431611) (192589239018750000000) := by simp only [q11EdgeS005G009082P04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (192589239018750000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (47909170117651431611 : Int) * 1 ≤ (1 : Int) * 192589239018750000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G009082P04AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G009082P04AtanShifted.lo = N3.frac (6539344293242164330657230637839636939910884654652414972300294166558527561589443328242264624643149964715888564669572147487595942029753685061475526436477921322881723) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_bc72216c3937384c
  have hBridge10 : q11EdgeS005G009082P04AtanShifted.hi = N3.frac (6539344293266557867111589799746083480593119522779924138916133311991756719466904436578517875578692160744395461372329944141583040912153431744677158526845635560713541) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_3479602b8980beec
  have hBridge11 : q11EdgeS005G009082P04AtanPositive.lo = N3.frac (6539344293242164330657230637839636939910884654652414972300294166558527561589443328242264624643149964715888564669572147487595942029753685061475526436477921322881723) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_f1e7268c769a266e
  have hBridge12 : q11EdgeS005G009082P04AtanPositive.hi = N3.frac (6539344293266557867111589799746083480593119522779924138916133311991756719466904436578517875578692160744395461372329944141583040912153431744677158526845635560713541) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_c7968b5d2b5231e8
  have hInt13 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt14 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt15 : (6539344293242164330657230637839636939910884654652414972300294166558527561589443328242264624643149964715888564669572147487595942029753685061475526436477921322881723 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (6539344293242164330657230637839636939910884654652414972300294166558527561589443328242264624643149964715888564669572147487595942029753685061475526436477921322881723 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G009082P04AtanShifted.lo = q11EdgeS005G009082P04AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt19 : (6539344293266557867111589799746083480593119522779924138916133311991756719466904436578517875578692160744395461372329944141583040912153431744677158526845635560713541 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (6539344293266557867111589799746083480593119522779924138916133311991756719466904436578517875578692160744395461372329944141583040912153431744677158526845635560713541 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G009082P04AtanShifted.hi = q11EdgeS005G009082P04AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G009082P04AtanValue_exact : atanI q11EdgeS005G009082P04AtanArgument = q11EdgeS005G009082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G009082P04AtanArgument q11EdgeS005G009082P04AtanMagnitude q11EdgeS005G009082P04AtanPositive q11EdgeS005G009082P04AtanValue
    q11EdgeS005G009082P04AtanMagnitude_exact q11EdgeS005G009082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G009082P04AtanArgument = N3.frac (47909170117651431611) (192589239018750000000) := by simp only [q11EdgeS005G009082P04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (192589239018750000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 192589239018750000000 ≤ (47909170117651431611 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G009082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G009082P04AtanPositive.lo = N3.frac (6539344293242164330657230637839636939910884654652414972300294166558527561589443328242264624643149964715888564669572147487595942029753685061475526436477921322881723) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_f1e7268c769a266e
  have hBridge10 : q11EdgeS005G009082P04AtanPositive.hi = N3.frac (6539344293266557867111589799746083480593119522779924138916133311991756719466904436578517875578692160744395461372329944141583040912153431744677158526845635560713541) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_c7968b5d2b5231e8
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (268076927667 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) ≤ (6539344293242164330657230637839636939910884654652414972300294166558527561589443328242264624643149964715888564669572147487595942029753685061475526436477921322881723 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 5240068254411923865537962570075073031772743878532937022492212331843702804783431173187724749066171183153706302173914194634547560445666164113431938006542530849538048 rfl
  have hInt13 : (6539344293242164330657230637839636939910884654652414972300294166558527561589443328242264624643149964715888564669572147487595942029753685061475526436477921322881723 : Int) * 1099511627776 < ((268076927667 : Int)+1) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 21580908660753761800085520556762309521794303876964733244698859225453978998945882173354478851339521077759075243915975585090613813546021765349352061993457469150461951 rfl
  have hBridge14 : (rdn q11EdgeS005G009082P04AtanPositive.lo) = N3.frac (268076927667) 1099511627776 := root129_rdn_cert (268076927667 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((268076927669 : Int)-1) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) < (6539344293266557867111589799746083480593119522779924138916133311991756719466904436578517875578692160744395461372329944141583040912153431744677158526845635560713541 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 5240068313391875838610646816685955898628001033177762814771728872418977369981012915755315957097779414732436983384585747600602059231061729550730950041415940954914815 rfl
  have hInt17 : (6539344293266557867111589799746083480593119522779924138916133311991756719466904436578517875578692160744395461372329944141583040912153431744677158526845635560713541 : Int) * 1099511627776 ≤ (268076927669 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 21580908601773809827012836310151426654939046722319907452419342684878704433748300430786887643307912846180344562705304032124559314760626199912053049958584059045085184 rfl
  have hBridge18 : (rup q11EdgeS005G009082P04AtanPositive.hi) = N3.frac (268076927669) 1099511627776 := root129_rup_cert (268076927669 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G009082P04AtanValue.lo = N3.frac (268076927667) (1099511627776) := by simp only [q11EdgeS005G009082P04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G009082P04AtanValue.hi = N3.frac (268076927669) (1099511627776) := by simp only [q11EdgeS005G009082P04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (268076927667 : Int) * 1099511627776 = (268076927667 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G009082P04AtanPositive.lo) = q11EdgeS005G009082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (268076927669 : Int) * 1099511627776 = (268076927669 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G009082P04AtanPositive.hi) = q11EdgeS005G009082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G009082P04 : EV := ⟨⟨((44606731177 : Rat) / 1099511627776), ((22303365667 : Rat) / 549755813888)⟩, ⟨((22363161789 : Rat) / 137438953472), ((178905294853 : Rat) / 1099511627776)⟩, ⟨((268076927667 : Rat) / 1099511627776), ((268076927669 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G009082P04AtU_exact : edge q11EdgeS005G009082P04U q11EdgeS005G009082Y = q11EdgeS005G009082P04 := by
  refine q11Edge082_exact q11EdgeS005G009082P04U q11EdgeS005G009082Y q11EdgeS005G009082P04LogArgument q11EdgeS005G009082P04AtanArgument q11EdgeS005G009082P04LogValue q11EdgeS005G009082P04AtanValue q11EdgeS005G009082P04
    q11EdgeS005G009082P04LogArgument_exact q11EdgeS005G009082P04AtanArgument_exact q11EdgeS005G009082P04LogValue_exact q11EdgeS005G009082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G009082P04U = N3.frac (47909170117651431611) (168657192715339445000) := by simp only [q11EdgeS005G009082P04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 168657192715339445000 ≤ (47909170117651431611 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G009082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (33731438543067889 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 33731438543067889 ≤ (38517847803750000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G009082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G009082P04LogValue.lo = N3.frac (22363161789) (68719476736) := by simp only [q11EdgeS005G009082P04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G009082P04LogValue.hi = N3.frac (178905294853) (549755813888) := by simp only [q11EdgeS005G009082P04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (22363161789 : Int) * (137438953472 : Int) = (22363161789 : Int) * 2 * 68719476736 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082P04LogValue.lo) = N3.frac (22363161789) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (178905294853 : Int) * (1099511627776 : Int) = (178905294853 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082P04LogValue.hi) = N3.frac (178905294853) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G009082P04AtanValue.lo = N3.frac (268076927667) (1099511627776) := by simp only [q11EdgeS005G009082P04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G009082P04AtanValue.hi = N3.frac (268076927669) (1099511627776) := by simp only [q11EdgeS005G009082P04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((22363161789 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-115075791683 : Int) * 137438953472 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082P04LogValue.lo) - (1 : Rat)) = N3.frac (-115075791683) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (168657192715339445000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (23180068062321675322041303040000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (47909170117651431611 : Int) * (-115075791683 : Int) * (23180068062321675322041303040000 : Int) = (-5513185680164264745274157091313 : Int) * 168657192715339445000 * 137438953472 := by decide +kernel
  have hBridge47 : (q11EdgeS005G009082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082P04LogValue.lo) - (1 : Rat))) = N3.frac (-5513185680164264745274157091313) (23180068062321675322041303040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (33731438543067889 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (2318006806232167532204130304 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (38517847803750000 : Int) * (268076927667 : Int) * (2318006806232167532204130304 : Int) = (645359143723400222584453125 : Int) * 33731438543067889 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G009082Y * q11EdgeS005G009082P04AtanValue.lo) = N3.frac (645359143723400222584453125) (2318006806232167532204130304) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (23180068062321675322041303040000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2318006806232167532204130304 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (23180068062321675322041303040000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-5513185680164264745274157091313 : Int) * 2318006806232167532204130304 + (645359143723400222584453125 : Int) * 23180068062321675322041303040000) * (23180068062321675322041303040000 : Int) = (940405757069737480570374158687 : Int) * 23180068062321675322041303040000 * 2318006806232167532204130304 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G009082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G009082Y * q11EdgeS005G009082P04AtanValue.lo)) = N3.frac (940405757069737480570374158687) (23180068062321675322041303040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((178905294853 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-920606332923 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082P04LogValue.hi) - (1 : Rat)) = N3.frac (-920606332923) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (168657192715339445000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (185440544498573402576330424320000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (47909170117651431611 : Int) * (-920606332923 : Int) * (185440544498573402576330424320000 : Int) = (-44105485415395256928543832228953 : Int) * 168657192715339445000 * 1099511627776 := by decide +kernel
  have hBridge67 : (q11EdgeS005G009082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082P04LogValue.hi) - (1 : Rat))) = N3.frac (-44105485415395256928543832228953) (185440544498573402576330424320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (33731438543067889 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (2318006806232167532204130304 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (38517847803750000 : Int) * (268076927669 : Int) * (2318006806232167532204130304 : Int) = (645359143728214953559921875 : Int) * 33731438543067889 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G009082Y * q11EdgeS005G009082P04AtanValue.hi) = N3.frac (645359143728214953559921875) (2318006806232167532204130304) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (185440544498573402576330424320000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (2318006806232167532204130304 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (14264657269121030967410032640000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-44105485415395256928543832228953 : Int) * 2318006806232167532204130304 + (645359143728214953559921875 : Int) * 185440544498573402576330424320000) * (14264657269121030967410032640000 : Int) = (578711237143226104326916751619 : Int) * 185440544498573402576330424320000 * 2318006806232167532204130304 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G009082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G009082Y * q11EdgeS005G009082P04AtanValue.hi)) = N3.frac (578711237143226104326916751619) (14264657269121030967410032640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (23180068062321675322041303040000 : Nat) := by decide +kernel
  have hInt79 : (44606731177 : Int) * 23180068062321675322041303040000 ≤ (940405757069737480570374158687 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (940405757069737480570374158687 : Int) * 1099511627776 < ((44606731177 : Int)+1) * 23180068062321675322041303040000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G009082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G009082Y * q11EdgeS005G009082P04AtanValue.lo))) = N3.frac (44606731177) 1099511627776 := root129_rdn_cert (44606731177 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (14264657269121030967410032640000 : Nat) := by decide +kernel
  have hInt83 : ((44606731334 : Int)-1) * 14264657269121030967410032640000 < (578711237143226104326916751619 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (578711237143226104326916751619 : Int) * 1099511627776 ≤ (44606731334 : Int) * 14264657269121030967410032640000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G009082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G009082Y * q11EdgeS005G009082P04AtanValue.hi))) = N3.frac (44606731334) 1099511627776 := root129_rup_cert (44606731334 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G009082P04.g.lo = N3.frac (44606731177) (1099511627776) := by simp only [q11EdgeS005G009082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (44606731177 : Int) * 1099511627776 = (44606731177 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G009082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G009082Y * q11EdgeS005G009082P04AtanValue.lo))) = q11EdgeS005G009082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G009082P04.g.hi = N3.frac (22303365667) (549755813888) := by simp only [q11EdgeS005G009082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (44606731334 : Int) * 549755813888 = (22303365667 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G009082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G009082Y * q11EdgeS005G009082P04AtanValue.hi))) = q11EdgeS005G009082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G009082P04.l.lo = N3.frac (22363161789) (137438953472) := by simp only [q11EdgeS005G009082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (22363161789 : Int) * 137438953472 = (22363161789 : Int) * 137438953472 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082P04LogValue.lo) = q11EdgeS005G009082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G009082P04.l.hi = N3.frac (178905294853) (1099511627776) := by simp only [q11EdgeS005G009082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (178905294853 : Int) * 1099511627776 = (178905294853 : Int) * 1099511627776 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082P04LogValue.hi) = q11EdgeS005G009082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G009082P04.a.lo = N3.frac (268076927667) (1099511627776) := by simp only [q11EdgeS005G009082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (268076927667 : Int) * 1099511627776 = (268076927667 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G009082P04AtanValue.lo = q11EdgeS005G009082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G009082P04.a.hi = N3.frac (268076927669) (1099511627776) := by simp only [q11EdgeS005G009082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (268076927669 : Int) * 1099511627776 = (268076927669 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G009082P04AtanValue.hi = q11EdgeS005G009082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G009082P04_exact : edge (q11EdgeS005G009082X - pinnedEdge 4) q11EdgeS005G009082Y = q11EdgeS005G009082P04 := by
  rw [q11EdgeS005G009082P04U_exact]
  exact q11EdgeS005G009082P04AtU_exact

end Li2Lean.P0.Q11Data
end
