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

def q11EdgeS005G009082P08U : Rat := ((-36419426240018290889 : Rat) / 168657192715339445000)
def q11EdgeS005G009082P08LogArgument : Rat := ((38416989593473350287817161889276620410321 : Rat) / 28445248654619148752787401572908025000000)
def q11EdgeS005G009082P08AtanArgument : Rat := ((-5202775177145470127 : Rat) / 27512748431250000000)
theorem q11EdgeS005G009082P08U_exact : q11EdgeS005G009082X - pinnedEdge 8 = q11EdgeS005G009082P08U := by
  have hBridge1 : q11EdgeS005G009082X = N3.frac (174402064654156015361) (168657192715339445000) := by simp only [q11EdgeS005G009082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (168657192715339445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (168657192715339445000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((174402064654156015361 : Int) * 32 - (40 : Int) * 168657192715339445000) * (168657192715339445000 : Int) = (-36419426240018290889 : Int) * 168657192715339445000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G009082X - pinnedEdge 8) = N3.frac (-36419426240018290889) (168657192715339445000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G009082P08U = N3.frac (-36419426240018290889) (168657192715339445000) := by simp only [q11EdgeS005G009082P08U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (168657192715339445000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (168657192715339445000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-36419426240018290889 : Int) * 168657192715339445000 = (-36419426240018290889 : Int) * 168657192715339445000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G009082X - pinnedEdge 8) = q11EdgeS005G009082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G009082P08LogArgument_exact : q11EdgeS005G009082P08U ^ 2 + q11EdgeS005G009082Y ^ 2 = q11EdgeS005G009082P08LogArgument := by
  have hBridge1 : q11EdgeS005G009082P08U = N3.frac (-36419426240018290889) (168657192715339445000) := by simp only [q11EdgeS005G009082P08U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (168657192715339445000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (168657192715339445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (28445248654619148752787401572908025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-36419426240018290889 : Int) * (-36419426240018290889 : Int) * (28445248654619148752787401572908025000000 : Int) = (1326374607652132824965599389276620410321 : Int) * 168657192715339445000 * 168657192715339445000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G009082P08U * q11EdgeS005G009082P08U) = N3.frac (1326374607652132824965599389276620410321) (28445248654619148752787401572908025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082P08U ^ 2) = (q11EdgeS005G009082P08U * q11EdgeS005G009082P08U) := pow_two q11EdgeS005G009082P08U
  have hBridge8 : (q11EdgeS005G009082P08U ^ 2) = N3.frac (1326374607652132824965599389276620410321) (28445248654619148752787401572908025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((1326374607652132824965599389276620410321 : Int) * 1137809946184765950111496062916321 + (1483624599432848698514062500000000 : Int) * 28445248654619148752787401572908025000000) * (28445248654619148752787401572908025000000 : Int) = (38416989593473350287817161889276620410321 : Int) * 28445248654619148752787401572908025000000 * 1137809946184765950111496062916321 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G009082P08U ^ 2) + (q11EdgeS005G009082Y ^ 2)) = N3.frac (38416989593473350287817161889276620410321) (28445248654619148752787401572908025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G009082P08LogArgument = N3.frac (38416989593473350287817161889276620410321) (28445248654619148752787401572908025000000) := by simp only [q11EdgeS005G009082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (28445248654619148752787401572908025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (28445248654619148752787401572908025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (38416989593473350287817161889276620410321 : Int) * 28445248654619148752787401572908025000000 = (38416989593473350287817161889276620410321 : Int) * 28445248654619148752787401572908025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G009082P08U ^ 2) + (q11EdgeS005G009082Y ^ 2)) = q11EdgeS005G009082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G009082P08AtanArgument_exact : q11EdgeS005G009082P08U / q11EdgeS005G009082Y = q11EdgeS005G009082P08AtanArgument := by
  have hBridge1 : q11EdgeS005G009082P08U = N3.frac (-36419426240018290889) (168657192715339445000) := by simp only [q11EdgeS005G009082P08U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G009082Y = N3.frac (38517847803750000) (33731438543067889) := by simp only [q11EdgeS005G009082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (168657192715339445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (33731438543067889 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (27512748431250000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (38517847803750000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-36419426240018290889 : Int) * 33731438543067889 * (27512748431250000000 : Int) = (-5202775177145470127 : Int) * 168657192715339445000 * (38517847803750000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G009082P08U / q11EdgeS005G009082Y) = N3.frac (-5202775177145470127) (27512748431250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G009082P08AtanArgument = N3.frac (-5202775177145470127) (27512748431250000000) := by simp only [q11EdgeS005G009082P08AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (27512748431250000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (27512748431250000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-5202775177145470127 : Int) * 27512748431250000000 = (-5202775177145470127 : Int) * 27512748431250000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G009082P08U / q11EdgeS005G009082Y) = q11EdgeS005G009082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G009082P08LogK : Int := 1
def q11EdgeS005G009082P08LogDown : Rat := ((742477720533 : Rat) / 1099511627776)
def q11EdgeS005G009082P08LogUp : Rat := ((371238860267 : Rat) / 549755813888)
def q11EdgeS005G009082P08LogY : Rat := ((-357033907243 : Rat) / 1841989348309)
theorem q11EdgeS005G009082P08LogK_exact : logRed q11EdgeS005G009082P08LogArgument = q11EdgeS005G009082P08LogK := by
  have hBridge1 : q11EdgeS005G009082P08LogArgument = N3.frac (38416989593473350287817161889276620410321) (28445248654619148752787401572908025000000) := by simp only [q11EdgeS005G009082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (28445248654619148752787401572908025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (7418883131503422797135456613146838884081 : Int) * 38416989593473350287817161889276620410321 + (-10019640169743419209434892950602874169279 : Int) * 28445248654619148752787401572908025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G009082P08LogArgument.num = (38416989593473350287817161889276620410321 : Int) ∧ q11EdgeS005G009082P08LogArgument.den = (28445248654619148752787401572908025000000 : Nat) := N3.canonical hInt2 (7418883131503422797135456613146838884081) (-10019640169743419209434892950602874169279) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 134 ≤ 38416989593473350287817161889276620410321 := by decide +kernel
  have hInt6 : (38416989593473350287817161889276620410321 : Nat) < 2 ^ (134 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 38416989593473350287817161889276620410321 = 134 := N3.log2 hInt5 hInt6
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
  have hInt21 : (38416989593473350287817161889276620410321 : Int) * 1 * (28445248654619148752787401572908025000000 : Int) = (38416989593473350287817161889276620410321 : Int) * 28445248654619148752787401572908025000000 * (1 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G009082P08LogArgument / pow2z (0 : Int)) = N3.frac (38416989593473350287817161889276620410321) (28445248654619148752787401572908025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (4 : Int) * 28445248654619148752787401572908025000000 < (38416989593473350287817161889276620410321 : Int) * 3 := by decide +kernel
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS005G009082P08LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (134 : Int) - 134 = 0 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G009082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G009082P08LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 38416989593473350287817161889276620410321 : Int) - (Nat.log2 28445248654619148752787401572908025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS005G009082P08LogArgument (0) he hBridge42
theorem q11EdgeS005G009082P08LogDown_exact : rdn (q11EdgeS005G009082P08LogArgument / pow2z q11EdgeS005G009082P08LogK) = q11EdgeS005G009082P08LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G009082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G009082P08LogK]
  have hBridge8 : pow2z q11EdgeS005G009082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G009082P08LogArgument = N3.frac (38416989593473350287817161889276620410321) (28445248654619148752787401572908025000000) := by simp only [q11EdgeS005G009082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (28445248654619148752787401572908025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (56890497309238297505574803145816050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (38416989593473350287817161889276620410321 : Int) * 1 * (56890497309238297505574803145816050000000 : Int) = (38416989593473350287817161889276620410321 : Int) * 28445248654619148752787401572908025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G009082P08LogArgument / pow2z q11EdgeS005G009082P08LogK) = N3.frac (38416989593473350287817161889276620410321) (56890497309238297505574803145816050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (56890497309238297505574803145816050000000 : Nat) := by decide +kernel
  have hInt17 : (742477720533 : Int) * 56890497309238297505574803145816050000000 ≤ (38416989593473350287817161889276620410321 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (38416989593473350287817161889276620410321 : Int) * 1099511627776 < ((742477720533 : Int)+1) * 56890497309238297505574803145816050000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G009082P08LogArgument / pow2z q11EdgeS005G009082P08LogK)) = N3.frac (742477720533) 1099511627776 := root129_rdn_cert (742477720533 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G009082P08LogDown = N3.frac (742477720533) (1099511627776) := by simp only [q11EdgeS005G009082P08LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (742477720533 : Int) * 1099511627776 = (742477720533 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G009082P08LogArgument / pow2z q11EdgeS005G009082P08LogK)) = q11EdgeS005G009082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G009082P08LogUp_exact : rup (q11EdgeS005G009082P08LogArgument / pow2z q11EdgeS005G009082P08LogK) = q11EdgeS005G009082P08LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G009082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G009082P08LogK]
  have hBridge8 : pow2z q11EdgeS005G009082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G009082P08LogArgument = N3.frac (38416989593473350287817161889276620410321) (28445248654619148752787401572908025000000) := by simp only [q11EdgeS005G009082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (28445248654619148752787401572908025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (56890497309238297505574803145816050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (38416989593473350287817161889276620410321 : Int) * 1 * (56890497309238297505574803145816050000000 : Int) = (38416989593473350287817161889276620410321 : Int) * 28445248654619148752787401572908025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G009082P08LogArgument / pow2z q11EdgeS005G009082P08LogK) = N3.frac (38416989593473350287817161889276620410321) (56890497309238297505574803145816050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (56890497309238297505574803145816050000000 : Nat) := by decide +kernel
  have hInt17 : ((742477720534 : Int)-1) * 56890497309238297505574803145816050000000 < (38416989593473350287817161889276620410321 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (38416989593473350287817161889276620410321 : Int) * 1099511627776 ≤ (742477720534 : Int) * 56890497309238297505574803145816050000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G009082P08LogArgument / pow2z q11EdgeS005G009082P08LogK)) = N3.frac (742477720534) 1099511627776 := root129_rup_cert (742477720534 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G009082P08LogUp = N3.frac (371238860267) (549755813888) := by simp only [q11EdgeS005G009082P08LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (742477720534 : Int) * 549755813888 = (371238860267 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G009082P08LogArgument / pow2z q11EdgeS005G009082P08LogK)) = q11EdgeS005G009082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G009082P08LogY_exact : logCoordinate q11EdgeS005G009082P08LogDown = q11EdgeS005G009082P08LogY := by
  have hBridge1 : q11EdgeS005G009082P08LogDown = N3.frac (742477720533) (1099511627776) := by simp only [q11EdgeS005G009082P08LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((742477720533 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-357033907243 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G009082P08LogDown - (1 : Rat)) = N3.frac (-357033907243) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((742477720533 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1841989348309 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G009082P08LogDown + (1 : Rat)) = N3.frac (1841989348309) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1841989348309 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1841989348309 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-357033907243 : Int) * 1099511627776 * (1841989348309 : Int) = (-357033907243 : Int) * 1099511627776 * (1841989348309 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G009082P08LogDown - (1 : Rat)) / (q11EdgeS005G009082P08LogDown + (1 : Rat))) = N3.frac (-357033907243) (1841989348309) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G009082P08LogDown = ((q11EdgeS005G009082P08LogDown - (1 : Rat)) / (q11EdgeS005G009082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G009082P08LogDown = N3.frac (-357033907243) (1841989348309) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G009082P08LogY = N3.frac (-357033907243) (1841989348309) := by simp only [q11EdgeS005G009082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1841989348309 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1841989348309 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-357033907243 : Int) * 1841989348309 = (-357033907243 : Int) * 1841989348309 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G009082P08LogDown = q11EdgeS005G009082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G009082P08LogH0 : Rat := ((1577988682189772754952317869485027309741629670401007053586774155022965913977083831763591570938978839535793013360691217098033548 : Rat) / 1558024862147444453964427055754269232327250369313821757555479953261069492583308153896508658196255165008503770871924463814154465)
def q11EdgeS005G009082P08LogH1 : Rat := ((156611886513699162916282631027036409976526797362019360210888183951101873095094705573133248005214571267 : Rat) / 459198176406456923559005924397440548734583578344511867491260869705675875266992494369905519626823532265)
def q11EdgeS005G009082P08LogH2 : Rat := ((27816257909582972544452105640052723662904736256234360518266813183017141601888 : Rat) / 135339923218157484657938927519827087731348473836706344694610376508075808886065)
def q11EdgeS005G009082P08LogH3 : Rat := ((1174008657260570086596835753302507456941101765290815 : Rat) / 7977773326557663583895566829788992437372936879227173)
def q11EdgeS005G009082P08LogH4 : Rat := ((38469431250412787883503732 : Rat) / 335899551169097637594788619)
def q11EdgeS005G009082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G009082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G009082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G009082P08LogP1 : Rat := ((127473210921203127861049 : Rat) / 3392924759283814521159481)
def q11EdgeS005G009082P08LogP2 : Rat := ((16249419502561540389591902775560192341851380401 : Rat) / 11511938422161130712692015627401143488272636189361)
def q11EdgeS005G009082P08LogP3 : Rat := ((2071365679597138847691952366898538147676959457674829860426503169900649 : Rat) / 39059140899901149973431147913370010889278058827332278411142965803196481641)
def q11EdgeS005G009082P08LogP4 : Rat := ((264043634170227338719906013174094462780128592044091910293794008831733959391560266069206920801 : Rat) / 132524726235629703768832878613979956344757165467391592349570236567294624896678930554085287049588321)
def q11EdgeS005G009082P08LogP5 : Rat := ((33658489870982386985795692285909786273323883084621292875673699073569302565871811758447916860768230600547094675780249 : Rat) / 449646424862177331591465239755921856371500828084797044027555542066686722246264979479511878267317507938962127235764636021401)
def q11EdgeS005G009082P08LogP6 : Rat := ((4290555778612916870770011798015767875316800948439351179407054147465418583067923781853111458134196742247503931024313311093581867124530621201 : Rat) / 1525616487838330815768566696921873161081122648078932921321079620922415513357019171686383789348384671436904724590094360715807920022199250481250052881)
theorem q11EdgeS005G009082P08LogH6_exact : hsum (q11EdgeS005G009082P08LogY ^ 2) 6 0 = q11EdgeS005G009082P08LogH6 := by
  have hBridge1 : q11EdgeS005G009082P08LogY = N3.frac (-357033907243) (1841989348309) := by simp only [q11EdgeS005G009082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1841989348309 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1841989348309 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3392924759283814521159481 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-357033907243 : Int) * (-357033907243 : Int) * (3392924759283814521159481 : Int) = (127473210921203127861049 : Int) * 1841989348309 * 1841989348309 := by decide +kernel
  have hBridge6 : (q11EdgeS005G009082P08LogY * q11EdgeS005G009082P08LogY) = N3.frac (127473210921203127861049) (3392924759283814521159481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082P08LogY ^ 2) = (q11EdgeS005G009082P08LogY * q11EdgeS005G009082P08LogY) := pow_two q11EdgeS005G009082P08LogY
  have hBridge8 : (q11EdgeS005G009082P08LogY ^ 2) = N3.frac (127473210921203127861049) (3392924759283814521159481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G009082P08LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G009082P08LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G009082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G009082P08LogH5_exact : hsum (q11EdgeS005G009082P08LogY ^ 2) 5 1 = q11EdgeS005G009082P08LogH5 := by
  have hBridge1 : q11EdgeS005G009082P08LogY = N3.frac (-357033907243) (1841989348309) := by simp only [q11EdgeS005G009082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1841989348309 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1841989348309 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3392924759283814521159481 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-357033907243 : Int) * (-357033907243 : Int) * (3392924759283814521159481 : Int) = (127473210921203127861049 : Int) * 1841989348309 * 1841989348309 := by decide +kernel
  have hBridge6 : (q11EdgeS005G009082P08LogY * q11EdgeS005G009082P08LogY) = N3.frac (127473210921203127861049) (3392924759283814521159481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082P08LogY ^ 2) = (q11EdgeS005G009082P08LogY * q11EdgeS005G009082P08LogY) := pow_two q11EdgeS005G009082P08LogY
  have hBridge8 : (q11EdgeS005G009082P08LogY ^ 2) = N3.frac (127473210921203127861049) (3392924759283814521159481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G009082P08LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G009082P08LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G009082P08LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G009082P08LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3392924759283814521159481 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (127473210921203127861049 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3392924759283814521159481 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G009082P08LogY ^ 2) * q11EdgeS005G009082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G009082P08LogY ^ 2) * q11EdgeS005G009082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G009082P08LogY ^ 2) * q11EdgeS005G009082P08LogH6)) = q11EdgeS005G009082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G009082P08LogY ^ 2) 5 0 q11EdgeS005G009082P08LogH6 q11EdgeS005G009082P08LogH5 q11EdgeS005G009082P08LogH6_exact hBridge32
theorem q11EdgeS005G009082P08LogH4_exact : hsum (q11EdgeS005G009082P08LogY ^ 2) 4 2 = q11EdgeS005G009082P08LogH4 := by
  have hBridge1 : q11EdgeS005G009082P08LogY = N3.frac (-357033907243) (1841989348309) := by simp only [q11EdgeS005G009082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1841989348309 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1841989348309 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3392924759283814521159481 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-357033907243 : Int) * (-357033907243 : Int) * (3392924759283814521159481 : Int) = (127473210921203127861049 : Int) * 1841989348309 * 1841989348309 := by decide +kernel
  have hBridge6 : (q11EdgeS005G009082P08LogY * q11EdgeS005G009082P08LogY) = N3.frac (127473210921203127861049) (3392924759283814521159481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082P08LogY ^ 2) = (q11EdgeS005G009082P08LogY * q11EdgeS005G009082P08LogY) := pow_two q11EdgeS005G009082P08LogY
  have hBridge8 : (q11EdgeS005G009082P08LogY ^ 2) = N3.frac (127473210921203127861049) (3392924759283814521159481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G009082P08LogH4 = N3.frac (38469431250412787883503732) (335899551169097637594788619) := by simp only [q11EdgeS005G009082P08LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G009082P08LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G009082P08LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3392924759283814521159481 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (37322172352121959732754291 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (127473210921203127861049 : Int) * (1 : Int) * (37322172352121959732754291 : Int) = (127473210921203127861049 : Int) * 3392924759283814521159481 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G009082P08LogY ^ 2) * q11EdgeS005G009082P08LogH5) = N3.frac (127473210921203127861049) (37322172352121959732754291) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (37322172352121959732754291 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (335899551169097637594788619 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 37322172352121959732754291 + (127473210921203127861049 : Int) * 9) * (335899551169097637594788619 : Int) = (38469431250412787883503732 : Int) * 9 * 37322172352121959732754291 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G009082P08LogY ^ 2) * q11EdgeS005G009082P08LogH5)) = N3.frac (38469431250412787883503732) (335899551169097637594788619) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (335899551169097637594788619 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (335899551169097637594788619 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (38469431250412787883503732 : Int) * 335899551169097637594788619 = (38469431250412787883503732 : Int) * 335899551169097637594788619 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G009082P08LogY ^ 2) * q11EdgeS005G009082P08LogH5)) = q11EdgeS005G009082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G009082P08LogY ^ 2) 4 1 q11EdgeS005G009082P08LogH5 q11EdgeS005G009082P08LogH4 q11EdgeS005G009082P08LogH5_exact hBridge32
theorem q11EdgeS005G009082P08LogH3_exact : hsum (q11EdgeS005G009082P08LogY ^ 2) 3 3 = q11EdgeS005G009082P08LogH3 := by
  have hBridge1 : q11EdgeS005G009082P08LogY = N3.frac (-357033907243) (1841989348309) := by simp only [q11EdgeS005G009082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1841989348309 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1841989348309 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3392924759283814521159481 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-357033907243 : Int) * (-357033907243 : Int) * (3392924759283814521159481 : Int) = (127473210921203127861049 : Int) * 1841989348309 * 1841989348309 := by decide +kernel
  have hBridge6 : (q11EdgeS005G009082P08LogY * q11EdgeS005G009082P08LogY) = N3.frac (127473210921203127861049) (3392924759283814521159481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082P08LogY ^ 2) = (q11EdgeS005G009082P08LogY * q11EdgeS005G009082P08LogY) := pow_two q11EdgeS005G009082P08LogY
  have hBridge8 : (q11EdgeS005G009082P08LogY ^ 2) = N3.frac (127473210921203127861049) (3392924759283814521159481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G009082P08LogH3 = N3.frac (1174008657260570086596835753302507456941101765290815) (7977773326557663583895566829788992437372936879227173) := by simp only [q11EdgeS005G009082P08LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G009082P08LogH4 = N3.frac (38469431250412787883503732) (335899551169097637594788619) := by simp only [q11EdgeS005G009082P08LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3392924759283814521159481 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (335899551169097637594788619 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1139681903793951940556509547112713205338990982746739 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (127473210921203127861049 : Int) * (38469431250412787883503732 : Int) * (1139681903793951940556509547112713205338990982746739 : Int) = (4903821923802592291475172312827750228872968934868 : Int) * 3392924759283814521159481 * 335899551169097637594788619 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G009082P08LogY ^ 2) * q11EdgeS005G009082P08LogH4) = N3.frac (4903821923802592291475172312827750228872968934868) (1139681903793951940556509547112713205338990982746739) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1139681903793951940556509547112713205338990982746739 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (7977773326557663583895566829788992437372936879227173 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1139681903793951940556509547112713205338990982746739 + (4903821923802592291475172312827750228872968934868 : Int) * 7) * (7977773326557663583895566829788992437372936879227173 : Int) = (1174008657260570086596835753302507456941101765290815 : Int) * 7 * 1139681903793951940556509547112713205338990982746739 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G009082P08LogY ^ 2) * q11EdgeS005G009082P08LogH4)) = N3.frac (1174008657260570086596835753302507456941101765290815) (7977773326557663583895566829788992437372936879227173) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7977773326557663583895566829788992437372936879227173 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (7977773326557663583895566829788992437372936879227173 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1174008657260570086596835753302507456941101765290815 : Int) * 7977773326557663583895566829788992437372936879227173 = (1174008657260570086596835753302507456941101765290815 : Int) * 7977773326557663583895566829788992437372936879227173 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G009082P08LogY ^ 2) * q11EdgeS005G009082P08LogH4)) = q11EdgeS005G009082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G009082P08LogY ^ 2) 3 2 q11EdgeS005G009082P08LogH4 q11EdgeS005G009082P08LogH3 q11EdgeS005G009082P08LogH4_exact hBridge32
theorem q11EdgeS005G009082P08LogH2_exact : hsum (q11EdgeS005G009082P08LogY ^ 2) 2 4 = q11EdgeS005G009082P08LogH2 := by
  have hBridge1 : q11EdgeS005G009082P08LogY = N3.frac (-357033907243) (1841989348309) := by simp only [q11EdgeS005G009082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1841989348309 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1841989348309 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3392924759283814521159481 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-357033907243 : Int) * (-357033907243 : Int) * (3392924759283814521159481 : Int) = (127473210921203127861049 : Int) * 1841989348309 * 1841989348309 := by decide +kernel
  have hBridge6 : (q11EdgeS005G009082P08LogY * q11EdgeS005G009082P08LogY) = N3.frac (127473210921203127861049) (3392924759283814521159481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082P08LogY ^ 2) = (q11EdgeS005G009082P08LogY * q11EdgeS005G009082P08LogY) := pow_two q11EdgeS005G009082P08LogY
  have hBridge8 : (q11EdgeS005G009082P08LogY ^ 2) = N3.frac (127473210921203127861049) (3392924759283814521159481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G009082P08LogH2 = N3.frac (27816257909582972544452105640052723662904736256234360518266813183017141601888) (135339923218157484657938927519827087731348473836706344694610376508075808886065) := by simp only [q11EdgeS005G009082P08LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G009082P08LogH3 = N3.frac (1174008657260570086596835753302507456941101765290815) (7977773326557663583895566829788992437372936879227173) := by simp only [q11EdgeS005G009082P08LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3392924759283814521159481 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (7977773326557663583895566829788992437372936879227173 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (27067984643631496931587785503965417546269694767341268938922075301615161777213 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (127473210921203127861049 : Int) * (1174008657260570086596835753302507456941101765290815 : Int) * (27067984643631496931587785503965417546269694767341268938922075301615161777213 : Int) = (149654653190295122572864027217461223327008297778618315868947576280395964935 : Int) * 3392924759283814521159481 * 7977773326557663583895566829788992437372936879227173 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G009082P08LogY ^ 2) * q11EdgeS005G009082P08LogH3) = N3.frac (149654653190295122572864027217461223327008297778618315868947576280395964935) (27067984643631496931587785503965417546269694767341268938922075301615161777213) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (27067984643631496931587785503965417546269694767341268938922075301615161777213 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (135339923218157484657938927519827087731348473836706344694610376508075808886065 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 27067984643631496931587785503965417546269694767341268938922075301615161777213 + (149654653190295122572864027217461223327008297778618315868947576280395964935 : Int) * 5) * (135339923218157484657938927519827087731348473836706344694610376508075808886065 : Int) = (27816257909582972544452105640052723662904736256234360518266813183017141601888 : Int) * 5 * 27067984643631496931587785503965417546269694767341268938922075301615161777213 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G009082P08LogY ^ 2) * q11EdgeS005G009082P08LogH3)) = N3.frac (27816257909582972544452105640052723662904736256234360518266813183017141601888) (135339923218157484657938927519827087731348473836706344694610376508075808886065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (135339923218157484657938927519827087731348473836706344694610376508075808886065 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (135339923218157484657938927519827087731348473836706344694610376508075808886065 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (27816257909582972544452105640052723662904736256234360518266813183017141601888 : Int) * 135339923218157484657938927519827087731348473836706344694610376508075808886065 = (27816257909582972544452105640052723662904736256234360518266813183017141601888 : Int) * 135339923218157484657938927519827087731348473836706344694610376508075808886065 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G009082P08LogY ^ 2) * q11EdgeS005G009082P08LogH3)) = q11EdgeS005G009082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G009082P08LogY ^ 2) 2 3 q11EdgeS005G009082P08LogH3 q11EdgeS005G009082P08LogH2 q11EdgeS005G009082P08LogH3_exact hBridge32
theorem q11EdgeS005G009082P08LogH1_exact : hsum (q11EdgeS005G009082P08LogY ^ 2) 1 5 = q11EdgeS005G009082P08LogH1 := by
  have hBridge1 : q11EdgeS005G009082P08LogY = N3.frac (-357033907243) (1841989348309) := by simp only [q11EdgeS005G009082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1841989348309 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1841989348309 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3392924759283814521159481 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-357033907243 : Int) * (-357033907243 : Int) * (3392924759283814521159481 : Int) = (127473210921203127861049 : Int) * 1841989348309 * 1841989348309 := by decide +kernel
  have hBridge6 : (q11EdgeS005G009082P08LogY * q11EdgeS005G009082P08LogY) = N3.frac (127473210921203127861049) (3392924759283814521159481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082P08LogY ^ 2) = (q11EdgeS005G009082P08LogY * q11EdgeS005G009082P08LogY) := pow_two q11EdgeS005G009082P08LogY
  have hBridge8 : (q11EdgeS005G009082P08LogY ^ 2) = N3.frac (127473210921203127861049) (3392924759283814521159481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G009082P08LogH1 = N3.frac (156611886513699162916282631027036409976526797362019360210888183951101873095094705573133248005214571267) (459198176406456923559005924397440548734583578344511867491260869705675875266992494369905519626823532265) := by simp only [q11EdgeS005G009082P08LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G009082P08LogH2 = N3.frac (27816257909582972544452105640052723662904736256234360518266813183017141601888) (135339923218157484657938927519827087731348473836706344694610376508075808886065) := by simp only [q11EdgeS005G009082P08LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3392924759283814521159481 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (135339923218157484657938927519827087731348473836706344694610376508075808886065 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (459198176406456923559005924397440548734583578344511867491260869705675875266992494369905519626823532265 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (127473210921203127861049 : Int) * (27816257909582972544452105640052723662904736256234360518266813183017141601888 : Int) * (459198176406456923559005924397440548734583578344511867491260869705675875266992494369905519626823532265 : Int) = (3545827711546855063280656227889560398332271247182071047134560715876581339430540783164741462940060512 : Int) * 3392924759283814521159481 * 135339923218157484657938927519827087731348473836706344694610376508075808886065 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G009082P08LogY ^ 2) * q11EdgeS005G009082P08LogH2) = N3.frac (3545827711546855063280656227889560398332271247182071047134560715876581339430540783164741462940060512) (459198176406456923559005924397440548734583578344511867491260869705675875266992494369905519626823532265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (459198176406456923559005924397440548734583578344511867491260869705675875266992494369905519626823532265 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (459198176406456923559005924397440548734583578344511867491260869705675875266992494369905519626823532265 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 459198176406456923559005924397440548734583578344511867491260869705675875266992494369905519626823532265 + (3545827711546855063280656227889560398332271247182071047134560715876581339430540783164741462940060512 : Int) * 3) * (459198176406456923559005924397440548734583578344511867491260869705675875266992494369905519626823532265 : Int) = (156611886513699162916282631027036409976526797362019360210888183951101873095094705573133248005214571267 : Int) * 3 * 459198176406456923559005924397440548734583578344511867491260869705675875266992494369905519626823532265 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G009082P08LogY ^ 2) * q11EdgeS005G009082P08LogH2)) = N3.frac (156611886513699162916282631027036409976526797362019360210888183951101873095094705573133248005214571267) (459198176406456923559005924397440548734583578344511867491260869705675875266992494369905519626823532265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (459198176406456923559005924397440548734583578344511867491260869705675875266992494369905519626823532265 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (459198176406456923559005924397440548734583578344511867491260869705675875266992494369905519626823532265 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (156611886513699162916282631027036409976526797362019360210888183951101873095094705573133248005214571267 : Int) * 459198176406456923559005924397440548734583578344511867491260869705675875266992494369905519626823532265 = (156611886513699162916282631027036409976526797362019360210888183951101873095094705573133248005214571267 : Int) * 459198176406456923559005924397440548734583578344511867491260869705675875266992494369905519626823532265 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G009082P08LogY ^ 2) * q11EdgeS005G009082P08LogH2)) = q11EdgeS005G009082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G009082P08LogY ^ 2) 1 4 q11EdgeS005G009082P08LogH2 q11EdgeS005G009082P08LogH1 q11EdgeS005G009082P08LogH2_exact hBridge32
theorem q11EdgeS005G009082P08LogH0_exact : hsum (q11EdgeS005G009082P08LogY ^ 2) 0 6 = q11EdgeS005G009082P08LogH0 := by
  have hBridge1 : q11EdgeS005G009082P08LogY = N3.frac (-357033907243) (1841989348309) := by simp only [q11EdgeS005G009082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1841989348309 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1841989348309 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3392924759283814521159481 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-357033907243 : Int) * (-357033907243 : Int) * (3392924759283814521159481 : Int) = (127473210921203127861049 : Int) * 1841989348309 * 1841989348309 := by decide +kernel
  have hBridge6 : (q11EdgeS005G009082P08LogY * q11EdgeS005G009082P08LogY) = N3.frac (127473210921203127861049) (3392924759283814521159481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082P08LogY ^ 2) = (q11EdgeS005G009082P08LogY * q11EdgeS005G009082P08LogY) := pow_two q11EdgeS005G009082P08LogY
  have hBridge8 : (q11EdgeS005G009082P08LogY ^ 2) = N3.frac (127473210921203127861049) (3392924759283814521159481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G009082P08LogH0 = N3.frac (1577988682189772754952317869485027309741629670401007053586774155022965913977083831763591570938978839535793013360691217098033548) (1558024862147444453964427055754269232327250369313821757555479953261069492583308153896508658196255165008503770871924463814154465) := by simp only [q11EdgeS005G009082P08LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G009082P08LogH1 = N3.frac (156611886513699162916282631027036409976526797362019360210888183951101873095094705573133248005214571267) (459198176406456923559005924397440548734583578344511867491260869705675875266992494369905519626823532265) := by simp only [q11EdgeS005G009082P08LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3392924759283814521159481 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (459198176406456923559005924397440548734583578344511867491260869705675875266992494369905519626823532265 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1558024862147444453964427055754269232327250369313821757555479953261069492583308153896508658196255165008503770871924463814154465 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (127473210921203127861049 : Int) * (156611886513699162916282631027036409976526797362019360210888183951101873095094705573133248005214571267 : Int) * (1558024862147444453964427055754269232327250369313821757555479953261069492583308153896508658196255165008503770871924463814154465 : Int) = (19963820042328300987890813730758077414379301087185296031294201761896421393775677867082912742723674527289242488766753283879083 : Int) * 3392924759283814521159481 * 459198176406456923559005924397440548734583578344511867491260869705675875266992494369905519626823532265 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G009082P08LogY ^ 2) * q11EdgeS005G009082P08LogH1) = N3.frac (19963820042328300987890813730758077414379301087185296031294201761896421393775677867082912742723674527289242488766753283879083) (1558024862147444453964427055754269232327250369313821757555479953261069492583308153896508658196255165008503770871924463814154465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1558024862147444453964427055754269232327250369313821757555479953261069492583308153896508658196255165008503770871924463814154465 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1558024862147444453964427055754269232327250369313821757555479953261069492583308153896508658196255165008503770871924463814154465 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1558024862147444453964427055754269232327250369313821757555479953261069492583308153896508658196255165008503770871924463814154465 + (19963820042328300987890813730758077414379301087185296031294201761896421393775677867082912742723674527289242488766753283879083 : Int) * 1) * (1558024862147444453964427055754269232327250369313821757555479953261069492583308153896508658196255165008503770871924463814154465 : Int) = (1577988682189772754952317869485027309741629670401007053586774155022965913977083831763591570938978839535793013360691217098033548 : Int) * 1 * 1558024862147444453964427055754269232327250369313821757555479953261069492583308153896508658196255165008503770871924463814154465 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G009082P08LogY ^ 2) * q11EdgeS005G009082P08LogH1)) = N3.frac (1577988682189772754952317869485027309741629670401007053586774155022965913977083831763591570938978839535793013360691217098033548) (1558024862147444453964427055754269232327250369313821757555479953261069492583308153896508658196255165008503770871924463814154465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1558024862147444453964427055754269232327250369313821757555479953261069492583308153896508658196255165008503770871924463814154465 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1558024862147444453964427055754269232327250369313821757555479953261069492583308153896508658196255165008503770871924463814154465 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1577988682189772754952317869485027309741629670401007053586774155022965913977083831763591570938978839535793013360691217098033548 : Int) * 1558024862147444453964427055754269232327250369313821757555479953261069492583308153896508658196255165008503770871924463814154465 = (1577988682189772754952317869485027309741629670401007053586774155022965913977083831763591570938978839535793013360691217098033548 : Int) * 1558024862147444453964427055754269232327250369313821757555479953261069492583308153896508658196255165008503770871924463814154465 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G009082P08LogY ^ 2) * q11EdgeS005G009082P08LogH1)) = q11EdgeS005G009082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G009082P08LogY ^ 2) 0 5 q11EdgeS005G009082P08LogH1 q11EdgeS005G009082P08LogH0 q11EdgeS005G009082P08LogH1_exact hBridge32
theorem q11EdgeS005G009082P08LogP0_exact : (q11EdgeS005G009082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G009082P08LogP0 := by
  have hBridge1 : q11EdgeS005G009082P08LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G009082P08LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G009082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G009082P08LogP1_exact : (q11EdgeS005G009082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G009082P08LogP1 := by
  have hBridge1 : q11EdgeS005G009082P08LogP1 = N3.frac (127473210921203127861049) (3392924759283814521159481) := by simp only [q11EdgeS005G009082P08LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G009082P08LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G009082P08LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G009082P08LogY = N3.frac (-357033907243) (1841989348309) := by simp only [q11EdgeS005G009082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1841989348309 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1841989348309 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3392924759283814521159481 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-357033907243 : Int) * (-357033907243 : Int) * (3392924759283814521159481 : Int) = (127473210921203127861049 : Int) * 1841989348309 * 1841989348309 := by decide +kernel
  have hBridge8 : (q11EdgeS005G009082P08LogY * q11EdgeS005G009082P08LogY) = N3.frac (127473210921203127861049) (3392924759283814521159481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G009082P08LogY ^ 2) = (q11EdgeS005G009082P08LogY * q11EdgeS005G009082P08LogY) := pow_two q11EdgeS005G009082P08LogY
  have hBridge10 : (q11EdgeS005G009082P08LogY ^ 2) = N3.frac (127473210921203127861049) (3392924759283814521159481) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3392924759283814521159481 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3392924759283814521159481 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (127473210921203127861049 : Int) * (3392924759283814521159481 : Int) = (127473210921203127861049 : Int) * 1 * 3392924759283814521159481 := by decide +kernel
  have hBridge15 : (q11EdgeS005G009082P08LogP0 * (q11EdgeS005G009082P08LogY ^ 2)) = N3.frac (127473210921203127861049) (3392924759283814521159481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3392924759283814521159481 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3392924759283814521159481 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (127473210921203127861049 : Int) * 3392924759283814521159481 = (127473210921203127861049 : Int) * 3392924759283814521159481 := by decide +kernel
  have hBridge19 : (q11EdgeS005G009082P08LogP0 * (q11EdgeS005G009082P08LogY ^ 2)) = q11EdgeS005G009082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G009082P08LogY ^ 2) 0 q11EdgeS005G009082P08LogP0 q11EdgeS005G009082P08LogP1 q11EdgeS005G009082P08LogP0_exact hBridge19
theorem q11EdgeS005G009082P08LogP2_exact : (q11EdgeS005G009082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G009082P08LogP2 := by
  have hBridge1 : q11EdgeS005G009082P08LogP2 = N3.frac (16249419502561540389591902775560192341851380401) (11511938422161130712692015627401143488272636189361) := by simp only [q11EdgeS005G009082P08LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G009082P08LogP1 = N3.frac (127473210921203127861049) (3392924759283814521159481) := by simp only [q11EdgeS005G009082P08LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G009082P08LogY = N3.frac (-357033907243) (1841989348309) := by simp only [q11EdgeS005G009082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1841989348309 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1841989348309 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3392924759283814521159481 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-357033907243 : Int) * (-357033907243 : Int) * (3392924759283814521159481 : Int) = (127473210921203127861049 : Int) * 1841989348309 * 1841989348309 := by decide +kernel
  have hBridge8 : (q11EdgeS005G009082P08LogY * q11EdgeS005G009082P08LogY) = N3.frac (127473210921203127861049) (3392924759283814521159481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G009082P08LogY ^ 2) = (q11EdgeS005G009082P08LogY * q11EdgeS005G009082P08LogY) := pow_two q11EdgeS005G009082P08LogY
  have hBridge10 : (q11EdgeS005G009082P08LogY ^ 2) = N3.frac (127473210921203127861049) (3392924759283814521159481) := hBridge9.trans hBridge8
  have hInt11 : (3392924759283814521159481 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3392924759283814521159481 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (11511938422161130712692015627401143488272636189361 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (127473210921203127861049 : Int) * (127473210921203127861049 : Int) * (11511938422161130712692015627401143488272636189361 : Int) = (16249419502561540389591902775560192341851380401 : Int) * 3392924759283814521159481 * 3392924759283814521159481 := by decide +kernel
  have hBridge15 : (q11EdgeS005G009082P08LogP1 * (q11EdgeS005G009082P08LogY ^ 2)) = N3.frac (16249419502561540389591902775560192341851380401) (11511938422161130712692015627401143488272636189361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11511938422161130712692015627401143488272636189361 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (11511938422161130712692015627401143488272636189361 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (16249419502561540389591902775560192341851380401 : Int) * 11511938422161130712692015627401143488272636189361 = (16249419502561540389591902775560192341851380401 : Int) * 11511938422161130712692015627401143488272636189361 := by decide +kernel
  have hBridge19 : (q11EdgeS005G009082P08LogP1 * (q11EdgeS005G009082P08LogY ^ 2)) = q11EdgeS005G009082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G009082P08LogY ^ 2) 1 q11EdgeS005G009082P08LogP1 q11EdgeS005G009082P08LogP2 q11EdgeS005G009082P08LogP1_exact hBridge19
theorem q11EdgeS005G009082P08LogP3_exact : (q11EdgeS005G009082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G009082P08LogP3 := by
  have hBridge1 : q11EdgeS005G009082P08LogP3 = N3.frac (2071365679597138847691952366898538147676959457674829860426503169900649) (39059140899901149973431147913370010889278058827332278411142965803196481641) := by simp only [q11EdgeS005G009082P08LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G009082P08LogP2 = N3.frac (16249419502561540389591902775560192341851380401) (11511938422161130712692015627401143488272636189361) := by simp only [q11EdgeS005G009082P08LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G009082P08LogY = N3.frac (-357033907243) (1841989348309) := by simp only [q11EdgeS005G009082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1841989348309 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1841989348309 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3392924759283814521159481 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-357033907243 : Int) * (-357033907243 : Int) * (3392924759283814521159481 : Int) = (127473210921203127861049 : Int) * 1841989348309 * 1841989348309 := by decide +kernel
  have hBridge8 : (q11EdgeS005G009082P08LogY * q11EdgeS005G009082P08LogY) = N3.frac (127473210921203127861049) (3392924759283814521159481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G009082P08LogY ^ 2) = (q11EdgeS005G009082P08LogY * q11EdgeS005G009082P08LogY) := pow_two q11EdgeS005G009082P08LogY
  have hBridge10 : (q11EdgeS005G009082P08LogY ^ 2) = N3.frac (127473210921203127861049) (3392924759283814521159481) := hBridge9.trans hBridge8
  have hInt11 : (11511938422161130712692015627401143488272636189361 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3392924759283814521159481 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (39059140899901149973431147913370010889278058827332278411142965803196481641 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (16249419502561540389591902775560192341851380401 : Int) * (127473210921203127861049 : Int) * (39059140899901149973431147913370010889278058827332278411142965803196481641 : Int) = (2071365679597138847691952366898538147676959457674829860426503169900649 : Int) * 11511938422161130712692015627401143488272636189361 * 3392924759283814521159481 := by decide +kernel
  have hBridge15 : (q11EdgeS005G009082P08LogP2 * (q11EdgeS005G009082P08LogY ^ 2)) = N3.frac (2071365679597138847691952366898538147676959457674829860426503169900649) (39059140899901149973431147913370010889278058827332278411142965803196481641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (39059140899901149973431147913370010889278058827332278411142965803196481641 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (39059140899901149973431147913370010889278058827332278411142965803196481641 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2071365679597138847691952366898538147676959457674829860426503169900649 : Int) * 39059140899901149973431147913370010889278058827332278411142965803196481641 = (2071365679597138847691952366898538147676959457674829860426503169900649 : Int) * 39059140899901149973431147913370010889278058827332278411142965803196481641 := by decide +kernel
  have hBridge19 : (q11EdgeS005G009082P08LogP2 * (q11EdgeS005G009082P08LogY ^ 2)) = q11EdgeS005G009082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G009082P08LogY ^ 2) 2 q11EdgeS005G009082P08LogP2 q11EdgeS005G009082P08LogP3 q11EdgeS005G009082P08LogP2_exact hBridge19
theorem q11EdgeS005G009082P08LogP4_exact : (q11EdgeS005G009082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G009082P08LogP4 := by
  have hBridge1 : q11EdgeS005G009082P08LogP4 = N3.frac (264043634170227338719906013174094462780128592044091910293794008831733959391560266069206920801) (132524726235629703768832878613979956344757165467391592349570236567294624896678930554085287049588321) := by simp only [q11EdgeS005G009082P08LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G009082P08LogP3 = N3.frac (2071365679597138847691952366898538147676959457674829860426503169900649) (39059140899901149973431147913370010889278058827332278411142965803196481641) := by simp only [q11EdgeS005G009082P08LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G009082P08LogY = N3.frac (-357033907243) (1841989348309) := by simp only [q11EdgeS005G009082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1841989348309 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1841989348309 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3392924759283814521159481 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-357033907243 : Int) * (-357033907243 : Int) * (3392924759283814521159481 : Int) = (127473210921203127861049 : Int) * 1841989348309 * 1841989348309 := by decide +kernel
  have hBridge8 : (q11EdgeS005G009082P08LogY * q11EdgeS005G009082P08LogY) = N3.frac (127473210921203127861049) (3392924759283814521159481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G009082P08LogY ^ 2) = (q11EdgeS005G009082P08LogY * q11EdgeS005G009082P08LogY) := pow_two q11EdgeS005G009082P08LogY
  have hBridge10 : (q11EdgeS005G009082P08LogY ^ 2) = N3.frac (127473210921203127861049) (3392924759283814521159481) := hBridge9.trans hBridge8
  have hInt11 : (39059140899901149973431147913370010889278058827332278411142965803196481641 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3392924759283814521159481 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (132524726235629703768832878613979956344757165467391592349570236567294624896678930554085287049588321 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2071365679597138847691952366898538147676959457674829860426503169900649 : Int) * (127473210921203127861049 : Int) * (132524726235629703768832878613979956344757165467391592349570236567294624896678930554085287049588321 : Int) = (264043634170227338719906013174094462780128592044091910293794008831733959391560266069206920801 : Int) * 39059140899901149973431147913370010889278058827332278411142965803196481641 * 3392924759283814521159481 := by decide +kernel
  have hBridge15 : (q11EdgeS005G009082P08LogP3 * (q11EdgeS005G009082P08LogY ^ 2)) = N3.frac (264043634170227338719906013174094462780128592044091910293794008831733959391560266069206920801) (132524726235629703768832878613979956344757165467391592349570236567294624896678930554085287049588321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (132524726235629703768832878613979956344757165467391592349570236567294624896678930554085287049588321 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (132524726235629703768832878613979956344757165467391592349570236567294624896678930554085287049588321 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (264043634170227338719906013174094462780128592044091910293794008831733959391560266069206920801 : Int) * 132524726235629703768832878613979956344757165467391592349570236567294624896678930554085287049588321 = (264043634170227338719906013174094462780128592044091910293794008831733959391560266069206920801 : Int) * 132524726235629703768832878613979956344757165467391592349570236567294624896678930554085287049588321 := by decide +kernel
  have hBridge19 : (q11EdgeS005G009082P08LogP3 * (q11EdgeS005G009082P08LogY ^ 2)) = q11EdgeS005G009082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G009082P08LogY ^ 2) 3 q11EdgeS005G009082P08LogP3 q11EdgeS005G009082P08LogP4 q11EdgeS005G009082P08LogP3_exact hBridge19
theorem q11EdgeS005G009082P08LogP5_exact : (q11EdgeS005G009082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G009082P08LogP5 := by
  have hBridge1 : q11EdgeS005G009082P08LogP5 = N3.frac (33658489870982386985795692285909786273323883084621292875673699073569302565871811758447916860768230600547094675780249) (449646424862177331591465239755921856371500828084797044027555542066686722246264979479511878267317507938962127235764636021401) := by simp only [q11EdgeS005G009082P08LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G009082P08LogP4 = N3.frac (264043634170227338719906013174094462780128592044091910293794008831733959391560266069206920801) (132524726235629703768832878613979956344757165467391592349570236567294624896678930554085287049588321) := by simp only [q11EdgeS005G009082P08LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G009082P08LogY = N3.frac (-357033907243) (1841989348309) := by simp only [q11EdgeS005G009082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1841989348309 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1841989348309 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3392924759283814521159481 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-357033907243 : Int) * (-357033907243 : Int) * (3392924759283814521159481 : Int) = (127473210921203127861049 : Int) * 1841989348309 * 1841989348309 := by decide +kernel
  have hBridge8 : (q11EdgeS005G009082P08LogY * q11EdgeS005G009082P08LogY) = N3.frac (127473210921203127861049) (3392924759283814521159481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G009082P08LogY ^ 2) = (q11EdgeS005G009082P08LogY * q11EdgeS005G009082P08LogY) := pow_two q11EdgeS005G009082P08LogY
  have hBridge10 : (q11EdgeS005G009082P08LogY ^ 2) = N3.frac (127473210921203127861049) (3392924759283814521159481) := hBridge9.trans hBridge8
  have hInt11 : (132524726235629703768832878613979956344757165467391592349570236567294624896678930554085287049588321 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3392924759283814521159481 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (449646424862177331591465239755921856371500828084797044027555542066686722246264979479511878267317507938962127235764636021401 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (264043634170227338719906013174094462780128592044091910293794008831733959391560266069206920801 : Int) * (127473210921203127861049 : Int) * (449646424862177331591465239755921856371500828084797044027555542066686722246264979479511878267317507938962127235764636021401 : Int) = (33658489870982386985795692285909786273323883084621292875673699073569302565871811758447916860768230600547094675780249 : Int) * 132524726235629703768832878613979956344757165467391592349570236567294624896678930554085287049588321 * 3392924759283814521159481 := by decide +kernel
  have hBridge15 : (q11EdgeS005G009082P08LogP4 * (q11EdgeS005G009082P08LogY ^ 2)) = N3.frac (33658489870982386985795692285909786273323883084621292875673699073569302565871811758447916860768230600547094675780249) (449646424862177331591465239755921856371500828084797044027555542066686722246264979479511878267317507938962127235764636021401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (449646424862177331591465239755921856371500828084797044027555542066686722246264979479511878267317507938962127235764636021401 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (449646424862177331591465239755921856371500828084797044027555542066686722246264979479511878267317507938962127235764636021401 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (33658489870982386985795692285909786273323883084621292875673699073569302565871811758447916860768230600547094675780249 : Int) * 449646424862177331591465239755921856371500828084797044027555542066686722246264979479511878267317507938962127235764636021401 = (33658489870982386985795692285909786273323883084621292875673699073569302565871811758447916860768230600547094675780249 : Int) * 449646424862177331591465239755921856371500828084797044027555542066686722246264979479511878267317507938962127235764636021401 := by decide +kernel
  have hBridge19 : (q11EdgeS005G009082P08LogP4 * (q11EdgeS005G009082P08LogY ^ 2)) = q11EdgeS005G009082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G009082P08LogY ^ 2) 4 q11EdgeS005G009082P08LogP4 q11EdgeS005G009082P08LogP5 q11EdgeS005G009082P08LogP4_exact hBridge19
theorem q11EdgeS005G009082P08LogP6_exact : (q11EdgeS005G009082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G009082P08LogP6 := by
  have hBridge1 : q11EdgeS005G009082P08LogP6 = N3.frac (4290555778612916870770011798015767875316800948439351179407054147465418583067923781853111458134196742247503931024313311093581867124530621201) (1525616487838330815768566696921873161081122648078932921321079620922415513357019171686383789348384671436904724590094360715807920022199250481250052881) := by simp only [q11EdgeS005G009082P08LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G009082P08LogP5 = N3.frac (33658489870982386985795692285909786273323883084621292875673699073569302565871811758447916860768230600547094675780249) (449646424862177331591465239755921856371500828084797044027555542066686722246264979479511878267317507938962127235764636021401) := by simp only [q11EdgeS005G009082P08LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G009082P08LogY = N3.frac (-357033907243) (1841989348309) := by simp only [q11EdgeS005G009082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1841989348309 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1841989348309 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3392924759283814521159481 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-357033907243 : Int) * (-357033907243 : Int) * (3392924759283814521159481 : Int) = (127473210921203127861049 : Int) * 1841989348309 * 1841989348309 := by decide +kernel
  have hBridge8 : (q11EdgeS005G009082P08LogY * q11EdgeS005G009082P08LogY) = N3.frac (127473210921203127861049) (3392924759283814521159481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G009082P08LogY ^ 2) = (q11EdgeS005G009082P08LogY * q11EdgeS005G009082P08LogY) := pow_two q11EdgeS005G009082P08LogY
  have hBridge10 : (q11EdgeS005G009082P08LogY ^ 2) = N3.frac (127473210921203127861049) (3392924759283814521159481) := hBridge9.trans hBridge8
  have hInt11 : (449646424862177331591465239755921856371500828084797044027555542066686722246264979479511878267317507938962127235764636021401 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3392924759283814521159481 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1525616487838330815768566696921873161081122648078932921321079620922415513357019171686383789348384671436904724590094360715807920022199250481250052881 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (33658489870982386985795692285909786273323883084621292875673699073569302565871811758447916860768230600547094675780249 : Int) * (127473210921203127861049 : Int) * (1525616487838330815768566696921873161081122648078932921321079620922415513357019171686383789348384671436904724590094360715807920022199250481250052881 : Int) = (4290555778612916870770011798015767875316800948439351179407054147465418583067923781853111458134196742247503931024313311093581867124530621201 : Int) * 449646424862177331591465239755921856371500828084797044027555542066686722246264979479511878267317507938962127235764636021401 * 3392924759283814521159481 := by decide +kernel
  have hBridge15 : (q11EdgeS005G009082P08LogP5 * (q11EdgeS005G009082P08LogY ^ 2)) = N3.frac (4290555778612916870770011798015767875316800948439351179407054147465418583067923781853111458134196742247503931024313311093581867124530621201) (1525616487838330815768566696921873161081122648078932921321079620922415513357019171686383789348384671436904724590094360715807920022199250481250052881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1525616487838330815768566696921873161081122648078932921321079620922415513357019171686383789348384671436904724590094360715807920022199250481250052881 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1525616487838330815768566696921873161081122648078932921321079620922415513357019171686383789348384671436904724590094360715807920022199250481250052881 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (4290555778612916870770011798015767875316800948439351179407054147465418583067923781853111458134196742247503931024313311093581867124530621201 : Int) * 1525616487838330815768566696921873161081122648078932921321079620922415513357019171686383789348384671436904724590094360715807920022199250481250052881 = (4290555778612916870770011798015767875316800948439351179407054147465418583067923781853111458134196742247503931024313311093581867124530621201 : Int) * 1525616487838330815768566696921873161081122648078932921321079620922415513357019171686383789348384671436904724590094360715807920022199250481250052881 := by decide +kernel
  have hBridge19 : (q11EdgeS005G009082P08LogP5 * (q11EdgeS005G009082P08LogY ^ 2)) = q11EdgeS005G009082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G009082P08LogY ^ 2) 5 q11EdgeS005G009082P08LogP5 q11EdgeS005G009082P08LogP6 q11EdgeS005G009082P08LogP5_exact hBridge19
def q11EdgeS005G009082P08LogPositive : QI := ⟨((165211879567 : Rat) / 549755813888), ((82605940407 : Rat) / 274877906944)⟩
theorem q11EdgeS005G009082P08LogPositive_exact : logPos q11EdgeS005G009082P08LogArgument q11EdgeS005G009082P08LogK = q11EdgeS005G009082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G009082P08LogArgument q11EdgeS005G009082P08LogK q11EdgeS005G009082P08LogDown q11EdgeS005G009082P08LogUp q11EdgeS005G009082P08LogY q11EdgeS005G009082P08LogH0 q11EdgeS005G009082P08LogP6 q11EdgeS005G009082P08LogPositive
    q11EdgeS005G009082P08LogDown_exact q11EdgeS005G009082P08LogUp_exact q11EdgeS005G009082P08LogY_exact q11EdgeS005G009082P08LogH0_exact q11EdgeS005G009082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G009082P08LogDown = N3.frac (742477720533) (1099511627776) := by simp only [q11EdgeS005G009082P08LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G009082P08LogUp = N3.frac (371238860267) (549755813888) := by simp only [q11EdgeS005G009082P08LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G009082P08LogY = N3.frac (-357033907243) (1841989348309) := by simp only [q11EdgeS005G009082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G009082P08LogH0 = N3.frac (1577988682189772754952317869485027309741629670401007053586774155022965913977083831763591570938978839535793013360691217098033548) (1558024862147444453964427055754269232327250369313821757555479953261069492583308153896508658196255165008503770871924463814154465) := by simp only [q11EdgeS005G009082P08LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G009082P08LogP6 = N3.frac (4290555778612916870770011798015767875316800948439351179407054147465418583067923781853111458134196742247503931024313311093581867124530621201) (1525616487838330815768566696921873161081122648078932921321079620922415513357019171686383789348384671436904724590094360715807920022199250481250052881) := by simp only [q11EdgeS005G009082P08LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (742477720533 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G009082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1841989348309 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-357033907243 : Int) * 1 < (0 : Int) * 1841989348309 := by decide +kernel
  have hBridge16 : q11EdgeS005G009082P08LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G009082P08LogY) = N3.frac (357033907243) (1841989348309) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-357033907243) (1841989348309))
  have hInt18 : (1841989348309 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1558024862147444453964427055754269232327250369313821757555479953261069492583308153896508658196255165008503770871924463814154465 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2869865200476190772027711343897373991699001623194246110705803516019071173983889095287155862341296082818289121351545199805708635475212549685 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-357033907243 : Int) * (1577988682189772754952317869485027309741629670401007053586774155022965913977083831763591570938978839535793013360691217098033548 : Int) * (2869865200476190772027711343897373991699001623194246110705803516019071173983889095287155862341296082818289121351545199805708635475212549685 : Int) = (-563395464787447131914894427101568620683614838037609814984089054116059314665644866017517170043164025407962103910668487707744085414334188164 : Int) * 1841989348309 * 1558024862147444453964427055754269232327250369313821757555479953261069492583308153896508658196255165008503770871924463814154465 := by decide +kernel
  have hBridge22 : (q11EdgeS005G009082P08LogY * q11EdgeS005G009082P08LogH0) = N3.frac (-563395464787447131914894427101568620683614838037609814984089054116059314665644866017517170043164025407962103910668487707744085414334188164) (2869865200476190772027711343897373991699001623194246110705803516019071173983889095287155862341296082818289121351545199805708635475212549685) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2869865200476190772027711343897373991699001623194246110705803516019071173983889095287155862341296082818289121351545199805708635475212549685 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2869865200476190772027711343897373991699001623194246110705803516019071173983889095287155862341296082818289121351545199805708635475212549685 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-563395464787447131914894427101568620683614838037609814984089054116059314665644866017517170043164025407962103910668487707744085414334188164 : Int) * (2869865200476190772027711343897373991699001623194246110705803516019071173983889095287155862341296082818289121351545199805708635475212549685 : Int) = (-1126790929574894263829788854203137241367229676075219629968178108232118629331289732035034340086328050815924207821336975415488170828668376328 : Int) * 1 * 2869865200476190772027711343897373991699001623194246110705803516019071173983889095287155862341296082818289121351545199805708635475212549685 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G009082P08LogY * q11EdgeS005G009082P08LogH0)) = N3.frac (-1126790929574894263829788854203137241367229676075219629968178108232118629331289732035034340086328050815924207821336975415488170828668376328) (2869865200476190772027711343897373991699001623194246110705803516019071173983889095287155862341296082818289121351545199805708635475212549685) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1841989348309 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1525616487838330815768566696921873161081122648078932921321079620922415513357019171686383789348384671436904724590094360715807920022199250481250052881 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2810169320202792403487894511030121860267374888417014002536341022287180912898607428905421060670693016701909220259831038651727001356111590206906039529944977928229 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (357033907243 : Int) * (4290555778612916870770011798015767875316800948439351179407054147465418583067923781853111458134196742247503931024313311093581867124530621201 : Int) * (2810169320202792403487894511030121860267374888417014002536341022287180912898607428905421060670693016701909220259831038651727001356111590206906039529944977928229 : Int) = (1531873893882201805240170210278777319047277899064589734599520822226046701937241589898737562994425277517908097857612548690756111239566416939791003258843 : Int) * 1841989348309 * 1525616487838330815768566696921873161081122648078932921321079620922415513357019171686383789348384671436904724590094360715807920022199250481250052881 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G009082P08LogY) * q11EdgeS005G009082P08LogP6) = N3.frac (1531873893882201805240170210278777319047277899064589734599520822226046701937241589898737562994425277517908097857612548690756111239566416939791003258843) (2810169320202792403487894511030121860267374888417014002536341022287180912898607428905421060670693016701909220259831038651727001356111590206906039529944977928229) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1841989348309 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1841989348309 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (3392924759283814521159481 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-357033907243 : Int) * (-357033907243 : Int) * (3392924759283814521159481 : Int) = (127473210921203127861049 : Int) * 1841989348309 * 1841989348309 := by decide +kernel
  have hBridge37 : (q11EdgeS005G009082P08LogY * q11EdgeS005G009082P08LogY) = N3.frac (127473210921203127861049) (3392924759283814521159481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G009082P08LogY ^ 2) = (q11EdgeS005G009082P08LogY * q11EdgeS005G009082P08LogY) := pow_two q11EdgeS005G009082P08LogY
  have hBridge39 : (q11EdgeS005G009082P08LogY ^ 2) = N3.frac (127473210921203127861049) (3392924759283814521159481) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (3392924759283814521159481 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (3392924759283814521159481 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 3392924759283814521159481 - (127473210921203127861049 : Int) * 1) * (3392924759283814521159481 : Int) = (3265451548362611393298432 : Int) * 1 * 3392924759283814521159481 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G009082P08LogY ^ 2)) = N3.frac (3265451548362611393298432) (3392924759283814521159481) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2810169320202792403487894511030121860267374888417014002536341022287180912898607428905421060670693016701909220259831038651727001356111590206906039529944977928229 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (3392924759283814521159481 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (2704590407644142370154274319628878690856781178778669609605682137999794413866088179256222062970737521126045750751914569020253411144789671205807631022943201394688 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (3265451548362611393298432 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1531873893882201805240170210278777319047277899064589734599520822226046701937241589898737562994425277517908097857612548690756111239566416939791003258843 : Int) * 3392924759283814521159481 * (2704590407644142370154274319628878690856781178778669609605682137999794413866088179256222062970737521126045750751914569020253411144789671205807631022943201394688 : Int) = (1531873893882201805240170210278777319047277899064589734599520822226046701937241589898737562994425277517908097857612548690756111239566416939791003258843 : Int) * 2810169320202792403487894511030121860267374888417014002536341022287180912898607428905421060670693016701909220259831038651727001356111590206906039529944977928229 * (3265451548362611393298432 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G009082P08LogY) * q11EdgeS005G009082P08LogP6) / ((1 : Rat) - (q11EdgeS005G009082P08LogY ^ 2))) = N3.frac (1531873893882201805240170210278777319047277899064589734599520822226046701937241589898737562994425277517908097857612548690756111239566416939791003258843) (2704590407644142370154274319628878690856781178778669609605682137999794413866088179256222062970737521126045750751914569020253411144789671205807631022943201394688) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (2704590407644142370154274319628878690856781178778669609605682137999794413866088179256222062970737521126045750751914569020253411144789671205807631022943201394688 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (1352295203822071185077137159814439345428390589389334804802841068999897206933044089628111031485368760563022875375957284510126705572394835602903815511471600697344 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (1531873893882201805240170210278777319047277899064589734599520822226046701937241589898737562994425277517908097857612548690756111239566416939791003258843 : Int) * (1352295203822071185077137159814439345428390589389334804802841068999897206933044089628111031485368760563022875375957284510126705572394835602903815511471600697344 : Int) = (1531873893882201805240170210278777319047277899064589734599520822226046701937241589898737562994425277517908097857612548690756111239566416939791003258843 : Int) * 1 * 2704590407644142370154274319628878690856781178778669609605682137999794413866088179256222062970737521126045750751914569020253411144789671205807631022943201394688 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G009082P08LogY) * q11EdgeS005G009082P08LogP6) / ((1 : Rat) - (q11EdgeS005G009082P08LogY ^ 2)))) = N3.frac (1531873893882201805240170210278777319047277899064589734599520822226046701937241589898737562994425277517908097857612548690756111239566416939791003258843) (1352295203822071185077137159814439345428390589389334804802841068999897206933044089628111031485368760563022875375957284510126705572394835602903815511471600697344) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS005G009082P08LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS005G009082P08LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS005G009082P08LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G009082P08LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((371238860267 : Int) * 1099511627776 - (742477720533 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge71 : (q11EdgeS005G009082P08LogUp - q11EdgeS005G009082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (742477720533 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (742477720533 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 1099511627776 * (742477720533 : Int) = (1 : Int) * 1099511627776 * (742477720533 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G009082P08LogUp - q11EdgeS005G009082P08LogDown) / q11EdgeS005G009082P08LogDown) = N3.frac (1) (742477720533) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (2869865200476190772027711343897373991699001623194246110705803516019071173983889095287155862341296082818289121351545199805708635475212549685 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (1352295203822071185077137159814439345428390589389334804802841068999897206933044089628111031485368760563022875375957284510126705572394835602903815511471600697344 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (1561900960414492218764093419585677443969791130744681699547281434694881274007665923520468241365600918450291421059230663609196344936116035121353906915749698805432320 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-1126790929574894263829788854203137241367229676075219629968178108232118629331289732035034340086328050815924207821336975415488170828668376328 : Int) * 1352295203822071185077137159814439345428390589389334804802841068999897206933044089628111031485368760563022875375957284510126705572394835602903815511471600697344 - (1531873893882201805240170210278777319047277899064589734599520822226046701937241589898737562994425277517908097857612548690756111239566416939791003258843 : Int) * 2869865200476190772027711343897373991699001623194246110705803516019071173983889095287155862341296082818289121351545199805708635475212549685) * (1561900960414492218764093419585677443969791130744681699547281434694881274007665923520468241365600918450291421059230663609196344936116035121353906915749698805432320 : Int) = (-613246866046195128215358451719180744128786941768149896040910084089191362267469756242398258179120947149378010603656961399168857000242933132584965868139519728683281 : Int) * 2869865200476190772027711343897373991699001623194246110705803516019071173983889095287155862341296082818289121351545199805708635475212549685 * 1352295203822071185077137159814439345428390589389334804802841068999897206933044089628111031485368760563022875375957284510126705572394835602903815511471600697344 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G009082P08LogY * q11EdgeS005G009082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS005G009082P08LogY) * q11EdgeS005G009082P08LogP6) / ((1 : Rat) - (q11EdgeS005G009082P08LogY ^ 2))))) = N3.frac (-613246866046195128215358451719180744128786941768149896040910084089191362267469756242398258179120947149378010603656961399168857000242933132584965868139519728683281) (1561900960414492218764093419585677443969791130744681699547281434694881274007665923520468241365600918450291421059230663609196344936116035121353906915749698805432320) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G009082P08LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (1561900960414492218764093419585677443969791130744681699547281434694881274007665923520468241365600918450291421059230663609196344936116035121353906915749698805432320 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (148954483071755620838555662115638489148120034288852853731849807233322265053526489593550514351425258488682882409976068840903887265788653862128630343985528832000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-613246866046195128215358451719180744128786941768149896040910084089191362267469756242398258179120947149378010603656961399168857000242933132584965868139519728683281 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 1561900960414492218764093419585677443969791130744681699547281434694881274007665923520468241365600918450291421059230663609196344936116035121353906915749698805432320) * (148954483071755620838555662115638489148120034288852853731849807233322265053526489593550514351425258488682882409976068840903887265788653862128630343985528832000000000000000000000 : Int) = (44763601396463480082599477894781826754367594719100942564352838031396835805621733759709513738502533514407606409409446711531234300342451676990643203424132741551664498995776720319 : Int) * 1561900960414492218764093419585677443969791130744681699547281434694881274007665923520468241365600918450291421059230663609196344936116035121353906915749698805432320 * 1000000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G009082P08LogY * q11EdgeS005G009082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS005G009082P08LogY) * q11EdgeS005G009082P08LogP6) / ((1 : Rat) - (q11EdgeS005G009082P08LogY ^ 2))))) + ((q11EdgeS005G009082P08LogK : Rat) * L2.lo)) = N3.frac (44763601396463480082599477894781826754367594719100942564352838031396835805621733759709513738502533514407606409409446711531234300342451676990643203424132741551664498995776720319) (148954483071755620838555662115638489148120034288852853731849807233322265053526489593550514351425258488682882409976068840903887265788653862128630343985528832000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (2869865200476190772027711343897373991699001623194246110705803516019071173983889095287155862341296082818289121351545199805708635475212549685 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (1352295203822071185077137159814439345428390589389334804802841068999897206933044089628111031485368760563022875375957284510126705572394835602903815511471600697344 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (1561900960414492218764093419585677443969791130744681699547281434694881274007665923520468241365600918450291421059230663609196344936116035121353906915749698805432320 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-1126790929574894263829788854203137241367229676075219629968178108232118629331289732035034340086328050815924207821336975415488170828668376328 : Int) * 1352295203822071185077137159814439345428390589389334804802841068999897206933044089628111031485368760563022875375957284510126705572394835602903815511471600697344 + (1531873893882201805240170210278777319047277899064589734599520822226046701937241589898737562994425277517908097857612548690756111239566416939791003258843 : Int) * 2869865200476190772027711343897373991699001623194246110705803516019071173983889095287155862341296082818289121351545199805708635475212549685) * (1561900960414492218764093419585677443969791130744681699547281434694881274007665923520468241365600918450291421059230663609196344936116035121353906915749698805432320 : Int) = (-613246862507566433347472281614387558384811334768937949201707797164298262925301874767370185513037176632255619537289255348083869524596316169186542737222302200755951 : Int) * 2869865200476190772027711343897373991699001623194246110705803516019071173983889095287155862341296082818289121351545199805708635475212549685 * 1352295203822071185077137159814439345428390589389334804802841068999897206933044089628111031485368760563022875375957284510126705572394835602903815511471600697344 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G009082P08LogY * q11EdgeS005G009082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS005G009082P08LogY) * q11EdgeS005G009082P08LogP6) / ((1 : Rat) - (q11EdgeS005G009082P08LogY ^ 2))))) = N3.frac (-613246862507566433347472281614387558384811334768937949201707797164298262925301874767370185513037176632255619537289255348083869524596316169186542737222302200755951) (1561900960414492218764093419585677443969791130744681699547281434694881274007665923520468241365600918450291421059230663609196344936116035121353906915749698805432320) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (1561900960414492218764093419585677443969791130744681699547281434694881274007665923520468241365600918450291421059230663609196344936116035121353906915749698805432320 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (742477720533 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (1561900960414492218764093419585677443969791130744681699547281434694881274007665923520468241365600918450291421059230663609196344936116035121353906915749698805432320 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-613246862507566433347472281614387558384811334768937949201707797164298262925301874767370185513037176632255619537289255348083869524596316169186542737222302200755951 : Int) * 742477720533 + (1 : Int) * 1561900960414492218764093419585677443969791130744681699547281434694881274007665923520468241365600918450291421059230663609196344936116035121353906915749698805432320) * (1561900960414492218764093419585677443969791130744681699547281434694881274007665923520468241365600918450291421059230663609196344936116035121353906915749698805432320 : Int) = (-613246862505462799908756766223664825699539026634601405210672882672418732842536439408725768711731685490690086580965848963123449351415506928700855557353143783388911 : Int) * 1561900960414492218764093419585677443969791130744681699547281434694881274007665923520468241365600918450291421059230663609196344936116035121353906915749698805432320 * 742477720533 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G009082P08LogY * q11EdgeS005G009082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS005G009082P08LogY) * q11EdgeS005G009082P08LogP6) / ((1 : Rat) - (q11EdgeS005G009082P08LogY ^ 2))))) + ((q11EdgeS005G009082P08LogUp - q11EdgeS005G009082P08LogDown) / q11EdgeS005G009082P08LogDown)) = N3.frac (-613246862505462799908756766223664825699539026634601405210672882672418732842536439408725768711731685490690086580965848963123449351415506928700855557353143783388911) (1561900960414492218764093419585677443969791130744681699547281434694881274007665923520468241365600918450291421059230663609196344936116035121353906915749698805432320) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G009082P08LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (1561900960414492218764093419585677443969791130744681699547281434694881274007665923520468241365600918450291421059230663609196344936116035121353906915749698805432320 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (148954483071755620838555662115638489148120034288852853731849807233322265053526489593550514351425258488682882409976068840903887265788653862128630343985528832000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-613246862505462799908756766223664825699539026634601405210672882672418732842536439408725768711731685490690086580965848963123449351415506928700855557353143783388911 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 1561900960414492218764093419585677443969791130744681699547281434694881274007665923520468241365600918450291421059230663609196344936116035121353906915749698805432320) * (148954483071755620838555662115638489148120034288852853731849807233322265053526489593550514351425258488682882409976068840903887265788653862128630343985528832000000000000000000000 : Int) = (44763601734134028360279263285247602305973964553346068170337239023553561796344447065027141716006970730423268818625060396614213413910438820268126824613487826964235824957438030401 : Int) * 1561900960414492218764093419585677443969791130744681699547281434694881274007665923520468241365600918450291421059230663609196344936116035121353906915749698805432320 * 500000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G009082P08LogY * q11EdgeS005G009082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS005G009082P08LogY) * q11EdgeS005G009082P08LogP6) / ((1 : Rat) - (q11EdgeS005G009082P08LogY ^ 2))))) + ((q11EdgeS005G009082P08LogUp - q11EdgeS005G009082P08LogDown) / q11EdgeS005G009082P08LogDown)) + ((q11EdgeS005G009082P08LogK : Rat) * L2.hi)) = N3.frac (44763601734134028360279263285247602305973964553346068170337239023553561796344447065027141716006970730423268818625060396614213413910438820268126824613487826964235824957438030401) (148954483071755620838555662115638489148120034288852853731849807233322265053526489593550514351425258488682882409976068840903887265788653862128630343985528832000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (148954483071755620838555662115638489148120034288852853731849807233322265053526489593550514351425258488682882409976068840903887265788653862128630343985528832000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (330423759134 : Int) * 148954483071755620838555662115638489148120034288852853731849807233322265053526489593550514351425258488682882409976068840903887265788653862128630343985528832000000000000000000000 ≤ (44763601396463480082599477894781826754367594719100942564352838031396835805621733759709513738502533514407606409409446711531234300342451676990643203424132741551664498995776720319 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (44763601396463480082599477894781826754367594719100942564352838031396835805621733759709513738502533514407606409409446711531234300342451676990643203424132741551664498995776720319 : Int) * 1099511627776 < ((330423759134 : Int)+1) * 148954483071755620838555662115638489148120034288852853731849807233322265053526489593550514351425258488682882409976068840903887265788653862128630343985528832000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G009082P08LogY * q11EdgeS005G009082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS005G009082P08LogY) * q11EdgeS005G009082P08LogP6) / ((1 : Rat) - (q11EdgeS005G009082P08LogY ^ 2))))) + ((q11EdgeS005G009082P08LogK : Rat) * L2.lo))) = N3.frac (330423759134) 1099511627776 := root129_rdn_cert (330423759134 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (148954483071755620838555662115638489148120034288852853731849807233322265053526489593550514351425258488682882409976068840903887265788653862128630343985528832000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((330423761628 : Int)-1) * 148954483071755620838555662115638489148120034288852853731849807233322265053526489593550514351425258488682882409976068840903887265788653862128630343985528832000000000000000000000 < (44763601734134028360279263285247602305973964553346068170337239023553561796344447065027141716006970730423268818625060396614213413910438820268126824613487826964235824957438030401 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (44763601734134028360279263285247602305973964553346068170337239023553561796344447065027141716006970730423268818625060396614213413910438820268126824613487826964235824957438030401 : Int) * 1099511627776 ≤ (330423761628 : Int) * 148954483071755620838555662115638489148120034288852853731849807233322265053526489593550514351425258488682882409976068840903887265788653862128630343985528832000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G009082P08LogY * q11EdgeS005G009082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS005G009082P08LogY) * q11EdgeS005G009082P08LogP6) / ((1 : Rat) - (q11EdgeS005G009082P08LogY ^ 2))))) + ((q11EdgeS005G009082P08LogUp - q11EdgeS005G009082P08LogDown) / q11EdgeS005G009082P08LogDown)) + ((q11EdgeS005G009082P08LogK : Rat) * L2.hi))) = N3.frac (330423761628) 1099511627776 := root129_rup_cert (330423761628 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G009082P08LogPositive.lo = N3.frac (165211879567) (549755813888) := by simp only [q11EdgeS005G009082P08LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G009082P08LogPositive.hi = N3.frac (82605940407) (274877906944) := by simp only [q11EdgeS005G009082P08LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (330423759134 : Int) * 549755813888 = (165211879567 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G009082P08LogY * q11EdgeS005G009082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS005G009082P08LogY) * q11EdgeS005G009082P08LogP6) / ((1 : Rat) - (q11EdgeS005G009082P08LogY ^ 2))))) + ((q11EdgeS005G009082P08LogK : Rat) * L2.lo))) = q11EdgeS005G009082P08LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (330423761628 : Int) * 274877906944 = (82605940407 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G009082P08LogY * q11EdgeS005G009082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS005G009082P08LogY) * q11EdgeS005G009082P08LogP6) / ((1 : Rat) - (q11EdgeS005G009082P08LogY ^ 2))))) + ((q11EdgeS005G009082P08LogUp - q11EdgeS005G009082P08LogDown) / q11EdgeS005G009082P08LogDown)) + ((q11EdgeS005G009082P08LogK : Rat) * L2.hi))) = q11EdgeS005G009082P08LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G009082P08LogValue : QI := ⟨((165211879567 : Rat) / 549755813888), ((82605940407 : Rat) / 274877906944)⟩
theorem q11EdgeS005G009082P08LogValue_exact : logI q11EdgeS005G009082P08LogArgument = q11EdgeS005G009082P08LogValue := by
  refine q11LogI082_exact q11EdgeS005G009082P08LogArgument q11EdgeS005G009082P08LogK q11EdgeS005G009082P08LogPositive q11EdgeS005G009082P08LogValue q11EdgeS005G009082P08LogK_exact q11EdgeS005G009082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G009082P08LogArgument = N3.frac (38416989593473350287817161889276620410321) (28445248654619148752787401572908025000000) := by simp only [q11EdgeS005G009082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (28445248654619148752787401572908025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 28445248654619148752787401572908025000000 < (38416989593473350287817161889276620410321 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G009082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G009082P08LogPositive.lo = N3.frac (165211879567) (549755813888) := by simp only [q11EdgeS005G009082P08LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G009082P08LogPositive.hi = N3.frac (82605940407) (274877906944) := by simp only [q11EdgeS005G009082P08LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G009082P08LogValue.lo = N3.frac (165211879567) (549755813888) := by simp only [q11EdgeS005G009082P08LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G009082P08LogValue.hi = N3.frac (82605940407) (274877906944) := by simp only [q11EdgeS005G009082P08LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (165211879567 : Int) * 549755813888 = (165211879567 : Int) * 549755813888 := by decide +kernel
  have hBridge16 : q11EdgeS005G009082P08LogPositive.lo = q11EdgeS005G009082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (82605940407 : Int) * 274877906944 = (82605940407 : Int) * 274877906944 := by decide +kernel
  have hBridge20 : q11EdgeS005G009082P08LogPositive.hi = q11EdgeS005G009082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G009082P08AtanMagnitude : Rat := ((5202775177145470127 : Rat) / 27512748431250000000)
def q11EdgeS005G009082P08AtanReduced : Rat := ((5202775177145470127 : Rat) / 27512748431250000000)
def q11EdgeS005G009082P08AtanRatio : Rat := ((-6701647722668119492 : Rat) / 115253768902145470127)
def q11EdgeS005G009082P08AtanDown : Rat := ((-63933176907 : Rat) / 1099511627776)
def q11EdgeS005G009082P08AtanUp : Rat := ((-31966588453 : Rat) / 549755813888)
def q11EdgeS005G009082P08AtanIndex : Nat := 1
theorem q11EdgeS005G009082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G009082P08AtanArgument = q11EdgeS005G009082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS005G009082P08AtanArgument = N3.frac (-5202775177145470127) (27512748431250000000) := by simp only [q11EdgeS005G009082P08AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (27512748431250000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-5202775177145470127 : Int) * 1 < (0 : Int) * 27512748431250000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G009082P08AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G009082P08AtanArgument) = N3.frac (5202775177145470127) (27512748431250000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-5202775177145470127) (27512748431250000000))
  have hBridge8 : q11EdgeS005G009082P08AtanMagnitude = N3.frac (5202775177145470127) (27512748431250000000) := by simp only [q11EdgeS005G009082P08AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (27512748431250000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (27512748431250000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (5202775177145470127 : Int) * 27512748431250000000 = (5202775177145470127 : Int) * 27512748431250000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G009082P08AtanArgument) = q11EdgeS005G009082P08AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G009082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS005G009082P08AtanMagnitude = q11EdgeS005G009082P08AtanReduced := by
  have hBridge1 : q11EdgeS005G009082P08AtanMagnitude = N3.frac (5202775177145470127) (27512748431250000000) := by simp only [q11EdgeS005G009082P08AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (27512748431250000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (5202775177145470127 : Int) * 1 ≤ (1 : Int) * 27512748431250000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G009082P08AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G009082P08AtanReduced = N3.frac (5202775177145470127) (27512748431250000000) := by simp only [q11EdgeS005G009082P08AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (27512748431250000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (27512748431250000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (5202775177145470127 : Int) * 27512748431250000000 = (5202775177145470127 : Int) * 27512748431250000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G009082P08AtanMagnitude = q11EdgeS005G009082P08AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G009082P08AtanIndex_exact : atIdx q11EdgeS005G009082P08AtanReduced = q11EdgeS005G009082P08AtanIndex := by
  have hBridge1 : q11EdgeS005G009082P08AtanReduced = N3.frac (5202775177145470127) (27512748431250000000) := by simp only [q11EdgeS005G009082P08AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (27512748431250000000 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 27512748431250000000 ≤ (5202775177145470127 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G009082P08AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (27512748431250000000 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (5202775177145470127 : Int) * 8 < (3 : Int) * 27512748431250000000 := by decide +kernel
  have hBridge25 : q11EdgeS005G009082P08AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G009082P08AtanIndex]
theorem q11EdgeS005G009082P08AtanRatio_exact : (q11EdgeS005G009082P08AtanReduced - (q11EdgeS005G009082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS005G009082P08AtanReduced * ((q11EdgeS005G009082P08AtanIndex : Rat) / 4)) = q11EdgeS005G009082P08AtanRatio := by
  have hBridge1 : q11EdgeS005G009082P08AtanReduced = N3.frac (5202775177145470127) (27512748431250000000) := by simp only [q11EdgeS005G009082P08AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G009082P08AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G009082P08AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G009082P08AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G009082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (27512748431250000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (27512748431250000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((5202775177145470127 : Int) * 4 - (1 : Int) * 27512748431250000000) * (27512748431250000000 : Int) = (-1675411930667029873 : Int) * 27512748431250000000 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G009082P08AtanReduced - ((q11EdgeS005G009082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (-1675411930667029873) (27512748431250000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (27512748431250000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (110050993725000000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (5202775177145470127 : Int) * (1 : Int) * (110050993725000000000 : Int) = (5202775177145470127 : Int) * 27512748431250000000 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G009082P08AtanReduced * ((q11EdgeS005G009082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (5202775177145470127) (110050993725000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (110050993725000000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (110050993725000000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 110050993725000000000 + (5202775177145470127 : Int) * 1) * (110050993725000000000 : Int) = (115253768902145470127 : Int) * 1 * 110050993725000000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G009082P08AtanReduced * ((q11EdgeS005G009082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (115253768902145470127) (110050993725000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (27512748431250000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (110050993725000000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (115253768902145470127 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (115253768902145470127 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-1675411930667029873 : Int) * 110050993725000000000 * (115253768902145470127 : Int) = (-6701647722668119492 : Int) * 27512748431250000000 * (115253768902145470127 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G009082P08AtanReduced - ((q11EdgeS005G009082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G009082P08AtanReduced * ((q11EdgeS005G009082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-6701647722668119492) (115253768902145470127) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G009082P08AtanRatio = N3.frac (-6701647722668119492) (115253768902145470127) := by simp only [q11EdgeS005G009082P08AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (115253768902145470127 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (115253768902145470127 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-6701647722668119492 : Int) * 115253768902145470127 = (-6701647722668119492 : Int) * 115253768902145470127 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G009082P08AtanReduced - ((q11EdgeS005G009082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G009082P08AtanReduced * ((q11EdgeS005G009082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G009082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G009082P08AtanDown_exact : rdn q11EdgeS005G009082P08AtanRatio = q11EdgeS005G009082P08AtanDown := by
  have hBridge1 : q11EdgeS005G009082P08AtanRatio = N3.frac (-6701647722668119492) (115253768902145470127) := by simp only [q11EdgeS005G009082P08AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (115253768902145470127 : Nat) := by decide +kernel
  have hInt3 : (-63933176907 : Int) * 115253768902145470127 ≤ (-6701647722668119492 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-6701647722668119492 : Int) * 1099511627776 < ((-63933176907 : Int)+1) * 115253768902145470127 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G009082P08AtanRatio) = N3.frac (-63933176907) 1099511627776 := root129_rdn_cert (-63933176907 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G009082P08AtanDown = N3.frac (-63933176907) (1099511627776) := by simp only [q11EdgeS005G009082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-63933176907 : Int) * 1099511627776 = (-63933176907 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G009082P08AtanRatio) = q11EdgeS005G009082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G009082P08AtanUp_exact : rup q11EdgeS005G009082P08AtanRatio = q11EdgeS005G009082P08AtanUp := by
  have hBridge1 : q11EdgeS005G009082P08AtanRatio = N3.frac (-6701647722668119492) (115253768902145470127) := by simp only [q11EdgeS005G009082P08AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (115253768902145470127 : Nat) := by decide +kernel
  have hInt3 : ((-63933176906 : Int)-1) * 115253768902145470127 < (-6701647722668119492 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-6701647722668119492 : Int) * 1099511627776 ≤ (-63933176906 : Int) * 115253768902145470127 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G009082P08AtanRatio) = N3.frac (-63933176906) 1099511627776 := root129_rup_cert (-63933176906 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G009082P08AtanUp = N3.frac (-31966588453) (549755813888) := by simp only [q11EdgeS005G009082P08AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-63933176906 : Int) * 549755813888 = (-31966588453 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G009082P08AtanRatio) = q11EdgeS005G009082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G009082P08AtanH0 : Rat := ((993048025266671356182898685539316738593778874774366066145664244698743169499766497626866393651452523195224193522743409940437 : Rat) / (385 * 2 ^ 400))
def q11EdgeS005G009082P08AtanH1 : Rat := ((820690768051757884849254445874640123698497660678058480404307710472249137364757959788627038248980681 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS005G009082P08AtanH2 : Rat := ((135719525709338945259758402527338467638805406864913566002090032067956400357 : Rat) / (385 * 2 ^ 240))
def q11EdgeS005G009082P08AtanH3 : Rat := ((16034358323762644751875466665619930674247190627671 : Rat) / (77 * 2 ^ 160))
def q11EdgeS005G009082P08AtanH4 : Rat := ((13261396955776125098988095 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G009082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G009082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G009082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G009082P08AtanP1 : Rat := ((4087451109421758086649 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G009082P08AtanP2 : Rat := ((16707256571913160999184226171135825392049201 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G009082P08AtanP3 : Rat := ((68290094410260408742735139014913381568161783358461930311029217449 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G009082P08AtanP4 : Rat := ((279132422159735508249837039684949512939631938966617338509445642824804061154226004738401 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G009082P08AtanP5 : Rat := ((1140940128632393434634266033136880721797683007320503988289912474712955792404004119455347568595696613535708249 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G009082P08AtanP6 : Rat := ((4663536994562279923353211902619111346340921926644173998223441780685932597172333244603963320664735122146270377055607246937326067601 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G009082P08AtanH6_exact : hsum (-q11EdgeS005G009082P08AtanDown ^ 2) 6 0 = q11EdgeS005G009082P08AtanH6 := by
  have hBridge1 : q11EdgeS005G009082P08AtanDown = N3.frac (-63933176907) (1099511627776) := by simp only [q11EdgeS005G009082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-63933176907 : Int) * (-63933176907 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4087451109421758086649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G009082P08AtanDown * q11EdgeS005G009082P08AtanDown) = N3.frac (4087451109421758086649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082P08AtanDown ^ 2) = (q11EdgeS005G009082P08AtanDown * q11EdgeS005G009082P08AtanDown) := pow_two q11EdgeS005G009082P08AtanDown
  have hBridge8 : (q11EdgeS005G009082P08AtanDown ^ 2) = N3.frac (4087451109421758086649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G009082P08AtanDown ^ 2)) = N3.frac (-4087451109421758086649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4087451109421758086649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G009082P08AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G009082P08AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G009082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G009082P08AtanH5_exact : hsum (-q11EdgeS005G009082P08AtanDown ^ 2) 5 1 = q11EdgeS005G009082P08AtanH5 := by
  have hBridge1 : q11EdgeS005G009082P08AtanDown = N3.frac (-63933176907) (1099511627776) := by simp only [q11EdgeS005G009082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-63933176907 : Int) * (-63933176907 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4087451109421758086649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G009082P08AtanDown * q11EdgeS005G009082P08AtanDown) = N3.frac (4087451109421758086649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082P08AtanDown ^ 2) = (q11EdgeS005G009082P08AtanDown * q11EdgeS005G009082P08AtanDown) := pow_two q11EdgeS005G009082P08AtanDown
  have hBridge8 : (q11EdgeS005G009082P08AtanDown ^ 2) = N3.frac (4087451109421758086649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G009082P08AtanDown ^ 2)) = N3.frac (-4087451109421758086649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4087451109421758086649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G009082P08AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G009082P08AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G009082P08AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G009082P08AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-4087451109421758086649 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G009082P08AtanDown ^ 2)) * q11EdgeS005G009082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G009082P08AtanDown ^ 2)) * q11EdgeS005G009082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G009082P08AtanDown ^ 2)) * q11EdgeS005G009082P08AtanH6)) = q11EdgeS005G009082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G009082P08AtanDown ^ 2) 5 0 q11EdgeS005G009082P08AtanH6 q11EdgeS005G009082P08AtanH5 q11EdgeS005G009082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_3d7d2e342218c25f : q11EdgeS005G009082P08AtanH4 = N3.frac (13261396955776125098988095) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G009082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082P08AtanH4_exact : hsum (-q11EdgeS005G009082P08AtanDown ^ 2) 4 2 = q11EdgeS005G009082P08AtanH4 := by
  have hBridge1 : q11EdgeS005G009082P08AtanDown = N3.frac (-63933176907) (1099511627776) := by simp only [q11EdgeS005G009082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-63933176907 : Int) * (-63933176907 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4087451109421758086649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G009082P08AtanDown * q11EdgeS005G009082P08AtanDown) = N3.frac (4087451109421758086649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082P08AtanDown ^ 2) = (q11EdgeS005G009082P08AtanDown * q11EdgeS005G009082P08AtanDown) := pow_two q11EdgeS005G009082P08AtanDown
  have hBridge8 : (q11EdgeS005G009082P08AtanDown ^ 2) = N3.frac (4087451109421758086649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G009082P08AtanDown ^ 2)) = N3.frac (-4087451109421758086649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4087451109421758086649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G009082P08AtanH4 = N3.frac (13261396955776125098988095) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3d7d2e342218c25f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G009082P08AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G009082P08AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4087451109421758086649 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-4087451109421758086649 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G009082P08AtanDown ^ 2)) * q11EdgeS005G009082P08AtanH5) = N3.frac (-4087451109421758086649) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-4087451109421758086649 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13261396955776125098988095 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G009082P08AtanDown ^ 2)) * q11EdgeS005G009082P08AtanH5)) = N3.frac (13261396955776125098988095) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13261396955776125098988095 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13261396955776125098988095 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G009082P08AtanDown ^ 2)) * q11EdgeS005G009082P08AtanH5)) = q11EdgeS005G009082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G009082P08AtanDown ^ 2) 4 1 q11EdgeS005G009082P08AtanH5 q11EdgeS005G009082P08AtanH4 q11EdgeS005G009082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_8f66e1a184ad2081 : q11EdgeS005G009082P08AtanH3 = N3.frac (16034358323762644751875466665619930674247190627671) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G009082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082P08AtanH3_exact : hsum (-q11EdgeS005G009082P08AtanDown ^ 2) 3 3 = q11EdgeS005G009082P08AtanH3 := by
  have hBridge1 : q11EdgeS005G009082P08AtanDown = N3.frac (-63933176907) (1099511627776) := by simp only [q11EdgeS005G009082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-63933176907 : Int) * (-63933176907 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4087451109421758086649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G009082P08AtanDown * q11EdgeS005G009082P08AtanDown) = N3.frac (4087451109421758086649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082P08AtanDown ^ 2) = (q11EdgeS005G009082P08AtanDown * q11EdgeS005G009082P08AtanDown) := pow_two q11EdgeS005G009082P08AtanDown
  have hBridge8 : (q11EdgeS005G009082P08AtanDown ^ 2) = N3.frac (4087451109421758086649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G009082P08AtanDown ^ 2)) = N3.frac (-4087451109421758086649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4087451109421758086649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G009082P08AtanH3 = N3.frac (16034358323762644751875466665619930674247190627671) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8f66e1a184ad2081
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G009082P08AtanH4 = N3.frac (13261396955776125098988095) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3d7d2e342218c25f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4087451109421758086649 : Int) * (13261396955776125098988095 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-6022812411041049766438070608454648852581049295 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G009082P08AtanDown ^ 2)) * q11EdgeS005G009082P08AtanH4) = N3.frac (-6022812411041049766438070608454648852581049295) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-6022812411041049766438070608454648852581049295 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16034358323762644751875466665619930674247190627671 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G009082P08AtanDown ^ 2)) * q11EdgeS005G009082P08AtanH4)) = N3.frac (16034358323762644751875466665619930674247190627671) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16034358323762644751875466665619930674247190627671 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16034358323762644751875466665619930674247190627671 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G009082P08AtanDown ^ 2)) * q11EdgeS005G009082P08AtanH4)) = q11EdgeS005G009082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G009082P08AtanDown ^ 2) 3 2 q11EdgeS005G009082P08AtanH4 q11EdgeS005G009082P08AtanH3 q11EdgeS005G009082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_2050fb43f796b41f : q11EdgeS005G009082P08AtanH2 = N3.frac (135719525709338945259758402527338467638805406864913566002090032067956400357) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G009082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082P08AtanH2_exact : hsum (-q11EdgeS005G009082P08AtanDown ^ 2) 2 4 = q11EdgeS005G009082P08AtanH2 := by
  have hBridge1 : q11EdgeS005G009082P08AtanDown = N3.frac (-63933176907) (1099511627776) := by simp only [q11EdgeS005G009082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-63933176907 : Int) * (-63933176907 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4087451109421758086649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G009082P08AtanDown * q11EdgeS005G009082P08AtanDown) = N3.frac (4087451109421758086649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082P08AtanDown ^ 2) = (q11EdgeS005G009082P08AtanDown * q11EdgeS005G009082P08AtanDown) := pow_two q11EdgeS005G009082P08AtanDown
  have hBridge8 : (q11EdgeS005G009082P08AtanDown ^ 2) = N3.frac (4087451109421758086649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G009082P08AtanDown ^ 2)) = N3.frac (-4087451109421758086649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4087451109421758086649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G009082P08AtanH2 = N3.frac (135719525709338945259758402527338467638805406864913566002090032067956400357) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2050fb43f796b41f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G009082P08AtanH3 = N3.frac (16034358323762644751875466665619930674247190627671) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8f66e1a184ad2081
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-4087451109421758086649 : Int) * (16034358323762644751875466665619930674247190627671 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-65539655719329623631101005973251615982170638901818754654729086315064479 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G009082P08AtanDown ^ 2)) * q11EdgeS005G009082P08AtanH3) = N3.frac (-65539655719329623631101005973251615982170638901818754654729086315064479) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-65539655719329623631101005973251615982170638901818754654729086315064479 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135719525709338945259758402527338467638805406864913566002090032067956400357 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G009082P08AtanDown ^ 2)) * q11EdgeS005G009082P08AtanH3)) = N3.frac (135719525709338945259758402527338467638805406864913566002090032067956400357) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135719525709338945259758402527338467638805406864913566002090032067956400357 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135719525709338945259758402527338467638805406864913566002090032067956400357 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G009082P08AtanDown ^ 2)) * q11EdgeS005G009082P08AtanH3)) = q11EdgeS005G009082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G009082P08AtanDown ^ 2) 2 3 q11EdgeS005G009082P08AtanH3 q11EdgeS005G009082P08AtanH2 q11EdgeS005G009082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_fc4313a3de0396c7 : q11EdgeS005G009082P08AtanH1 = N3.frac (820690768051757884849254445874640123698497660678058480404307710472249137364757959788627038248980681) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G009082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082P08AtanH1_exact : hsum (-q11EdgeS005G009082P08AtanDown ^ 2) 1 5 = q11EdgeS005G009082P08AtanH1 := by
  have hBridge1 : q11EdgeS005G009082P08AtanDown = N3.frac (-63933176907) (1099511627776) := by simp only [q11EdgeS005G009082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-63933176907 : Int) * (-63933176907 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4087451109421758086649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G009082P08AtanDown * q11EdgeS005G009082P08AtanDown) = N3.frac (4087451109421758086649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082P08AtanDown ^ 2) = (q11EdgeS005G009082P08AtanDown * q11EdgeS005G009082P08AtanDown) := pow_two q11EdgeS005G009082P08AtanDown
  have hBridge8 : (q11EdgeS005G009082P08AtanDown ^ 2) = N3.frac (4087451109421758086649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G009082P08AtanDown ^ 2)) = N3.frac (-4087451109421758086649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4087451109421758086649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G009082P08AtanH1 = N3.frac (820690768051757884849254445874640123698497660678058480404307710472249137364757959788627038248980681) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_fc4313a3de0396c7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G009082P08AtanH2 = N3.frac (135719525709338945259758402527338467638805406864913566002090032067956400357) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2050fb43f796b41f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-4087451109421758086649 : Int) * (135719525709338945259758402527338467638805406864913566002090032067956400357 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-554746925930832290942970333545813474514526809750945341767769513101819020262883990071121740533693 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G009082P08AtanDown ^ 2)) * q11EdgeS005G009082P08AtanH2) = N3.frac (-554746925930832290942970333545813474514526809750945341767769513101819020262883990071121740533693) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-554746925930832290942970333545813474514526809750945341767769513101819020262883990071121740533693 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (820690768051757884849254445874640123698497660678058480404307710472249137364757959788627038248980681 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G009082P08AtanDown ^ 2)) * q11EdgeS005G009082P08AtanH2)) = N3.frac (820690768051757884849254445874640123698497660678058480404307710472249137364757959788627038248980681) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (820690768051757884849254445874640123698497660678058480404307710472249137364757959788627038248980681 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (820690768051757884849254445874640123698497660678058480404307710472249137364757959788627038248980681 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G009082P08AtanDown ^ 2)) * q11EdgeS005G009082P08AtanH2)) = q11EdgeS005G009082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G009082P08AtanDown ^ 2) 1 4 q11EdgeS005G009082P08AtanH2 q11EdgeS005G009082P08AtanH1 q11EdgeS005G009082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_b8837cca5195f3f7 : q11EdgeS005G009082P08AtanH0 = N3.frac (993048025266671356182898685539316738593778874774366066145664244698743169499766497626866393651452523195224193522743409940437) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G009082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082P08AtanH0_exact : hsum (-q11EdgeS005G009082P08AtanDown ^ 2) 0 6 = q11EdgeS005G009082P08AtanH0 := by
  have hBridge1 : q11EdgeS005G009082P08AtanDown = N3.frac (-63933176907) (1099511627776) := by simp only [q11EdgeS005G009082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-63933176907 : Int) * (-63933176907 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4087451109421758086649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G009082P08AtanDown * q11EdgeS005G009082P08AtanDown) = N3.frac (4087451109421758086649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082P08AtanDown ^ 2) = (q11EdgeS005G009082P08AtanDown * q11EdgeS005G009082P08AtanDown) := pow_two q11EdgeS005G009082P08AtanDown
  have hBridge8 : (q11EdgeS005G009082P08AtanDown ^ 2) = N3.frac (4087451109421758086649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G009082P08AtanDown ^ 2)) = N3.frac (-4087451109421758086649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4087451109421758086649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G009082P08AtanH0 = N3.frac (993048025266671356182898685539316738593778874774366066145664244698743169499766497626866393651452523195224193522743409940437) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b8837cca5195f3f7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G009082P08AtanH1 = N3.frac (820690768051757884849254445874640123698497660678058480404307710472249137364757959788627038248980681) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_fc4313a3de0396c7
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-4087451109421758086649 : Int) * (820690768051757884849254445874640123698497660678058480404307710472249137364757959788627038248980681 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-1118177796788450834630195681842833023157855464884986294139607569406164976717362305547067361400541907598527686764375009323 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G009082P08AtanDown ^ 2)) * q11EdgeS005G009082P08AtanH1) = N3.frac (-1118177796788450834630195681842833023157855464884986294139607569406164976717362305547067361400541907598527686764375009323) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-1118177796788450834630195681842833023157855464884986294139607569406164976717362305547067361400541907598527686764375009323 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (993048025266671356182898685539316738593778874774366066145664244698743169499766497626866393651452523195224193522743409940437 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G009082P08AtanDown ^ 2)) * q11EdgeS005G009082P08AtanH1)) = N3.frac (993048025266671356182898685539316738593778874774366066145664244698743169499766497626866393651452523195224193522743409940437) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (993048025266671356182898685539316738593778874774366066145664244698743169499766497626866393651452523195224193522743409940437 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (993048025266671356182898685539316738593778874774366066145664244698743169499766497626866393651452523195224193522743409940437 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G009082P08AtanDown ^ 2)) * q11EdgeS005G009082P08AtanH1)) = q11EdgeS005G009082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G009082P08AtanDown ^ 2) 0 5 q11EdgeS005G009082P08AtanH1 q11EdgeS005G009082P08AtanH0 q11EdgeS005G009082P08AtanH1_exact hBridge33
theorem q11EdgeS005G009082P08AtanP0_exact : (q11EdgeS005G009082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G009082P08AtanP0 := by
  have hBridge1 : q11EdgeS005G009082P08AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G009082P08AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G009082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_347edf991e2a5413 : q11EdgeS005G009082P08AtanP1 = N3.frac (4087451109421758086649) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G009082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082P08AtanP1_exact : (q11EdgeS005G009082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G009082P08AtanP1 := by
  have hBridge1 : q11EdgeS005G009082P08AtanP1 = N3.frac (4087451109421758086649) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_347edf991e2a5413
  have hBridge2 : q11EdgeS005G009082P08AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G009082P08AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G009082P08AtanDown = N3.frac (-63933176907) (1099511627776) := by simp only [q11EdgeS005G009082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-63933176907 : Int) * (-63933176907 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4087451109421758086649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G009082P08AtanDown * q11EdgeS005G009082P08AtanDown) = N3.frac (4087451109421758086649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G009082P08AtanDown ^ 2) = (q11EdgeS005G009082P08AtanDown * q11EdgeS005G009082P08AtanDown) := pow_two q11EdgeS005G009082P08AtanDown
  have hBridge10 : (q11EdgeS005G009082P08AtanDown ^ 2) = N3.frac (4087451109421758086649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (4087451109421758086649 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4087451109421758086649 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G009082P08AtanP0 * (q11EdgeS005G009082P08AtanDown ^ 2)) = N3.frac (4087451109421758086649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4087451109421758086649 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (4087451109421758086649 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G009082P08AtanP0 * (q11EdgeS005G009082P08AtanDown ^ 2)) = q11EdgeS005G009082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G009082P08AtanDown ^ 2) 0 q11EdgeS005G009082P08AtanP0 q11EdgeS005G009082P08AtanP1 q11EdgeS005G009082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_b3e16bc5e595d22a : q11EdgeS005G009082P08AtanP2 = N3.frac (16707256571913160999184226171135825392049201) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G009082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082P08AtanP2_exact : (q11EdgeS005G009082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G009082P08AtanP2 := by
  have hBridge1 : q11EdgeS005G009082P08AtanP2 = N3.frac (16707256571913160999184226171135825392049201) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b3e16bc5e595d22a
  have hBridge2 : q11EdgeS005G009082P08AtanP1 = N3.frac (4087451109421758086649) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_347edf991e2a5413
  have hBridge3 : q11EdgeS005G009082P08AtanDown = N3.frac (-63933176907) (1099511627776) := by simp only [q11EdgeS005G009082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-63933176907 : Int) * (-63933176907 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4087451109421758086649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G009082P08AtanDown * q11EdgeS005G009082P08AtanDown) = N3.frac (4087451109421758086649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G009082P08AtanDown ^ 2) = (q11EdgeS005G009082P08AtanDown * q11EdgeS005G009082P08AtanDown) := pow_two q11EdgeS005G009082P08AtanDown
  have hBridge10 : (q11EdgeS005G009082P08AtanDown ^ 2) = N3.frac (4087451109421758086649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4087451109421758086649 : Int) * (4087451109421758086649 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (16707256571913160999184226171135825392049201 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G009082P08AtanP1 * (q11EdgeS005G009082P08AtanDown ^ 2)) = N3.frac (16707256571913160999184226171135825392049201) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (16707256571913160999184226171135825392049201 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (16707256571913160999184226171135825392049201 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G009082P08AtanP1 * (q11EdgeS005G009082P08AtanDown ^ 2)) = q11EdgeS005G009082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G009082P08AtanDown ^ 2) 1 q11EdgeS005G009082P08AtanP1 q11EdgeS005G009082P08AtanP2 q11EdgeS005G009082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_b86b6bece9b23d64 : q11EdgeS005G009082P08AtanP3 = N3.frac (68290094410260408742735139014913381568161783358461930311029217449) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G009082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082P08AtanP3_exact : (q11EdgeS005G009082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G009082P08AtanP3 := by
  have hBridge1 : q11EdgeS005G009082P08AtanP3 = N3.frac (68290094410260408742735139014913381568161783358461930311029217449) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b86b6bece9b23d64
  have hBridge2 : q11EdgeS005G009082P08AtanP2 = N3.frac (16707256571913160999184226171135825392049201) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b3e16bc5e595d22a
  have hBridge3 : q11EdgeS005G009082P08AtanDown = N3.frac (-63933176907) (1099511627776) := by simp only [q11EdgeS005G009082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-63933176907 : Int) * (-63933176907 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4087451109421758086649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G009082P08AtanDown * q11EdgeS005G009082P08AtanDown) = N3.frac (4087451109421758086649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G009082P08AtanDown ^ 2) = (q11EdgeS005G009082P08AtanDown * q11EdgeS005G009082P08AtanDown) := pow_two q11EdgeS005G009082P08AtanDown
  have hBridge10 : (q11EdgeS005G009082P08AtanDown ^ 2) = N3.frac (4087451109421758086649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (16707256571913160999184226171135825392049201 : Int) * (4087451109421758086649 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (68290094410260408742735139014913381568161783358461930311029217449 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G009082P08AtanP2 * (q11EdgeS005G009082P08AtanDown ^ 2)) = N3.frac (68290094410260408742735139014913381568161783358461930311029217449) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (68290094410260408742735139014913381568161783358461930311029217449 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (68290094410260408742735139014913381568161783358461930311029217449 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G009082P08AtanP2 * (q11EdgeS005G009082P08AtanDown ^ 2)) = q11EdgeS005G009082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G009082P08AtanDown ^ 2) 2 q11EdgeS005G009082P08AtanP2 q11EdgeS005G009082P08AtanP3 q11EdgeS005G009082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_94fc15a7f848adb0 : q11EdgeS005G009082P08AtanP4 = N3.frac (279132422159735508249837039684949512939631938966617338509445642824804061154226004738401) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G009082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082P08AtanP4_exact : (q11EdgeS005G009082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G009082P08AtanP4 := by
  have hBridge1 : q11EdgeS005G009082P08AtanP4 = N3.frac (279132422159735508249837039684949512939631938966617338509445642824804061154226004738401) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_94fc15a7f848adb0
  have hBridge2 : q11EdgeS005G009082P08AtanP3 = N3.frac (68290094410260408742735139014913381568161783358461930311029217449) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b86b6bece9b23d64
  have hBridge3 : q11EdgeS005G009082P08AtanDown = N3.frac (-63933176907) (1099511627776) := by simp only [q11EdgeS005G009082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-63933176907 : Int) * (-63933176907 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4087451109421758086649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G009082P08AtanDown * q11EdgeS005G009082P08AtanDown) = N3.frac (4087451109421758086649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G009082P08AtanDown ^ 2) = (q11EdgeS005G009082P08AtanDown * q11EdgeS005G009082P08AtanDown) := pow_two q11EdgeS005G009082P08AtanDown
  have hBridge10 : (q11EdgeS005G009082P08AtanDown ^ 2) = N3.frac (4087451109421758086649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (68290094410260408742735139014913381568161783358461930311029217449 : Int) * (4087451109421758086649 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (279132422159735508249837039684949512939631938966617338509445642824804061154226004738401 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G009082P08AtanP3 * (q11EdgeS005G009082P08AtanDown ^ 2)) = N3.frac (279132422159735508249837039684949512939631938966617338509445642824804061154226004738401) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (279132422159735508249837039684949512939631938966617338509445642824804061154226004738401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (279132422159735508249837039684949512939631938966617338509445642824804061154226004738401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G009082P08AtanP3 * (q11EdgeS005G009082P08AtanDown ^ 2)) = q11EdgeS005G009082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G009082P08AtanDown ^ 2) 3 q11EdgeS005G009082P08AtanP3 q11EdgeS005G009082P08AtanP4 q11EdgeS005G009082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_d98939e9ea83f413 : q11EdgeS005G009082P08AtanP5 = N3.frac (1140940128632393434634266033136880721797683007320503988289912474712955792404004119455347568595696613535708249) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G009082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082P08AtanP5_exact : (q11EdgeS005G009082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G009082P08AtanP5 := by
  have hBridge1 : q11EdgeS005G009082P08AtanP5 = N3.frac (1140940128632393434634266033136880721797683007320503988289912474712955792404004119455347568595696613535708249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d98939e9ea83f413
  have hBridge2 : q11EdgeS005G009082P08AtanP4 = N3.frac (279132422159735508249837039684949512939631938966617338509445642824804061154226004738401) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_94fc15a7f848adb0
  have hBridge3 : q11EdgeS005G009082P08AtanDown = N3.frac (-63933176907) (1099511627776) := by simp only [q11EdgeS005G009082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-63933176907 : Int) * (-63933176907 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4087451109421758086649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G009082P08AtanDown * q11EdgeS005G009082P08AtanDown) = N3.frac (4087451109421758086649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G009082P08AtanDown ^ 2) = (q11EdgeS005G009082P08AtanDown * q11EdgeS005G009082P08AtanDown) := pow_two q11EdgeS005G009082P08AtanDown
  have hBridge10 : (q11EdgeS005G009082P08AtanDown ^ 2) = N3.frac (4087451109421758086649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (279132422159735508249837039684949512939631938966617338509445642824804061154226004738401 : Int) * (4087451109421758086649 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1140940128632393434634266033136880721797683007320503988289912474712955792404004119455347568595696613535708249 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G009082P08AtanP4 * (q11EdgeS005G009082P08AtanDown ^ 2)) = N3.frac (1140940128632393434634266033136880721797683007320503988289912474712955792404004119455347568595696613535708249) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1140940128632393434634266033136880721797683007320503988289912474712955792404004119455347568595696613535708249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1140940128632393434634266033136880721797683007320503988289912474712955792404004119455347568595696613535708249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G009082P08AtanP4 * (q11EdgeS005G009082P08AtanDown ^ 2)) = q11EdgeS005G009082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G009082P08AtanDown ^ 2) 4 q11EdgeS005G009082P08AtanP4 q11EdgeS005G009082P08AtanP5 q11EdgeS005G009082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_bfb1edf05edf4f12 : q11EdgeS005G009082P08AtanP6 = N3.frac (4663536994562279923353211902619111346340921926644173998223441780685932597172333244603963320664735122146270377055607246937326067601) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G009082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082P08AtanP6_exact : (q11EdgeS005G009082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G009082P08AtanP6 := by
  have hBridge1 : q11EdgeS005G009082P08AtanP6 = N3.frac (4663536994562279923353211902619111346340921926644173998223441780685932597172333244603963320664735122146270377055607246937326067601) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_bfb1edf05edf4f12
  have hBridge2 : q11EdgeS005G009082P08AtanP5 = N3.frac (1140940128632393434634266033136880721797683007320503988289912474712955792404004119455347568595696613535708249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d98939e9ea83f413
  have hBridge3 : q11EdgeS005G009082P08AtanDown = N3.frac (-63933176907) (1099511627776) := by simp only [q11EdgeS005G009082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-63933176907 : Int) * (-63933176907 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4087451109421758086649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G009082P08AtanDown * q11EdgeS005G009082P08AtanDown) = N3.frac (4087451109421758086649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G009082P08AtanDown ^ 2) = (q11EdgeS005G009082P08AtanDown * q11EdgeS005G009082P08AtanDown) := pow_two q11EdgeS005G009082P08AtanDown
  have hBridge10 : (q11EdgeS005G009082P08AtanDown ^ 2) = N3.frac (4087451109421758086649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1140940128632393434634266033136880721797683007320503988289912474712955792404004119455347568595696613535708249 : Int) * (4087451109421758086649 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (4663536994562279923353211902619111346340921926644173998223441780685932597172333244603963320664735122146270377055607246937326067601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G009082P08AtanP5 * (q11EdgeS005G009082P08AtanDown ^ 2)) = N3.frac (4663536994562279923353211902619111346340921926644173998223441780685932597172333244603963320664735122146270377055607246937326067601) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4663536994562279923353211902619111346340921926644173998223441780685932597172333244603963320664735122146270377055607246937326067601 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (4663536994562279923353211902619111346340921926644173998223441780685932597172333244603963320664735122146270377055607246937326067601 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G009082P08AtanP5 * (q11EdgeS005G009082P08AtanDown ^ 2)) = q11EdgeS005G009082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G009082P08AtanDown ^ 2) 5 q11EdgeS005G009082P08AtanP5 q11EdgeS005G009082P08AtanP6 q11EdgeS005G009082P08AtanP5_exact hBridge19
def q11EdgeS005G009082P08AtanSeries : QI := ⟨((-997790909832118359340543872554117088280751433382523102651991906702264264518150421627899966141165572929980052360814560753700077670804809701909727718238738158587 : Rat) / (5005 * 2 ^ 520)), ((-997790909816493778267065853455260880019257779081860563494220050486929320567443985238312142413966485102829872328946488598644126679919533622052795312702706445317 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS005G009082P08AtanShifted : QI := ⟨((306199626549670648634748358280483427184966628305676578215232088325693428961525784745398011567957288332069266613016634730826088914291494846587114796440859307526447949983177461 : Rat) / (477313995361328125 * 2 ^ 520)), ((306199626551160724805463340445611172802354215643176665210376491773088008612855371346923458207981888968363020335529705047399929916698534276664927749958259430698438631783736587 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS005G009082P08AtanPositive : QI := ⟨((306199626549670648634748358280483427184966628305676578215232088325693428961525784745398011567957288332069266613016634730826088914291494846587114796440859307526447949983177461 : Rat) / (477313995361328125 * 2 ^ 520)), ((306199626551160724805463340445611172802354215643176665210376491773088008612855371346923458207981888968363020335529705047399929916698534276664927749958259430698438631783736587 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS005G009082P08AtanValue : QI := ⟨((-51373904979 : Rat) / 274877906944), ((-102747809957 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_16913be70bb713c1 : q11EdgeS005G009082P08AtanSeries.lo = N3.frac (-997790909832118359340543872554117088280751433382523102651991906702264264518150421627899966141165572929980052360814560753700077670804809701909727718238738158587) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G009082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_99a6314fcfc3cd0b : q11EdgeS005G009082P08AtanSeries.hi = N3.frac (-997790909816493778267065853455260880019257779081860563494220050486929320567443985238312142413966485102829872328946488598644126679919533622052795312702706445317) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G009082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082P08AtanSeries_exact : atser q11EdgeS005G009082P08AtanRatio = q11EdgeS005G009082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G009082P08AtanRatio q11EdgeS005G009082P08AtanDown q11EdgeS005G009082P08AtanUp q11EdgeS005G009082P08AtanH0 q11EdgeS005G009082P08AtanP6 q11EdgeS005G009082P08AtanSeries
    q11EdgeS005G009082P08AtanDown_exact q11EdgeS005G009082P08AtanUp_exact q11EdgeS005G009082P08AtanH0_exact q11EdgeS005G009082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G009082P08AtanDown = N3.frac (-63933176907) (1099511627776) := by simp only [q11EdgeS005G009082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G009082P08AtanUp = N3.frac (-31966588453) (549755813888) := by simp only [q11EdgeS005G009082P08AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G009082P08AtanH0 = N3.frac (993048025266671356182898685539316738593778874774366066145664244698743169499766497626866393651452523195224193522743409940437) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b8837cca5195f3f7
  have hBridge7 : q11EdgeS005G009082P08AtanP6 = N3.frac (4663536994562279923353211902619111346340921926644173998223441780685932597172333244603963320664735122146270377055607246937326067601) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_bfb1edf05edf4f12
  have hInt8 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-63933176907 : Int) * 1 < (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge11 : q11EdgeS005G009082P08AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (-63933176907 : Int) * (993048025266671356182898685539316738593778874774366066145664244698743169499766497626866393651452523195224193522743409940437 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (-63488715076521105665870869910642899752422339210588945415668415787349283976186458187970244821371415862951789262015957955690381053888359 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G009082P08AtanDown * q11EdgeS005G009082P08AtanH0) = N3.frac (-63488715076521105665870869910642899752422339210588945415668415787349283976186458187970244821371415862951789262015957955690381053888359) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G009082P08AtanDown) = N3.frac (63933176907) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-63933176907) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (63933176907 : Int) * (4663536994562279923353211902619111346340921926644173998223441780685932597172333244603963320664735122146270377055607246937326067601 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (298154735685689339368995297216805702344745108669617253069308807079008824541296749293222490133397679400473757546549731894755301421477374090107 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G009082P08AtanDown) * q11EdgeS005G009082P08AtanP6) = N3.frac (298154735685689339368995297216805702344745108669617253069308807079008824541296749293222490133397679400473757546549731894755301421477374090107) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (298154735685689339368995297216805702344745108669617253069308807079008824541296749293222490133397679400473757546549731894755301421477374090107 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (298154735685689339368995297216805702344745108669617253069308807079008824541296749293222490133397679400473757546549731894755301421477374090107 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G009082P08AtanDown) * q11EdgeS005G009082P08AtanP6) / (13 : Rat)) = N3.frac (298154735685689339368995297216805702344745108669617253069308807079008824541296749293222490133397679400473757546549731894755301421477374090107) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt33 : ((-63488715076521105665870869910642899752422339210588945415668415787349283976186458187970244821371415862951789262015957955690381053888359 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (298154735685689339368995297216805702344745108669617253069308807079008824541296749293222490133397679400473757546549731894755301421477374090107 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-997790909832118359340543872554117088280751433382523102651991906702264264518150421627899966141165572929980052360814560753700077670804809701909727718238738158587 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G009082P08AtanDown * q11EdgeS005G009082P08AtanH0) - (((-q11EdgeS005G009082P08AtanDown) * q11EdgeS005G009082P08AtanP6) / (13 : Rat))) = N3.frac (-997790909832118359340543872554117088280751433382523102651991906702264264518150421627899966141165572929980052360814560753700077670804809701909727718238738158587) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt38 : ((-63488715076521105665870869910642899752422339210588945415668415787349283976186458187970244821371415862951789262015957955690381053888359 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (298154735685689339368995297216805702344745108669617253069308807079008824541296749293222490133397679400473757546549731894755301421477374090107 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-997790909832118129761397394573325774154372576442132297198258231096979401150368970791105069342668617148662649644601422388906766827511250740327633180660688776197 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G009082P08AtanDown * q11EdgeS005G009082P08AtanH0) + (((-q11EdgeS005G009082P08AtanDown) * q11EdgeS005G009082P08AtanP6) / (13 : Rat))) = N3.frac (-997790909832118129761397394573325774154372576442132297198258231096979401150368970791105069342668617148662649644601422388906766827511250740327633180660688776197) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-31966588453 : Int) * 1099511627776 - (-63933176907 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge44 : (q11EdgeS005G009082P08AtanUp - q11EdgeS005G009082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt48 : ((-997790909832118129761397394573325774154372576442132297198258231096979401150368970791105069342668617148662649644601422388906766827511250740327633180660688776197 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-997790909816493778267065853455260880019257779081860563494220050486929320567443985238312142413966485102829872328946488598644126679919533622052795312702706445317 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G009082P08AtanDown * q11EdgeS005G009082P08AtanH0) + (((-q11EdgeS005G009082P08AtanDown) * q11EdgeS005G009082P08AtanP6) / (13 : Rat))) + (q11EdgeS005G009082P08AtanUp - q11EdgeS005G009082P08AtanDown)) = N3.frac (-997790909816493778267065853455260880019257779081860563494220050486929320567443985238312142413966485102829872328946488598644126679919533622052795312702706445317) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G009082P08AtanSeries.lo = N3.frac (-997790909832118359340543872554117088280751433382523102651991906702264264518150421627899966141165572929980052360814560753700077670804809701909727718238738158587) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_16913be70bb713c1
  have hBridge53 : q11EdgeS005G009082P08AtanSeries.hi = N3.frac (-997790909816493778267065853455260880019257779081860563494220050486929320567443985238312142413966485102829872328946488598644126679919533622052795312702706445317) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_99a6314fcfc3cd0b
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt56 : (-997790909832118359340543872554117088280751433382523102651991906702264264518150421627899966141165572929980052360814560753700077670804809701909727718238738158587 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (-997790909832118359340543872554117088280751433382523102651991906702264264518150421627899966141165572929980052360814560753700077670804809701909727718238738158587 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G009082P08AtanDown * q11EdgeS005G009082P08AtanH0) - (((-q11EdgeS005G009082P08AtanDown) * q11EdgeS005G009082P08AtanP6) / (13 : Rat))) = q11EdgeS005G009082P08AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt60 : (-997790909816493778267065853455260880019257779081860563494220050486929320567443985238312142413966485102829872328946488598644126679919533622052795312702706445317 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (-997790909816493778267065853455260880019257779081860563494220050486929320567443985238312142413966485102829872328946488598644126679919533622052795312702706445317 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G009082P08AtanDown * q11EdgeS005G009082P08AtanH0) + (((-q11EdgeS005G009082P08AtanDown) * q11EdgeS005G009082P08AtanP6) / (13 : Rat))) + (q11EdgeS005G009082P08AtanUp - q11EdgeS005G009082P08AtanDown)) = q11EdgeS005G009082P08AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_abd9cc9de71dbeca : q11EdgeS005G009082P08AtanShifted.lo = N3.frac (306199626549670648634748358280483427184966628305676578215232088325693428961525784745398011567957288332069266613016634730826088914291494846587114796440859307526447949983177461) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G009082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3d3552eba2d82aba : q11EdgeS005G009082P08AtanShifted.hi = N3.frac (306199626551160724805463340445611172802354215643176665210376491773088008612855371346923458207981888968363020335529705047399929916698534276664927749958259430698438631783736587) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G009082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082P08AtanShifted_exact : atanS q11EdgeS005G009082P08AtanReduced = q11EdgeS005G009082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G009082P08AtanReduced q11EdgeS005G009082P08AtanRatio q11EdgeS005G009082P08AtanIndex q11EdgeS005G009082P08AtanSeries q11EdgeS005G009082P08AtanShifted
    q11EdgeS005G009082P08AtanIndex_exact q11EdgeS005G009082P08AtanRatio_exact q11EdgeS005G009082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G009082P08AtanSeries.lo = N3.frac (-997790909832118359340543872554117088280751433382523102651991906702264264518150421627899966141165572929980052360814560753700077670804809701909727718238738158587) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_16913be70bb713c1
  have hBridge9 : q11EdgeS005G009082P08AtanSeries.hi = N3.frac (-997790909816493778267065853455260880019257779081860563494220050486929320567443985238312142413966485102829872328946488598644126679919533622052795312702706445317) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_99a6314fcfc3cd0b
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (-997790909832118359340543872554117088280751433382523102651991906702264264518150421627899966141165572929980052360814560753700077670804809701909727718238738158587 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (306199626549670648634748358280483427184966628305676578215232088325693428961525784745398011567957288332069266613016634730826088914291494846587114796440859307526447949983177461 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G009082P08AtanSeries.lo) = N3.frac (306199626549670648634748358280483427184966628305676578215232088325693428961525784745398011567957288332069266613016634730826088914291494846587114796440859307526447949983177461) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (-997790909816493778267065853455260880019257779081860563494220050486929320567443985238312142413966485102829872328946488598644126679919533622052795312702706445317 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (306199626551160724805463340445611172802354215643176665210376491773088008612855371346923458207981888968363020335529705047399929916698534276664927749958259430698438631783736587 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G009082P08AtanSeries.hi) = N3.frac (306199626551160724805463340445611172802354215643176665210376491773088008612855371346923458207981888968363020335529705047399929916698534276664927749958259430698438631783736587) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G009082P08AtanShifted.lo = N3.frac (306199626549670648634748358280483427184966628305676578215232088325693428961525784745398011567957288332069266613016634730826088914291494846587114796440859307526447949983177461) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_abd9cc9de71dbeca
  have hBridge21 : q11EdgeS005G009082P08AtanShifted.hi = N3.frac (306199626551160724805463340445611172802354215643176665210376491773088008612855371346923458207981888968363020335529705047399929916698534276664927749958259430698438631783736587) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3d3552eba2d82aba
  have hInt22 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (306199626549670648634748358280483427184966628305676578215232088325693428961525784745398011567957288332069266613016634730826088914291494846587114796440859307526447949983177461 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (306199626549670648634748358280483427184966628305676578215232088325693428961525784745398011567957288332069266613016634730826088914291494846587114796440859307526447949983177461 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G009082P08AtanSeries.lo) = q11EdgeS005G009082P08AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (306199626551160724805463340445611172802354215643176665210376491773088008612855371346923458207981888968363020335529705047399929916698534276664927749958259430698438631783736587 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (306199626551160724805463340445611172802354215643176665210376491773088008612855371346923458207981888968363020335529705047399929916698534276664927749958259430698438631783736587 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G009082P08AtanSeries.hi) = q11EdgeS005G009082P08AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G009082P08AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_94335229f9f3a0af : q11EdgeS005G009082P08AtanPositive.lo = N3.frac (306199626549670648634748358280483427184966628305676578215232088325693428961525784745398011567957288332069266613016634730826088914291494846587114796440859307526447949983177461) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G009082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_69193fee9e3c2ff9 : q11EdgeS005G009082P08AtanPositive.hi = N3.frac (306199626551160724805463340445611172802354215643176665210376491773088008612855371346923458207981888968363020335529705047399929916698534276664927749958259430698438631783736587) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G009082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082P08AtanPositive_exact : atanP q11EdgeS005G009082P08AtanMagnitude = q11EdgeS005G009082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G009082P08AtanMagnitude q11EdgeS005G009082P08AtanReduced q11EdgeS005G009082P08AtanShifted q11EdgeS005G009082P08AtanPositive
    q11EdgeS005G009082P08AtanReduced_exact q11EdgeS005G009082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G009082P08AtanMagnitude = N3.frac (5202775177145470127) (27512748431250000000) := by simp only [q11EdgeS005G009082P08AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (27512748431250000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (5202775177145470127 : Int) * 1 ≤ (1 : Int) * 27512748431250000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G009082P08AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G009082P08AtanShifted.lo = N3.frac (306199626549670648634748358280483427184966628305676578215232088325693428961525784745398011567957288332069266613016634730826088914291494846587114796440859307526447949983177461) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_abd9cc9de71dbeca
  have hBridge10 : q11EdgeS005G009082P08AtanShifted.hi = N3.frac (306199626551160724805463340445611172802354215643176665210376491773088008612855371346923458207981888968363020335529705047399929916698534276664927749958259430698438631783736587) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3d3552eba2d82aba
  have hBridge11 : q11EdgeS005G009082P08AtanPositive.lo = N3.frac (306199626549670648634748358280483427184966628305676578215232088325693428961525784745398011567957288332069266613016634730826088914291494846587114796440859307526447949983177461) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_94335229f9f3a0af
  have hBridge12 : q11EdgeS005G009082P08AtanPositive.hi = N3.frac (306199626551160724805463340445611172802354215643176665210376491773088008612855371346923458207981888968363020335529705047399929916698534276664927749958259430698438631783736587) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_69193fee9e3c2ff9
  have hInt13 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt14 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt15 : (306199626549670648634748358280483427184966628305676578215232088325693428961525784745398011567957288332069266613016634730826088914291494846587114796440859307526447949983177461 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (306199626549670648634748358280483427184966628305676578215232088325693428961525784745398011567957288332069266613016634730826088914291494846587114796440859307526447949983177461 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G009082P08AtanShifted.lo = q11EdgeS005G009082P08AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt19 : (306199626551160724805463340445611172802354215643176665210376491773088008612855371346923458207981888968363020335529705047399929916698534276664927749958259430698438631783736587 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (306199626551160724805463340445611172802354215643176665210376491773088008612855371346923458207981888968363020335529705047399929916698534276664927749958259430698438631783736587 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G009082P08AtanShifted.hi = q11EdgeS005G009082P08AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G009082P08AtanValue_exact : atanI q11EdgeS005G009082P08AtanArgument = q11EdgeS005G009082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G009082P08AtanArgument q11EdgeS005G009082P08AtanMagnitude q11EdgeS005G009082P08AtanPositive q11EdgeS005G009082P08AtanValue
    q11EdgeS005G009082P08AtanMagnitude_exact q11EdgeS005G009082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G009082P08AtanArgument = N3.frac (-5202775177145470127) (27512748431250000000) := by simp only [q11EdgeS005G009082P08AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (27512748431250000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-5202775177145470127 : Int) * 1 < (0 : Int) * 27512748431250000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G009082P08AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G009082P08AtanPositive.lo = N3.frac (306199626549670648634748358280483427184966628305676578215232088325693428961525784745398011567957288332069266613016634730826088914291494846587114796440859307526447949983177461) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_94335229f9f3a0af
  have hBridge10 : q11EdgeS005G009082P08AtanPositive.hi = N3.frac (306199626551160724805463340445611172802354215643176665210376491773088008612855371346923458207981888968363020335529705047399929916698534276664927749958259430698438631783736587) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_69193fee9e3c2ff9
  have hBridge11 : (-q11EdgeS005G009082P08AtanPositive.hi) = N3.frac (-306199626551160724805463340445611172802354215643176665210376491773088008612855371346923458207981888968363020335529705047399929916698534276664927749958259430698438631783736587) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (306199626551160724805463340445611172802354215643176665210376491773088008612855371346923458207981888968363020335529705047399929916698534276664927749958259430698438631783736587) (((477313995361328125 * 2 ^ 520 : Nat) : Int)))
  have hInt12 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : (-205495619916 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) ≤ (-306199626551160724805463340445611172802354215643176665210376491773088008612855371346923458207981888968363020335529705047399929916698534276664927749958259430698438631783736587 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 843256467528497485720441171449905676371954027583763048756594187089176243891699652269726958468811368481192839622463802675149129754639002119219330211070883385821494824023359488 rfl
  have hInt14 : (-306199626551160724805463340445611172802354215643176665210376491773088008612855371346923458207981888968363020335529705047399929916698534276664927749958259430698438631783736587 : Int) * 1099511627776 < ((-205495619916 : Int)+1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 795075531723521520221160271812307699312475316460790878379793142642938721208839962449349722740303662172825945783380012864964107146576637103971597847411804614178505175976640511 rfl
  have hBridge15 : (rdn (-q11EdgeS005G009082P08AtanPositive.hi)) = N3.frac (-205495619916) 1099511627776 := root129_rdn_cert (-205495619916 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G009082P08AtanPositive.lo) = N3.frac (-306199626549670648634748358280483427184966628305676578215232088325693428961525784745398011567957288332069266613016634730826088914291494846587114796440859307526447949983177461) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (306199626549670648634748358280483427184966628305676578215232088325693428961525784745398011567957288332069266613016634730826088914291494846587114796440859307526447949983177461) (((477313995361328125 * 2 ^ 520 : Nat) : Int)))
  have hInt17 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((-205495619914 : Int)-1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) < (-306199626549670648634748358280483427184966628305676578215232088325693428961525784745398011567957288332069266613016634730826088914291494846587114796440859307526447949983177461 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 843280544249537381909256134942768542839611222112040764241487115949741565703563757409528835555366836968779415428271538992211350739294817760003236320926566342658318039215243263 rfl
  have hInt19 : (-306199626549670648634748358280483427184966628305676578215232088325693428961525784745398011567957288332069266613016634730826088914291494846587114796440859307526447949983177461 : Int) * 1099511627776 ≤ (-205495619914 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 795051455002481624032345308319444832844818121932513162894900213782373399396975857309547845653748193685239369977572276547901886161920821463187691737556121657341681960784756736 rfl
  have hBridge20 : (rup (-q11EdgeS005G009082P08AtanPositive.lo)) = N3.frac (-205495619914) 1099511627776 := root129_rup_cert (-205495619914 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G009082P08AtanValue.lo = N3.frac (-51373904979) (274877906944) := by simp only [q11EdgeS005G009082P08AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G009082P08AtanValue.hi = N3.frac (-102747809957) (549755813888) := by simp only [q11EdgeS005G009082P08AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-205495619916 : Int) * 274877906944 = (-51373904979 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G009082P08AtanPositive.hi)) = q11EdgeS005G009082P08AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-205495619914 : Int) * 549755813888 = (-102747809957 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G009082P08AtanPositive.lo)) = q11EdgeS005G009082P08AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G009082P08 : EV := ⟨⟨((-16452261097 : Rat) / 549755813888), ((-32904521921 : Rat) / 1099511627776)⟩, ⟨((165211879567 : Rat) / 1099511627776), ((82605940407 : Rat) / 549755813888)⟩, ⟨((-51373904979 : Rat) / 274877906944), ((-102747809957 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS005G009082P08AtU_exact : edge q11EdgeS005G009082P08U q11EdgeS005G009082Y = q11EdgeS005G009082P08 := by
  refine q11Edge082_exact q11EdgeS005G009082P08U q11EdgeS005G009082Y q11EdgeS005G009082P08LogArgument q11EdgeS005G009082P08AtanArgument q11EdgeS005G009082P08LogValue q11EdgeS005G009082P08AtanValue q11EdgeS005G009082P08
    q11EdgeS005G009082P08LogArgument_exact q11EdgeS005G009082P08AtanArgument_exact q11EdgeS005G009082P08LogValue_exact q11EdgeS005G009082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G009082P08U = N3.frac (-36419426240018290889) (168657192715339445000) := by simp only [q11EdgeS005G009082P08U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (-36419426240018290889 : Int) * 1 < (0 : Int) * 168657192715339445000 := by decide +kernel
  have hBridge19 : q11EdgeS005G009082P08U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (33731438543067889 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 33731438543067889 ≤ (38517847803750000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G009082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G009082P08LogValue.lo = N3.frac (165211879567) (549755813888) := by simp only [q11EdgeS005G009082P08LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G009082P08LogValue.hi = N3.frac (82605940407) (274877906944) := by simp only [q11EdgeS005G009082P08LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (165211879567 : Int) * (1099511627776 : Int) = (165211879567 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082P08LogValue.lo) = N3.frac (165211879567) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (82605940407 : Int) * (549755813888 : Int) = (82605940407 : Int) * 2 * 274877906944 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082P08LogValue.hi) = N3.frac (82605940407) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G009082P08AtanValue.lo = N3.frac (-51373904979) (274877906944) := by simp only [q11EdgeS005G009082P08AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G009082P08AtanValue.hi = N3.frac (-102747809957) (549755813888) := by simp only [q11EdgeS005G009082P08AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((82605940407 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-467149873481 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082P08LogValue.hi) - (1 : Rat)) = N3.frac (-467149873481) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (168657192715339445000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (92720272249286701288165212160000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-36419426240018290889 : Int) * (-467149873481 : Int) * (92720272249286701288165212160000 : Int) = (17013330360275156127922205014609 : Int) * 168657192715339445000 * 549755813888 := by decide +kernel
  have hBridge47 : (q11EdgeS005G009082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082P08LogValue.hi) - (1 : Rat))) = N3.frac (17013330360275156127922205014609) (92720272249286701288165212160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (33731438543067889 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (579501701558041883051032576 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (38517847803750000 : Int) * (-51373904979 : Int) * (579501701558041883051032576 : Int) = (-123675765816589771241953125 : Int) * 33731438543067889 * 274877906944 := by decide +kernel
  have hBridge52 : (q11EdgeS005G009082Y * q11EdgeS005G009082P08AtanValue.lo) = N3.frac (-123675765816589771241953125) (579501701558041883051032576) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (92720272249286701288165212160000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (579501701558041883051032576 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (92720272249286701288165212160000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((17013330360275156127922205014609 : Int) * 579501701558041883051032576 + (-123675765816589771241953125 : Int) * 92720272249286701288165212160000) * (92720272249286701288165212160000 : Int) = (-2774792170379207270790294985391 : Int) * 92720272249286701288165212160000 * 579501701558041883051032576 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G009082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS005G009082Y * q11EdgeS005G009082P08AtanValue.lo)) = N3.frac (-2774792170379207270790294985391) (92720272249286701288165212160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((165211879567 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-934299748209 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082P08LogValue.lo) - (1 : Rat)) = N3.frac (-934299748209) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (168657192715339445000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (185440544498573402576330424320000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-36419426240018290889 : Int) * (-934299748209 : Int) * (185440544498573402576330424320000 : Int) = (34026660765965336777147218767801 : Int) * 168657192715339445000 * 1099511627776 := by decide +kernel
  have hBridge67 : (q11EdgeS005G009082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082P08LogValue.lo) - (1 : Rat))) = N3.frac (34026660765965336777147218767801) (185440544498573402576330424320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (33731438543067889 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (89154107932006443546312704 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (38517847803750000 : Int) * (-102747809957 : Int) * (89154107932006443546312704 : Int) = (-19027040894674782845859375 : Int) * 33731438543067889 * 549755813888 := by decide +kernel
  have hBridge72 : (q11EdgeS005G009082Y * q11EdgeS005G009082P08AtanValue.hi) = N3.frac (-19027040894674782845859375) (89154107932006443546312704) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (185440544498573402576330424320000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (89154107932006443546312704 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (185440544498573402576330424320000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((34026660765965336777147218767801 : Int) * 89154107932006443546312704 + (-19027040894674782845859375 : Int) * 185440544498573402576330424320000) * (185440544498573402576330424320000 : Int) = (-5549584294958211542240281232199 : Int) * 185440544498573402576330424320000 * 89154107932006443546312704 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G009082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS005G009082Y * q11EdgeS005G009082P08AtanValue.hi)) = N3.frac (-5549584294958211542240281232199) (185440544498573402576330424320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (92720272249286701288165212160000 : Nat) := by decide +kernel
  have hInt79 : (-32904522194 : Int) * 92720272249286701288165212160000 ≤ (-2774792170379207270790294985391 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (-2774792170379207270790294985391 : Int) * 1099511627776 < ((-32904522194 : Int)+1) * 92720272249286701288165212160000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G009082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS005G009082Y * q11EdgeS005G009082P08AtanValue.lo))) = N3.frac (-32904522194) 1099511627776 := root129_rdn_cert (-32904522194 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (185440544498573402576330424320000 : Nat) := by decide +kernel
  have hInt83 : ((-32904521921 : Int)-1) * 185440544498573402576330424320000 < (-5549584294958211542240281232199 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (-5549584294958211542240281232199 : Int) * 1099511627776 ≤ (-32904521921 : Int) * 185440544498573402576330424320000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G009082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS005G009082Y * q11EdgeS005G009082P08AtanValue.hi))) = N3.frac (-32904521921) 1099511627776 := root129_rup_cert (-32904521921 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G009082P08.g.lo = N3.frac (-16452261097) (549755813888) := by simp only [q11EdgeS005G009082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (-32904522194 : Int) * 549755813888 = (-16452261097 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G009082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS005G009082Y * q11EdgeS005G009082P08AtanValue.lo))) = q11EdgeS005G009082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G009082P08.g.hi = N3.frac (-32904521921) (1099511627776) := by simp only [q11EdgeS005G009082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (-32904521921 : Int) * 1099511627776 = (-32904521921 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G009082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS005G009082Y * q11EdgeS005G009082P08AtanValue.hi))) = q11EdgeS005G009082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G009082P08.l.lo = N3.frac (165211879567) (1099511627776) := by simp only [q11EdgeS005G009082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (165211879567 : Int) * 1099511627776 = (165211879567 : Int) * 1099511627776 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082P08LogValue.lo) = q11EdgeS005G009082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G009082P08.l.hi = N3.frac (82605940407) (549755813888) := by simp only [q11EdgeS005G009082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (82605940407 : Int) * 549755813888 = (82605940407 : Int) * 549755813888 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082P08LogValue.hi) = q11EdgeS005G009082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G009082P08.a.lo = N3.frac (-51373904979) (274877906944) := by simp only [q11EdgeS005G009082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-51373904979 : Int) * 274877906944 = (-51373904979 : Int) * 274877906944 := by decide +kernel
  have hBridge110 : q11EdgeS005G009082P08AtanValue.lo = q11EdgeS005G009082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G009082P08.a.hi = N3.frac (-102747809957) (549755813888) := by simp only [q11EdgeS005G009082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-102747809957 : Int) * 549755813888 = (-102747809957 : Int) * 549755813888 := by decide +kernel
  have hBridge115 : q11EdgeS005G009082P08AtanValue.hi = q11EdgeS005G009082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G009082P08_exact : edge (q11EdgeS005G009082X - pinnedEdge 8) q11EdgeS005G009082Y = q11EdgeS005G009082P08 := by
  rw [q11EdgeS005G009082P08U_exact]
  exact q11EdgeS005G009082P08AtU_exact

end Li2Lean.P0.Q11Data
end
