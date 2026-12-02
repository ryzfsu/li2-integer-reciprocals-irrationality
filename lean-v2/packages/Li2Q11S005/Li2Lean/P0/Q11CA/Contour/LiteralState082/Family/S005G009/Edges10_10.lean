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

def q11EdgeS005G009082F01U : Rat := ((427387853727165182861 : Rat) / 168657192715339445000)
def q11EdgeS005G009082F01LogArgument : Rat := ((219750992499333959550251140531271568145321 : Rat) / 28445248654619148752787401572908025000000)
def q11EdgeS005G009082F01AtanArgument : Rat := ((427387853727165182861 : Rat) / 192589239018750000000)
theorem q11EdgeS005G009082F01U_exact : q11EdgeS005G009082X + frequencyEdge 1 = q11EdgeS005G009082F01U := by
  have hBridge1 : q11EdgeS005G009082X = N3.frac (174402064654156015361) (168657192715339445000) := by simp only [q11EdgeS005G009082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (168657192715339445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (168657192715339445000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((174402064654156015361 : Int) * 2 + (3 : Int) * 168657192715339445000) * (168657192715339445000 : Int) = (427387853727165182861 : Int) * 168657192715339445000 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeS005G009082X + frequencyEdge 1) = N3.frac (427387853727165182861) (168657192715339445000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G009082F01U = N3.frac (427387853727165182861) (168657192715339445000) := by simp only [q11EdgeS005G009082F01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (168657192715339445000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (168657192715339445000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (427387853727165182861 : Int) * 168657192715339445000 = (427387853727165182861 : Int) * 168657192715339445000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G009082X + frequencyEdge 1) = q11EdgeS005G009082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G009082F01LogArgument_exact : q11EdgeS005G009082F01U ^ 2 + q11EdgeS005G009082Y ^ 2 = q11EdgeS005G009082F01LogArgument := by
  have hBridge1 : q11EdgeS005G009082F01U = N3.frac (427387853727165182861) (168657192715339445000) := by simp only [q11EdgeS005G009082F01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (168657192715339445000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (168657192715339445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (28445248654619148752787401572908025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (427387853727165182861 : Int) * (427387853727165182861 : Int) * (28445248654619148752787401572908025000000 : Int) = (182660377513512742087399578031271568145321 : Int) * 168657192715339445000 * 168657192715339445000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G009082F01U * q11EdgeS005G009082F01U) = N3.frac (182660377513512742087399578031271568145321) (28445248654619148752787401572908025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082F01U ^ 2) = (q11EdgeS005G009082F01U * q11EdgeS005G009082F01U) := pow_two q11EdgeS005G009082F01U
  have hBridge8 : (q11EdgeS005G009082F01U ^ 2) = N3.frac (182660377513512742087399578031271568145321) (28445248654619148752787401572908025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((182660377513512742087399578031271568145321 : Int) * 1137809946184765950111496062916321 + (1483624599432848698514062500000000 : Int) * 28445248654619148752787401572908025000000) * (28445248654619148752787401572908025000000 : Int) = (219750992499333959550251140531271568145321 : Int) * 28445248654619148752787401572908025000000 * 1137809946184765950111496062916321 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G009082F01U ^ 2) + (q11EdgeS005G009082Y ^ 2)) = N3.frac (219750992499333959550251140531271568145321) (28445248654619148752787401572908025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G009082F01LogArgument = N3.frac (219750992499333959550251140531271568145321) (28445248654619148752787401572908025000000) := by simp only [q11EdgeS005G009082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (28445248654619148752787401572908025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (28445248654619148752787401572908025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (219750992499333959550251140531271568145321 : Int) * 28445248654619148752787401572908025000000 = (219750992499333959550251140531271568145321 : Int) * 28445248654619148752787401572908025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G009082F01U ^ 2) + (q11EdgeS005G009082Y ^ 2)) = q11EdgeS005G009082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G009082F01AtanArgument_exact : q11EdgeS005G009082F01U / q11EdgeS005G009082Y = q11EdgeS005G009082F01AtanArgument := by
  have hBridge1 : q11EdgeS005G009082F01U = N3.frac (427387853727165182861) (168657192715339445000) := by simp only [q11EdgeS005G009082F01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G009082Y = N3.frac (38517847803750000) (33731438543067889) := by simp only [q11EdgeS005G009082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (168657192715339445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (33731438543067889 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (192589239018750000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (38517847803750000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (427387853727165182861 : Int) * 33731438543067889 * (192589239018750000000 : Int) = (427387853727165182861 : Int) * 168657192715339445000 * (38517847803750000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G009082F01U / q11EdgeS005G009082Y) = N3.frac (427387853727165182861) (192589239018750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G009082F01AtanArgument = N3.frac (427387853727165182861) (192589239018750000000) := by simp only [q11EdgeS005G009082F01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (192589239018750000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (192589239018750000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (427387853727165182861 : Int) * 192589239018750000000 = (427387853727165182861 : Int) * 192589239018750000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G009082F01U / q11EdgeS005G009082Y) = q11EdgeS005G009082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G009082F01LogK : Int := 3
def q11EdgeS005G009082F01LogDown : Rat := ((1061771222331 : Rat) / 1099511627776)
def q11EdgeS005G009082F01LogUp : Rat := ((265442805583 : Rat) / 274877906944)
def q11EdgeS005G009082F01LogY : Rat := ((-37740405445 : Rat) / 2161282850107)
theorem q11EdgeS005G009082F01LogK_exact : logRed q11EdgeS005G009082F01LogArgument = q11EdgeS005G009082F01LogK := by
  have hBridge1 : q11EdgeS005G009082F01LogArgument = N3.frac (219750992499333959550251140531271568145321) (28445248654619148752787401572908025000000) := by simp only [q11EdgeS005G009082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (28445248654619148752787401572908025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (7361852647629903984660394478215294549081 : Int) * 219750992499333959550251140531271568145321 + (-56873274183448375943410947071720860386087 : Int) * 28445248654619148752787401572908025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G009082F01LogArgument.num = (219750992499333959550251140531271568145321 : Int) ∧ q11EdgeS005G009082F01LogArgument.den = (28445248654619148752787401572908025000000 : Nat) := N3.canonical hInt2 (7361852647629903984660394478215294549081) (-56873274183448375943410947071720860386087) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 219750992499333959550251140531271568145321 := by decide +kernel
  have hInt6 : (219750992499333959550251140531271568145321 : Nat) < 2 ^ (137 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 219750992499333959550251140531271568145321 = 137 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 28445248654619148752787401572908025000000 := by decide +kernel
  have hInt9 : (28445248654619148752787401572908025000000 : Nat) < 2 ^ (134 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 28445248654619148752787401572908025000000 = 134 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 3) = 8 := by decide +kernel
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (28445248654619148752787401572908025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (227561989236953190022299212583264200000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (219750992499333959550251140531271568145321 : Int) * 1 * (227561989236953190022299212583264200000000 : Int) = (219750992499333959550251140531271568145321 : Int) * 28445248654619148752787401572908025000000 * (8 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G009082F01LogArgument / pow2z (3 : Int)) = N3.frac (219750992499333959550251140531271568145321) (227561989236953190022299212583264200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (227561989236953190022299212583264200000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (219750992499333959550251140531271568145321 : Int) * 3 ≤ (4 : Int) * 227561989236953190022299212583264200000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G009082F01LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (227561989236953190022299212583264200000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 227561989236953190022299212583264200000000 ≤ (219750992499333959550251140531271568145321 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G009082F01LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (137 : Int) - 134 = 3 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G009082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G009082F01LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 219750992499333959550251140531271568145321 : Int) - (Nat.log2 28445248654619148752787401572908025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G009082F01LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS005G009082F01LogDown_exact : rdn (q11EdgeS005G009082F01LogArgument / pow2z q11EdgeS005G009082F01LogK) = q11EdgeS005G009082F01LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 3) = 8 := by decide +kernel
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G009082F01LogK = pow2z (3 : Int) := by simp only [q11EdgeS005G009082F01LogK]
  have hBridge8 : pow2z q11EdgeS005G009082F01LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G009082F01LogArgument = N3.frac (219750992499333959550251140531271568145321) (28445248654619148752787401572908025000000) := by simp only [q11EdgeS005G009082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (28445248654619148752787401572908025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (227561989236953190022299212583264200000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (219750992499333959550251140531271568145321 : Int) * 1 * (227561989236953190022299212583264200000000 : Int) = (219750992499333959550251140531271568145321 : Int) * 28445248654619148752787401572908025000000 * (8 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G009082F01LogArgument / pow2z q11EdgeS005G009082F01LogK) = N3.frac (219750992499333959550251140531271568145321) (227561989236953190022299212583264200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (227561989236953190022299212583264200000000 : Nat) := by decide +kernel
  have hInt17 : (1061771222331 : Int) * 227561989236953190022299212583264200000000 ≤ (219750992499333959550251140531271568145321 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (219750992499333959550251140531271568145321 : Int) * 1099511627776 < ((1061771222331 : Int)+1) * 227561989236953190022299212583264200000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G009082F01LogArgument / pow2z q11EdgeS005G009082F01LogK)) = N3.frac (1061771222331) 1099511627776 := root129_rdn_cert (1061771222331 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G009082F01LogDown = N3.frac (1061771222331) (1099511627776) := by simp only [q11EdgeS005G009082F01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1061771222331 : Int) * 1099511627776 = (1061771222331 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G009082F01LogArgument / pow2z q11EdgeS005G009082F01LogK)) = q11EdgeS005G009082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G009082F01LogUp_exact : rup (q11EdgeS005G009082F01LogArgument / pow2z q11EdgeS005G009082F01LogK) = q11EdgeS005G009082F01LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 3) = 8 := by decide +kernel
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G009082F01LogK = pow2z (3 : Int) := by simp only [q11EdgeS005G009082F01LogK]
  have hBridge8 : pow2z q11EdgeS005G009082F01LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G009082F01LogArgument = N3.frac (219750992499333959550251140531271568145321) (28445248654619148752787401572908025000000) := by simp only [q11EdgeS005G009082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (28445248654619148752787401572908025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (227561989236953190022299212583264200000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (219750992499333959550251140531271568145321 : Int) * 1 * (227561989236953190022299212583264200000000 : Int) = (219750992499333959550251140531271568145321 : Int) * 28445248654619148752787401572908025000000 * (8 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G009082F01LogArgument / pow2z q11EdgeS005G009082F01LogK) = N3.frac (219750992499333959550251140531271568145321) (227561989236953190022299212583264200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (227561989236953190022299212583264200000000 : Nat) := by decide +kernel
  have hInt17 : ((1061771222332 : Int)-1) * 227561989236953190022299212583264200000000 < (219750992499333959550251140531271568145321 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (219750992499333959550251140531271568145321 : Int) * 1099511627776 ≤ (1061771222332 : Int) * 227561989236953190022299212583264200000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G009082F01LogArgument / pow2z q11EdgeS005G009082F01LogK)) = N3.frac (1061771222332) 1099511627776 := root129_rup_cert (1061771222332 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G009082F01LogUp = N3.frac (265442805583) (274877906944) := by simp only [q11EdgeS005G009082F01LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1061771222332 : Int) * 274877906944 = (265442805583 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G009082F01LogArgument / pow2z q11EdgeS005G009082F01LogK)) = q11EdgeS005G009082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G009082F01LogY_exact : logCoordinate q11EdgeS005G009082F01LogDown = q11EdgeS005G009082F01LogY := by
  have hBridge1 : q11EdgeS005G009082F01LogDown = N3.frac (1061771222331) (1099511627776) := by simp only [q11EdgeS005G009082F01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1061771222331 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-37740405445 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G009082F01LogDown - (1 : Rat)) = N3.frac (-37740405445) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((1061771222331 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2161282850107 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G009082F01LogDown + (1 : Rat)) = N3.frac (2161282850107) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2161282850107 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2161282850107 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-37740405445 : Int) * 1099511627776 * (2161282850107 : Int) = (-37740405445 : Int) * 1099511627776 * (2161282850107 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G009082F01LogDown - (1 : Rat)) / (q11EdgeS005G009082F01LogDown + (1 : Rat))) = N3.frac (-37740405445) (2161282850107) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G009082F01LogDown = ((q11EdgeS005G009082F01LogDown - (1 : Rat)) / (q11EdgeS005G009082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G009082F01LogDown = N3.frac (-37740405445) (2161282850107) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G009082F01LogY = N3.frac (-37740405445) (2161282850107) := by simp only [q11EdgeS005G009082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2161282850107 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2161282850107 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-37740405445 : Int) * 2161282850107 = (-37740405445 : Int) * 2161282850107 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G009082F01LogDown = q11EdgeS005G009082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G009082F01LogH0 : Rat := ((1541322278557991041028869129141981688634166424822146481629965189067147707611731527330471225577716500215286931293167988818386332 : Rat) / 1541165604379102708000913912224957803306246801893910259418951803262643404387448253283242702125646203944083245603172412680348557)
def q11EdgeS005G009082F01LogH1 : Rat := ((109997877288913054181976556365646894165813861333280959280558120682081713711535982195628570046852258791 : Rat) / 329933256211887892081939688261296152128880126464302413007979857127675269292191969907437043672532406293)
def q11EdgeS005G009082F01LogH2 : Rat := ((70647611077223936601734740627814718970220840482608956274866866034209016091232 : Rat) / 353161117939803155293220961392357436450383555898681941189704249355522279656785)
def q11EdgeS005G009082F01LogH3 : Rat := ((2160651062962860103167780889224519883348685733763199 : Rat) / 15120970423714157546741277127736853652063501426763493)
def q11EdgeS005G009082F01LogH4 : Rat := ((51395398183661384199858164 : Rat) / 462443212258497065961233451)
def q11EdgeS005G009082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G009082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G009082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G009082F01LogP1 : Rat := ((1424338203152985648025 : Rat) / 4671143558166637029911449)
def q11EdgeS005G009082F01LogP2 : Rat := ((2028739316961075815008842606651629186400625 : Rat) / 21819582141001670341618004513328793148720781279601)
def q11EdgeS005G009082F01LogP3 : Rat := ((2889610913386154146375541364728300169664047917080378132890015625 : Rat) / 101922400559827750445374014831849188008768703001062609289957936321940051849)
def q11EdgeS005G009082F01LogP4 : Rat := ((4115783216183692440054030489735077547597037003432930613500253166626640481443000390625 : Rat) / 476094164807919036193275163436213783735757758245746627717142650977886391475024487600919254938719201)
def q11EdgeS005G009082F01LogP5 : Rat := ((5862267270706296770429523866035429620695239602786925708596729174929245719463512920593365948735093759765625 : Rat) / 2223904191023236230881549656890271000441914577047489551831099283207277639808727638215357434524741997033309156714534506032249)
def q11EdgeS005G009082F01LogP6 : Rat := ((8349851230760364040083042472366641926511662674619304737342168310223597426428076357301819428642670026004291261568752812744140625 : Rat) / 10388175735877976137394287147323296821729386121503154425380914370973125724794576407082069996376074393240211530526809323188670085383444312536808318801)
theorem q11EdgeS005G009082F01LogH6_exact : hsum (q11EdgeS005G009082F01LogY ^ 2) 6 0 = q11EdgeS005G009082F01LogH6 := by
  have hBridge1 : q11EdgeS005G009082F01LogY = N3.frac (-37740405445) (2161282850107) := by simp only [q11EdgeS005G009082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2161282850107 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2161282850107 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4671143558166637029911449 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-37740405445 : Int) * (-37740405445 : Int) * (4671143558166637029911449 : Int) = (1424338203152985648025 : Int) * 2161282850107 * 2161282850107 := by decide +kernel
  have hBridge6 : (q11EdgeS005G009082F01LogY * q11EdgeS005G009082F01LogY) = N3.frac (1424338203152985648025) (4671143558166637029911449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082F01LogY ^ 2) = (q11EdgeS005G009082F01LogY * q11EdgeS005G009082F01LogY) := pow_two q11EdgeS005G009082F01LogY
  have hBridge8 : (q11EdgeS005G009082F01LogY ^ 2) = N3.frac (1424338203152985648025) (4671143558166637029911449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G009082F01LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G009082F01LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G009082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G009082F01LogH5_exact : hsum (q11EdgeS005G009082F01LogY ^ 2) 5 1 = q11EdgeS005G009082F01LogH5 := by
  have hBridge1 : q11EdgeS005G009082F01LogY = N3.frac (-37740405445) (2161282850107) := by simp only [q11EdgeS005G009082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2161282850107 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2161282850107 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4671143558166637029911449 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-37740405445 : Int) * (-37740405445 : Int) * (4671143558166637029911449 : Int) = (1424338203152985648025 : Int) * 2161282850107 * 2161282850107 := by decide +kernel
  have hBridge6 : (q11EdgeS005G009082F01LogY * q11EdgeS005G009082F01LogY) = N3.frac (1424338203152985648025) (4671143558166637029911449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082F01LogY ^ 2) = (q11EdgeS005G009082F01LogY * q11EdgeS005G009082F01LogY) := pow_two q11EdgeS005G009082F01LogY
  have hBridge8 : (q11EdgeS005G009082F01LogY ^ 2) = N3.frac (1424338203152985648025) (4671143558166637029911449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G009082F01LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G009082F01LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G009082F01LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G009082F01LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4671143558166637029911449 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1424338203152985648025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4671143558166637029911449 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G009082F01LogY ^ 2) * q11EdgeS005G009082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G009082F01LogY ^ 2) * q11EdgeS005G009082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G009082F01LogY ^ 2) * q11EdgeS005G009082F01LogH6)) = q11EdgeS005G009082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G009082F01LogY ^ 2) 5 0 q11EdgeS005G009082F01LogH6 q11EdgeS005G009082F01LogH5 q11EdgeS005G009082F01LogH6_exact hBridge32
theorem q11EdgeS005G009082F01LogH4_exact : hsum (q11EdgeS005G009082F01LogY ^ 2) 4 2 = q11EdgeS005G009082F01LogH4 := by
  have hBridge1 : q11EdgeS005G009082F01LogY = N3.frac (-37740405445) (2161282850107) := by simp only [q11EdgeS005G009082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2161282850107 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2161282850107 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4671143558166637029911449 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-37740405445 : Int) * (-37740405445 : Int) * (4671143558166637029911449 : Int) = (1424338203152985648025 : Int) * 2161282850107 * 2161282850107 := by decide +kernel
  have hBridge6 : (q11EdgeS005G009082F01LogY * q11EdgeS005G009082F01LogY) = N3.frac (1424338203152985648025) (4671143558166637029911449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082F01LogY ^ 2) = (q11EdgeS005G009082F01LogY * q11EdgeS005G009082F01LogY) := pow_two q11EdgeS005G009082F01LogY
  have hBridge8 : (q11EdgeS005G009082F01LogY ^ 2) = N3.frac (1424338203152985648025) (4671143558166637029911449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G009082F01LogH4 = N3.frac (51395398183661384199858164) (462443212258497065961233451) := by simp only [q11EdgeS005G009082F01LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G009082F01LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G009082F01LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4671143558166637029911449 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (51382579139833007329025939 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1424338203152985648025 : Int) * (1 : Int) * (51382579139833007329025939 : Int) = (1424338203152985648025 : Int) * 4671143558166637029911449 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G009082F01LogY ^ 2) * q11EdgeS005G009082F01LogH5) = N3.frac (1424338203152985648025) (51382579139833007329025939) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (51382579139833007329025939 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (462443212258497065961233451 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 51382579139833007329025939 + (1424338203152985648025 : Int) * 9) * (462443212258497065961233451 : Int) = (51395398183661384199858164 : Int) * 9 * 51382579139833007329025939 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G009082F01LogY ^ 2) * q11EdgeS005G009082F01LogH5)) = N3.frac (51395398183661384199858164) (462443212258497065961233451) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (462443212258497065961233451 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (462443212258497065961233451 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (51395398183661384199858164 : Int) * 462443212258497065961233451 = (51395398183661384199858164 : Int) * 462443212258497065961233451 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G009082F01LogY ^ 2) * q11EdgeS005G009082F01LogH5)) = q11EdgeS005G009082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G009082F01LogY ^ 2) 4 1 q11EdgeS005G009082F01LogH5 q11EdgeS005G009082F01LogH4 q11EdgeS005G009082F01LogH5_exact hBridge32
theorem q11EdgeS005G009082F01LogH3_exact : hsum (q11EdgeS005G009082F01LogY ^ 2) 3 3 = q11EdgeS005G009082F01LogH3 := by
  have hBridge1 : q11EdgeS005G009082F01LogY = N3.frac (-37740405445) (2161282850107) := by simp only [q11EdgeS005G009082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2161282850107 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2161282850107 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4671143558166637029911449 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-37740405445 : Int) * (-37740405445 : Int) * (4671143558166637029911449 : Int) = (1424338203152985648025 : Int) * 2161282850107 * 2161282850107 := by decide +kernel
  have hBridge6 : (q11EdgeS005G009082F01LogY * q11EdgeS005G009082F01LogY) = N3.frac (1424338203152985648025) (4671143558166637029911449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082F01LogY ^ 2) = (q11EdgeS005G009082F01LogY * q11EdgeS005G009082F01LogY) := pow_two q11EdgeS005G009082F01LogY
  have hBridge8 : (q11EdgeS005G009082F01LogY ^ 2) = N3.frac (1424338203152985648025) (4671143558166637029911449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G009082F01LogH3 = N3.frac (2160651062962860103167780889224519883348685733763199) (15120970423714157546741277127736853652063501426763493) := by simp only [q11EdgeS005G009082F01LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G009082F01LogH4 = N3.frac (51395398183661384199858164) (462443212258497065961233451) := by simp only [q11EdgeS005G009082F01LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4671143558166637029911449 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (462443212258497065961233451 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2160138631959165363820182446819550521723357346680499 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1424338203152985648025 : Int) * (51395398183661384199858164 : Int) * (2160138631959165363820182446819550521723357346680499 : Int) = (73204429099248478228348914995623089332626726100 : Int) * 4671143558166637029911449 * 462443212258497065961233451 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G009082F01LogY ^ 2) * q11EdgeS005G009082F01LogH4) = N3.frac (73204429099248478228348914995623089332626726100) (2160138631959165363820182446819550521723357346680499) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2160138631959165363820182446819550521723357346680499 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (15120970423714157546741277127736853652063501426763493 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 2160138631959165363820182446819550521723357346680499 + (73204429099248478228348914995623089332626726100 : Int) * 7) * (15120970423714157546741277127736853652063501426763493 : Int) = (2160651062962860103167780889224519883348685733763199 : Int) * 7 * 2160138631959165363820182446819550521723357346680499 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G009082F01LogY ^ 2) * q11EdgeS005G009082F01LogH4)) = N3.frac (2160651062962860103167780889224519883348685733763199) (15120970423714157546741277127736853652063501426763493) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (15120970423714157546741277127736853652063501426763493 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (15120970423714157546741277127736853652063501426763493 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2160651062962860103167780889224519883348685733763199 : Int) * 15120970423714157546741277127736853652063501426763493 = (2160651062962860103167780889224519883348685733763199 : Int) * 15120970423714157546741277127736853652063501426763493 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G009082F01LogY ^ 2) * q11EdgeS005G009082F01LogH4)) = q11EdgeS005G009082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G009082F01LogY ^ 2) 3 2 q11EdgeS005G009082F01LogH4 q11EdgeS005G009082F01LogH3 q11EdgeS005G009082F01LogH4_exact hBridge32
theorem q11EdgeS005G009082F01LogH2_exact : hsum (q11EdgeS005G009082F01LogY ^ 2) 2 4 = q11EdgeS005G009082F01LogH2 := by
  have hBridge1 : q11EdgeS005G009082F01LogY = N3.frac (-37740405445) (2161282850107) := by simp only [q11EdgeS005G009082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2161282850107 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2161282850107 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4671143558166637029911449 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-37740405445 : Int) * (-37740405445 : Int) * (4671143558166637029911449 : Int) = (1424338203152985648025 : Int) * 2161282850107 * 2161282850107 := by decide +kernel
  have hBridge6 : (q11EdgeS005G009082F01LogY * q11EdgeS005G009082F01LogY) = N3.frac (1424338203152985648025) (4671143558166637029911449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082F01LogY ^ 2) = (q11EdgeS005G009082F01LogY * q11EdgeS005G009082F01LogY) := pow_two q11EdgeS005G009082F01LogY
  have hBridge8 : (q11EdgeS005G009082F01LogY ^ 2) = N3.frac (1424338203152985648025) (4671143558166637029911449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G009082F01LogH2 = N3.frac (70647611077223936601734740627814718970220840482608956274866866034209016091232) (353161117939803155293220961392357436450383555898681941189704249355522279656785) := by simp only [q11EdgeS005G009082F01LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G009082F01LogH3 = N3.frac (2160651062962860103167780889224519883348685733763199) (15120970423714157546741277127736853652063501426763493) := by simp only [q11EdgeS005G009082F01LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4671143558166637029911449 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (15120970423714157546741277127736853652063501426763493 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (70632223587960631058644192278471487290076711179736388237940849871104455931357 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1424338203152985648025 : Int) * (2160651062962860103167780889224519883348685733763199 : Int) * (70632223587960631058644192278471487290076711179736388237940849871104455931357 : Int) = (3077497852661108618109669868646336028825860574513607385203232620912031975 : Int) * 4671143558166637029911449 * 15120970423714157546741277127736853652063501426763493 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G009082F01LogY ^ 2) * q11EdgeS005G009082F01LogH3) = N3.frac (3077497852661108618109669868646336028825860574513607385203232620912031975) (70632223587960631058644192278471487290076711179736388237940849871104455931357) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (70632223587960631058644192278471487290076711179736388237940849871104455931357 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (353161117939803155293220961392357436450383555898681941189704249355522279656785 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 70632223587960631058644192278471487290076711179736388237940849871104455931357 + (3077497852661108618109669868646336028825860574513607385203232620912031975 : Int) * 5) * (353161117939803155293220961392357436450383555898681941189704249355522279656785 : Int) = (70647611077223936601734740627814718970220840482608956274866866034209016091232 : Int) * 5 * 70632223587960631058644192278471487290076711179736388237940849871104455931357 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G009082F01LogY ^ 2) * q11EdgeS005G009082F01LogH3)) = N3.frac (70647611077223936601734740627814718970220840482608956274866866034209016091232) (353161117939803155293220961392357436450383555898681941189704249355522279656785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (353161117939803155293220961392357436450383555898681941189704249355522279656785 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (353161117939803155293220961392357436450383555898681941189704249355522279656785 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (70647611077223936601734740627814718970220840482608956274866866034209016091232 : Int) * 353161117939803155293220961392357436450383555898681941189704249355522279656785 = (70647611077223936601734740627814718970220840482608956274866866034209016091232 : Int) * 353161117939803155293220961392357436450383555898681941189704249355522279656785 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G009082F01LogY ^ 2) * q11EdgeS005G009082F01LogH3)) = q11EdgeS005G009082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G009082F01LogY ^ 2) 2 3 q11EdgeS005G009082F01LogH3 q11EdgeS005G009082F01LogH2 q11EdgeS005G009082F01LogH3_exact hBridge32
theorem q11EdgeS005G009082F01LogH1_exact : hsum (q11EdgeS005G009082F01LogY ^ 2) 1 5 = q11EdgeS005G009082F01LogH1 := by
  have hBridge1 : q11EdgeS005G009082F01LogY = N3.frac (-37740405445) (2161282850107) := by simp only [q11EdgeS005G009082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2161282850107 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2161282850107 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4671143558166637029911449 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-37740405445 : Int) * (-37740405445 : Int) * (4671143558166637029911449 : Int) = (1424338203152985648025 : Int) * 2161282850107 * 2161282850107 := by decide +kernel
  have hBridge6 : (q11EdgeS005G009082F01LogY * q11EdgeS005G009082F01LogY) = N3.frac (1424338203152985648025) (4671143558166637029911449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082F01LogY ^ 2) = (q11EdgeS005G009082F01LogY * q11EdgeS005G009082F01LogY) := pow_two q11EdgeS005G009082F01LogY
  have hBridge8 : (q11EdgeS005G009082F01LogY ^ 2) = N3.frac (1424338203152985648025) (4671143558166637029911449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G009082F01LogH1 = N3.frac (109997877288913054181976556365646894165813861333280959280558120682081713711535982195628570046852258791) (329933256211887892081939688261296152128880126464302413007979857127675269292191969907437043672532406293) := by simp only [q11EdgeS005G009082F01LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G009082F01LogH2 = N3.frac (70647611077223936601734740627814718970220840482608956274866866034209016091232) (353161117939803155293220961392357436450383555898681941189704249355522279656785) := by simp only [q11EdgeS005G009082F01LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4671143558166637029911449 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (353161117939803155293220961392357436450383555898681941189704249355522279656785 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (329933256211887892081939688261296152128880126464302413007979857127675269292191969907437043672532406293 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1424338203152985648025 : Int) * (70647611077223936601734740627814718970220840482608956274866866034209016091232 : Int) * (329933256211887892081939688261296152128880126464302413007979857127675269292191969907437043672532406293 : Int) = (20125218283756821329993611881510122853819178513488277898168306189957280805325559816222156008123360 : Int) * 4671143558166637029911449 * 353161117939803155293220961392357436450383555898681941189704249355522279656785 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G009082F01LogY ^ 2) * q11EdgeS005G009082F01LogH2) = N3.frac (20125218283756821329993611881510122853819178513488277898168306189957280805325559816222156008123360) (329933256211887892081939688261296152128880126464302413007979857127675269292191969907437043672532406293) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (329933256211887892081939688261296152128880126464302413007979857127675269292191969907437043672532406293 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (329933256211887892081939688261296152128880126464302413007979857127675269292191969907437043672532406293 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 329933256211887892081939688261296152128880126464302413007979857127675269292191969907437043672532406293 + (20125218283756821329993611881510122853819178513488277898168306189957280805325559816222156008123360 : Int) * 3) * (329933256211887892081939688261296152128880126464302413007979857127675269292191969907437043672532406293 : Int) = (109997877288913054181976556365646894165813861333280959280558120682081713711535982195628570046852258791 : Int) * 3 * 329933256211887892081939688261296152128880126464302413007979857127675269292191969907437043672532406293 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G009082F01LogY ^ 2) * q11EdgeS005G009082F01LogH2)) = N3.frac (109997877288913054181976556365646894165813861333280959280558120682081713711535982195628570046852258791) (329933256211887892081939688261296152128880126464302413007979857127675269292191969907437043672532406293) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (329933256211887892081939688261296152128880126464302413007979857127675269292191969907437043672532406293 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (329933256211887892081939688261296152128880126464302413007979857127675269292191969907437043672532406293 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (109997877288913054181976556365646894165813861333280959280558120682081713711535982195628570046852258791 : Int) * 329933256211887892081939688261296152128880126464302413007979857127675269292191969907437043672532406293 = (109997877288913054181976556365646894165813861333280959280558120682081713711535982195628570046852258791 : Int) * 329933256211887892081939688261296152128880126464302413007979857127675269292191969907437043672532406293 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G009082F01LogY ^ 2) * q11EdgeS005G009082F01LogH2)) = q11EdgeS005G009082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G009082F01LogY ^ 2) 1 4 q11EdgeS005G009082F01LogH2 q11EdgeS005G009082F01LogH1 q11EdgeS005G009082F01LogH2_exact hBridge32
theorem q11EdgeS005G009082F01LogH0_exact : hsum (q11EdgeS005G009082F01LogY ^ 2) 0 6 = q11EdgeS005G009082F01LogH0 := by
  have hBridge1 : q11EdgeS005G009082F01LogY = N3.frac (-37740405445) (2161282850107) := by simp only [q11EdgeS005G009082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2161282850107 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2161282850107 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4671143558166637029911449 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-37740405445 : Int) * (-37740405445 : Int) * (4671143558166637029911449 : Int) = (1424338203152985648025 : Int) * 2161282850107 * 2161282850107 := by decide +kernel
  have hBridge6 : (q11EdgeS005G009082F01LogY * q11EdgeS005G009082F01LogY) = N3.frac (1424338203152985648025) (4671143558166637029911449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082F01LogY ^ 2) = (q11EdgeS005G009082F01LogY * q11EdgeS005G009082F01LogY) := pow_two q11EdgeS005G009082F01LogY
  have hBridge8 : (q11EdgeS005G009082F01LogY ^ 2) = N3.frac (1424338203152985648025) (4671143558166637029911449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G009082F01LogH0 = N3.frac (1541322278557991041028869129141981688634166424822146481629965189067147707611731527330471225577716500215286931293167988818386332) (1541165604379102708000913912224957803306246801893910259418951803262643404387448253283242702125646203944083245603172412680348557) := by simp only [q11EdgeS005G009082F01LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G009082F01LogH1 = N3.frac (109997877288913054181976556365646894165813861333280959280558120682081713711535982195628570046852258791) (329933256211887892081939688261296152128880126464302413007979857127675269292191969907437043672532406293) := by simp only [q11EdgeS005G009082F01LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4671143558166637029911449 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (329933256211887892081939688261296152128880126464302413007979857127675269292191969907437043672532406293 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1541165604379102708000913912224957803306246801893910259418951803262643404387448253283242702125646203944083245603172412680348557 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1424338203152985648025 : Int) * (109997877288913054181976556365646894165813861333280959280558120682081713711535982195628570046852258791 : Int) * (1541165604379102708000913912224957803306246801893910259418951803262643404387448253283242702125646203944083245603172412680348557 : Int) = (156674178888333027955216917023885327919622928236222211013385804504303224283274047228523452070296271203685689995576138037775 : Int) * 4671143558166637029911449 * 329933256211887892081939688261296152128880126464302413007979857127675269292191969907437043672532406293 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G009082F01LogY ^ 2) * q11EdgeS005G009082F01LogH1) = N3.frac (156674178888333027955216917023885327919622928236222211013385804504303224283274047228523452070296271203685689995576138037775) (1541165604379102708000913912224957803306246801893910259418951803262643404387448253283242702125646203944083245603172412680348557) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1541165604379102708000913912224957803306246801893910259418951803262643404387448253283242702125646203944083245603172412680348557 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1541165604379102708000913912224957803306246801893910259418951803262643404387448253283242702125646203944083245603172412680348557 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1541165604379102708000913912224957803306246801893910259418951803262643404387448253283242702125646203944083245603172412680348557 + (156674178888333027955216917023885327919622928236222211013385804504303224283274047228523452070296271203685689995576138037775 : Int) * 1) * (1541165604379102708000913912224957803306246801893910259418951803262643404387448253283242702125646203944083245603172412680348557 : Int) = (1541322278557991041028869129141981688634166424822146481629965189067147707611731527330471225577716500215286931293167988818386332 : Int) * 1 * 1541165604379102708000913912224957803306246801893910259418951803262643404387448253283242702125646203944083245603172412680348557 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G009082F01LogY ^ 2) * q11EdgeS005G009082F01LogH1)) = N3.frac (1541322278557991041028869129141981688634166424822146481629965189067147707611731527330471225577716500215286931293167988818386332) (1541165604379102708000913912224957803306246801893910259418951803262643404387448253283242702125646203944083245603172412680348557) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1541165604379102708000913912224957803306246801893910259418951803262643404387448253283242702125646203944083245603172412680348557 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1541165604379102708000913912224957803306246801893910259418951803262643404387448253283242702125646203944083245603172412680348557 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1541322278557991041028869129141981688634166424822146481629965189067147707611731527330471225577716500215286931293167988818386332 : Int) * 1541165604379102708000913912224957803306246801893910259418951803262643404387448253283242702125646203944083245603172412680348557 = (1541322278557991041028869129141981688634166424822146481629965189067147707611731527330471225577716500215286931293167988818386332 : Int) * 1541165604379102708000913912224957803306246801893910259418951803262643404387448253283242702125646203944083245603172412680348557 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G009082F01LogY ^ 2) * q11EdgeS005G009082F01LogH1)) = q11EdgeS005G009082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G009082F01LogY ^ 2) 0 5 q11EdgeS005G009082F01LogH1 q11EdgeS005G009082F01LogH0 q11EdgeS005G009082F01LogH1_exact hBridge32
theorem q11EdgeS005G009082F01LogP0_exact : (q11EdgeS005G009082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G009082F01LogP0 := by
  have hBridge1 : q11EdgeS005G009082F01LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G009082F01LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G009082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G009082F01LogP1_exact : (q11EdgeS005G009082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G009082F01LogP1 := by
  have hBridge1 : q11EdgeS005G009082F01LogP1 = N3.frac (1424338203152985648025) (4671143558166637029911449) := by simp only [q11EdgeS005G009082F01LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G009082F01LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G009082F01LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G009082F01LogY = N3.frac (-37740405445) (2161282850107) := by simp only [q11EdgeS005G009082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2161282850107 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2161282850107 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4671143558166637029911449 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-37740405445 : Int) * (-37740405445 : Int) * (4671143558166637029911449 : Int) = (1424338203152985648025 : Int) * 2161282850107 * 2161282850107 := by decide +kernel
  have hBridge8 : (q11EdgeS005G009082F01LogY * q11EdgeS005G009082F01LogY) = N3.frac (1424338203152985648025) (4671143558166637029911449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G009082F01LogY ^ 2) = (q11EdgeS005G009082F01LogY * q11EdgeS005G009082F01LogY) := pow_two q11EdgeS005G009082F01LogY
  have hBridge10 : (q11EdgeS005G009082F01LogY ^ 2) = N3.frac (1424338203152985648025) (4671143558166637029911449) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4671143558166637029911449 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4671143558166637029911449 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (1424338203152985648025 : Int) * (4671143558166637029911449 : Int) = (1424338203152985648025 : Int) * 1 * 4671143558166637029911449 := by decide +kernel
  have hBridge15 : (q11EdgeS005G009082F01LogP0 * (q11EdgeS005G009082F01LogY ^ 2)) = N3.frac (1424338203152985648025) (4671143558166637029911449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4671143558166637029911449 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4671143558166637029911449 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1424338203152985648025 : Int) * 4671143558166637029911449 = (1424338203152985648025 : Int) * 4671143558166637029911449 := by decide +kernel
  have hBridge19 : (q11EdgeS005G009082F01LogP0 * (q11EdgeS005G009082F01LogY ^ 2)) = q11EdgeS005G009082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G009082F01LogY ^ 2) 0 q11EdgeS005G009082F01LogP0 q11EdgeS005G009082F01LogP1 q11EdgeS005G009082F01LogP0_exact hBridge19
theorem q11EdgeS005G009082F01LogP2_exact : (q11EdgeS005G009082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G009082F01LogP2 := by
  have hBridge1 : q11EdgeS005G009082F01LogP2 = N3.frac (2028739316961075815008842606651629186400625) (21819582141001670341618004513328793148720781279601) := by simp only [q11EdgeS005G009082F01LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G009082F01LogP1 = N3.frac (1424338203152985648025) (4671143558166637029911449) := by simp only [q11EdgeS005G009082F01LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G009082F01LogY = N3.frac (-37740405445) (2161282850107) := by simp only [q11EdgeS005G009082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2161282850107 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2161282850107 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4671143558166637029911449 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-37740405445 : Int) * (-37740405445 : Int) * (4671143558166637029911449 : Int) = (1424338203152985648025 : Int) * 2161282850107 * 2161282850107 := by decide +kernel
  have hBridge8 : (q11EdgeS005G009082F01LogY * q11EdgeS005G009082F01LogY) = N3.frac (1424338203152985648025) (4671143558166637029911449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G009082F01LogY ^ 2) = (q11EdgeS005G009082F01LogY * q11EdgeS005G009082F01LogY) := pow_two q11EdgeS005G009082F01LogY
  have hBridge10 : (q11EdgeS005G009082F01LogY ^ 2) = N3.frac (1424338203152985648025) (4671143558166637029911449) := hBridge9.trans hBridge8
  have hInt11 : (4671143558166637029911449 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4671143558166637029911449 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (21819582141001670341618004513328793148720781279601 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1424338203152985648025 : Int) * (1424338203152985648025 : Int) * (21819582141001670341618004513328793148720781279601 : Int) = (2028739316961075815008842606651629186400625 : Int) * 4671143558166637029911449 * 4671143558166637029911449 := by decide +kernel
  have hBridge15 : (q11EdgeS005G009082F01LogP1 * (q11EdgeS005G009082F01LogY ^ 2)) = N3.frac (2028739316961075815008842606651629186400625) (21819582141001670341618004513328793148720781279601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (21819582141001670341618004513328793148720781279601 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (21819582141001670341618004513328793148720781279601 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2028739316961075815008842606651629186400625 : Int) * 21819582141001670341618004513328793148720781279601 = (2028739316961075815008842606651629186400625 : Int) * 21819582141001670341618004513328793148720781279601 := by decide +kernel
  have hBridge19 : (q11EdgeS005G009082F01LogP1 * (q11EdgeS005G009082F01LogY ^ 2)) = q11EdgeS005G009082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G009082F01LogY ^ 2) 1 q11EdgeS005G009082F01LogP1 q11EdgeS005G009082F01LogP2 q11EdgeS005G009082F01LogP1_exact hBridge19
theorem q11EdgeS005G009082F01LogP3_exact : (q11EdgeS005G009082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G009082F01LogP3 := by
  have hBridge1 : q11EdgeS005G009082F01LogP3 = N3.frac (2889610913386154146375541364728300169664047917080378132890015625) (101922400559827750445374014831849188008768703001062609289957936321940051849) := by simp only [q11EdgeS005G009082F01LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G009082F01LogP2 = N3.frac (2028739316961075815008842606651629186400625) (21819582141001670341618004513328793148720781279601) := by simp only [q11EdgeS005G009082F01LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G009082F01LogY = N3.frac (-37740405445) (2161282850107) := by simp only [q11EdgeS005G009082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2161282850107 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2161282850107 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4671143558166637029911449 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-37740405445 : Int) * (-37740405445 : Int) * (4671143558166637029911449 : Int) = (1424338203152985648025 : Int) * 2161282850107 * 2161282850107 := by decide +kernel
  have hBridge8 : (q11EdgeS005G009082F01LogY * q11EdgeS005G009082F01LogY) = N3.frac (1424338203152985648025) (4671143558166637029911449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G009082F01LogY ^ 2) = (q11EdgeS005G009082F01LogY * q11EdgeS005G009082F01LogY) := pow_two q11EdgeS005G009082F01LogY
  have hBridge10 : (q11EdgeS005G009082F01LogY ^ 2) = N3.frac (1424338203152985648025) (4671143558166637029911449) := hBridge9.trans hBridge8
  have hInt11 : (21819582141001670341618004513328793148720781279601 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4671143558166637029911449 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (101922400559827750445374014831849188008768703001062609289957936321940051849 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2028739316961075815008842606651629186400625 : Int) * (1424338203152985648025 : Int) * (101922400559827750445374014831849188008768703001062609289957936321940051849 : Int) = (2889610913386154146375541364728300169664047917080378132890015625 : Int) * 21819582141001670341618004513328793148720781279601 * 4671143558166637029911449 := by decide +kernel
  have hBridge15 : (q11EdgeS005G009082F01LogP2 * (q11EdgeS005G009082F01LogY ^ 2)) = N3.frac (2889610913386154146375541364728300169664047917080378132890015625) (101922400559827750445374014831849188008768703001062609289957936321940051849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (101922400559827750445374014831849188008768703001062609289957936321940051849 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (101922400559827750445374014831849188008768703001062609289957936321940051849 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2889610913386154146375541364728300169664047917080378132890015625 : Int) * 101922400559827750445374014831849188008768703001062609289957936321940051849 = (2889610913386154146375541364728300169664047917080378132890015625 : Int) * 101922400559827750445374014831849188008768703001062609289957936321940051849 := by decide +kernel
  have hBridge19 : (q11EdgeS005G009082F01LogP2 * (q11EdgeS005G009082F01LogY ^ 2)) = q11EdgeS005G009082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G009082F01LogY ^ 2) 2 q11EdgeS005G009082F01LogP2 q11EdgeS005G009082F01LogP3 q11EdgeS005G009082F01LogP2_exact hBridge19
theorem q11EdgeS005G009082F01LogP4_exact : (q11EdgeS005G009082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G009082F01LogP4 := by
  have hBridge1 : q11EdgeS005G009082F01LogP4 = N3.frac (4115783216183692440054030489735077547597037003432930613500253166626640481443000390625) (476094164807919036193275163436213783735757758245746627717142650977886391475024487600919254938719201) := by simp only [q11EdgeS005G009082F01LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G009082F01LogP3 = N3.frac (2889610913386154146375541364728300169664047917080378132890015625) (101922400559827750445374014831849188008768703001062609289957936321940051849) := by simp only [q11EdgeS005G009082F01LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G009082F01LogY = N3.frac (-37740405445) (2161282850107) := by simp only [q11EdgeS005G009082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2161282850107 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2161282850107 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4671143558166637029911449 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-37740405445 : Int) * (-37740405445 : Int) * (4671143558166637029911449 : Int) = (1424338203152985648025 : Int) * 2161282850107 * 2161282850107 := by decide +kernel
  have hBridge8 : (q11EdgeS005G009082F01LogY * q11EdgeS005G009082F01LogY) = N3.frac (1424338203152985648025) (4671143558166637029911449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G009082F01LogY ^ 2) = (q11EdgeS005G009082F01LogY * q11EdgeS005G009082F01LogY) := pow_two q11EdgeS005G009082F01LogY
  have hBridge10 : (q11EdgeS005G009082F01LogY ^ 2) = N3.frac (1424338203152985648025) (4671143558166637029911449) := hBridge9.trans hBridge8
  have hInt11 : (101922400559827750445374014831849188008768703001062609289957936321940051849 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4671143558166637029911449 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (476094164807919036193275163436213783735757758245746627717142650977886391475024487600919254938719201 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2889610913386154146375541364728300169664047917080378132890015625 : Int) * (1424338203152985648025 : Int) * (476094164807919036193275163436213783735757758245746627717142650977886391475024487600919254938719201 : Int) = (4115783216183692440054030489735077547597037003432930613500253166626640481443000390625 : Int) * 101922400559827750445374014831849188008768703001062609289957936321940051849 * 4671143558166637029911449 := by decide +kernel
  have hBridge15 : (q11EdgeS005G009082F01LogP3 * (q11EdgeS005G009082F01LogY ^ 2)) = N3.frac (4115783216183692440054030489735077547597037003432930613500253166626640481443000390625) (476094164807919036193275163436213783735757758245746627717142650977886391475024487600919254938719201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (476094164807919036193275163436213783735757758245746627717142650977886391475024487600919254938719201 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (476094164807919036193275163436213783735757758245746627717142650977886391475024487600919254938719201 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (4115783216183692440054030489735077547597037003432930613500253166626640481443000390625 : Int) * 476094164807919036193275163436213783735757758245746627717142650977886391475024487600919254938719201 = (4115783216183692440054030489735077547597037003432930613500253166626640481443000390625 : Int) * 476094164807919036193275163436213783735757758245746627717142650977886391475024487600919254938719201 := by decide +kernel
  have hBridge19 : (q11EdgeS005G009082F01LogP3 * (q11EdgeS005G009082F01LogY ^ 2)) = q11EdgeS005G009082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G009082F01LogY ^ 2) 3 q11EdgeS005G009082F01LogP3 q11EdgeS005G009082F01LogP4 q11EdgeS005G009082F01LogP3_exact hBridge19
theorem q11EdgeS005G009082F01LogP5_exact : (q11EdgeS005G009082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G009082F01LogP5 := by
  have hBridge1 : q11EdgeS005G009082F01LogP5 = N3.frac (5862267270706296770429523866035429620695239602786925708596729174929245719463512920593365948735093759765625) (2223904191023236230881549656890271000441914577047489551831099283207277639808727638215357434524741997033309156714534506032249) := by simp only [q11EdgeS005G009082F01LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G009082F01LogP4 = N3.frac (4115783216183692440054030489735077547597037003432930613500253166626640481443000390625) (476094164807919036193275163436213783735757758245746627717142650977886391475024487600919254938719201) := by simp only [q11EdgeS005G009082F01LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G009082F01LogY = N3.frac (-37740405445) (2161282850107) := by simp only [q11EdgeS005G009082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2161282850107 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2161282850107 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4671143558166637029911449 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-37740405445 : Int) * (-37740405445 : Int) * (4671143558166637029911449 : Int) = (1424338203152985648025 : Int) * 2161282850107 * 2161282850107 := by decide +kernel
  have hBridge8 : (q11EdgeS005G009082F01LogY * q11EdgeS005G009082F01LogY) = N3.frac (1424338203152985648025) (4671143558166637029911449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G009082F01LogY ^ 2) = (q11EdgeS005G009082F01LogY * q11EdgeS005G009082F01LogY) := pow_two q11EdgeS005G009082F01LogY
  have hBridge10 : (q11EdgeS005G009082F01LogY ^ 2) = N3.frac (1424338203152985648025) (4671143558166637029911449) := hBridge9.trans hBridge8
  have hInt11 : (476094164807919036193275163436213783735757758245746627717142650977886391475024487600919254938719201 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4671143558166637029911449 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2223904191023236230881549656890271000441914577047489551831099283207277639808727638215357434524741997033309156714534506032249 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (4115783216183692440054030489735077547597037003432930613500253166626640481443000390625 : Int) * (1424338203152985648025 : Int) * (2223904191023236230881549656890271000441914577047489551831099283207277639808727638215357434524741997033309156714534506032249 : Int) = (5862267270706296770429523866035429620695239602786925708596729174929245719463512920593365948735093759765625 : Int) * 476094164807919036193275163436213783735757758245746627717142650977886391475024487600919254938719201 * 4671143558166637029911449 := by decide +kernel
  have hBridge15 : (q11EdgeS005G009082F01LogP4 * (q11EdgeS005G009082F01LogY ^ 2)) = N3.frac (5862267270706296770429523866035429620695239602786925708596729174929245719463512920593365948735093759765625) (2223904191023236230881549656890271000441914577047489551831099283207277639808727638215357434524741997033309156714534506032249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2223904191023236230881549656890271000441914577047489551831099283207277639808727638215357434524741997033309156714534506032249 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2223904191023236230881549656890271000441914577047489551831099283207277639808727638215357434524741997033309156714534506032249 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (5862267270706296770429523866035429620695239602786925708596729174929245719463512920593365948735093759765625 : Int) * 2223904191023236230881549656890271000441914577047489551831099283207277639808727638215357434524741997033309156714534506032249 = (5862267270706296770429523866035429620695239602786925708596729174929245719463512920593365948735093759765625 : Int) * 2223904191023236230881549656890271000441914577047489551831099283207277639808727638215357434524741997033309156714534506032249 := by decide +kernel
  have hBridge19 : (q11EdgeS005G009082F01LogP4 * (q11EdgeS005G009082F01LogY ^ 2)) = q11EdgeS005G009082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G009082F01LogY ^ 2) 4 q11EdgeS005G009082F01LogP4 q11EdgeS005G009082F01LogP5 q11EdgeS005G009082F01LogP4_exact hBridge19
theorem q11EdgeS005G009082F01LogP6_exact : (q11EdgeS005G009082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G009082F01LogP6 := by
  have hBridge1 : q11EdgeS005G009082F01LogP6 = N3.frac (8349851230760364040083042472366641926511662674619304737342168310223597426428076357301819428642670026004291261568752812744140625) (10388175735877976137394287147323296821729386121503154425380914370973125724794576407082069996376074393240211530526809323188670085383444312536808318801) := by simp only [q11EdgeS005G009082F01LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G009082F01LogP5 = N3.frac (5862267270706296770429523866035429620695239602786925708596729174929245719463512920593365948735093759765625) (2223904191023236230881549656890271000441914577047489551831099283207277639808727638215357434524741997033309156714534506032249) := by simp only [q11EdgeS005G009082F01LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G009082F01LogY = N3.frac (-37740405445) (2161282850107) := by simp only [q11EdgeS005G009082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2161282850107 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2161282850107 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4671143558166637029911449 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-37740405445 : Int) * (-37740405445 : Int) * (4671143558166637029911449 : Int) = (1424338203152985648025 : Int) * 2161282850107 * 2161282850107 := by decide +kernel
  have hBridge8 : (q11EdgeS005G009082F01LogY * q11EdgeS005G009082F01LogY) = N3.frac (1424338203152985648025) (4671143558166637029911449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G009082F01LogY ^ 2) = (q11EdgeS005G009082F01LogY * q11EdgeS005G009082F01LogY) := pow_two q11EdgeS005G009082F01LogY
  have hBridge10 : (q11EdgeS005G009082F01LogY ^ 2) = N3.frac (1424338203152985648025) (4671143558166637029911449) := hBridge9.trans hBridge8
  have hInt11 : (2223904191023236230881549656890271000441914577047489551831099283207277639808727638215357434524741997033309156714534506032249 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4671143558166637029911449 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (10388175735877976137394287147323296821729386121503154425380914370973125724794576407082069996376074393240211530526809323188670085383444312536808318801 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5862267270706296770429523866035429620695239602786925708596729174929245719463512920593365948735093759765625 : Int) * (1424338203152985648025 : Int) * (10388175735877976137394287147323296821729386121503154425380914370973125724794576407082069996376074393240211530526809323188670085383444312536808318801 : Int) = (8349851230760364040083042472366641926511662674619304737342168310223597426428076357301819428642670026004291261568752812744140625 : Int) * 2223904191023236230881549656890271000441914577047489551831099283207277639808727638215357434524741997033309156714534506032249 * 4671143558166637029911449 := by decide +kernel
  have hBridge15 : (q11EdgeS005G009082F01LogP5 * (q11EdgeS005G009082F01LogY ^ 2)) = N3.frac (8349851230760364040083042472366641926511662674619304737342168310223597426428076357301819428642670026004291261568752812744140625) (10388175735877976137394287147323296821729386121503154425380914370973125724794576407082069996376074393240211530526809323188670085383444312536808318801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (10388175735877976137394287147323296821729386121503154425380914370973125724794576407082069996376074393240211530526809323188670085383444312536808318801 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (10388175735877976137394287147323296821729386121503154425380914370973125724794576407082069996376074393240211530526809323188670085383444312536808318801 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8349851230760364040083042472366641926511662674619304737342168310223597426428076357301819428642670026004291261568752812744140625 : Int) * 10388175735877976137394287147323296821729386121503154425380914370973125724794576407082069996376074393240211530526809323188670085383444312536808318801 = (8349851230760364040083042472366641926511662674619304737342168310223597426428076357301819428642670026004291261568752812744140625 : Int) * 10388175735877976137394287147323296821729386121503154425380914370973125724794576407082069996376074393240211530526809323188670085383444312536808318801 := by decide +kernel
  have hBridge19 : (q11EdgeS005G009082F01LogP5 * (q11EdgeS005G009082F01LogY ^ 2)) = q11EdgeS005G009082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G009082F01LogY ^ 2) 5 q11EdgeS005G009082F01LogP5 q11EdgeS005G009082F01LogP6 q11EdgeS005G009082F01LogP5_exact hBridge19
def q11EdgeS005G009082F01LogPositive : QI := ⟨((561991705203 : Rat) / 274877906944), ((1123983410407 : Rat) / 549755813888)⟩
theorem q11EdgeS005G009082F01LogPositive_exact : logPos q11EdgeS005G009082F01LogArgument q11EdgeS005G009082F01LogK = q11EdgeS005G009082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G009082F01LogArgument q11EdgeS005G009082F01LogK q11EdgeS005G009082F01LogDown q11EdgeS005G009082F01LogUp q11EdgeS005G009082F01LogY q11EdgeS005G009082F01LogH0 q11EdgeS005G009082F01LogP6 q11EdgeS005G009082F01LogPositive
    q11EdgeS005G009082F01LogDown_exact q11EdgeS005G009082F01LogUp_exact q11EdgeS005G009082F01LogY_exact q11EdgeS005G009082F01LogH0_exact q11EdgeS005G009082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G009082F01LogDown = N3.frac (1061771222331) (1099511627776) := by simp only [q11EdgeS005G009082F01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G009082F01LogUp = N3.frac (265442805583) (274877906944) := by simp only [q11EdgeS005G009082F01LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G009082F01LogY = N3.frac (-37740405445) (2161282850107) := by simp only [q11EdgeS005G009082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G009082F01LogH0 = N3.frac (1541322278557991041028869129141981688634166424822146481629965189067147707611731527330471225577716500215286931293167988818386332) (1541165604379102708000913912224957803306246801893910259418951803262643404387448253283242702125646203944083245603172412680348557) := by simp only [q11EdgeS005G009082F01LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G009082F01LogP6 = N3.frac (8349851230760364040083042472366641926511662674619304737342168310223597426428076357301819428642670026004291261568752812744140625) (10388175735877976137394287147323296821729386121503154425380914370973125724794576407082069996376074393240211530526809323188670085383444312536808318801) := by simp only [q11EdgeS005G009082F01LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (1061771222331 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G009082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2161282850107 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-37740405445 : Int) * 1 < (0 : Int) * 2161282850107 := by decide +kernel
  have hBridge16 : q11EdgeS005G009082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G009082F01LogY) = N3.frac (37740405445) (2161282850107) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-37740405445) (2161282850107))
  have hInt18 : (2161282850107 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1541165604379102708000913912224957803306246801893910259418951803262643404387448253283242702125646203944083245603172412680348557 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3330894789919344300859497012574304430867534995754424170923879895125953078517309509352985607593124654879393621516491348398699316423144745599 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-37740405445 : Int) * (1541322278557991041028869129141981688634166424822146481629965189067147707611731527330471225577716500215286931293167988818386332 : Int) * (3330894789919344300859497012574304430867534995754424170923879895125953078517309509352985607593124654879393621516491348398699316423144745599 : Int) = (-58170127714189811833107150883662453899819189152393920231895130696630235814969060479941082556209075075391358574014018056501126640326377740 : Int) * 2161282850107 * 1541165604379102708000913912224957803306246801893910259418951803262643404387448253283242702125646203944083245603172412680348557 := by decide +kernel
  have hBridge22 : (q11EdgeS005G009082F01LogY * q11EdgeS005G009082F01LogH0) = N3.frac (-58170127714189811833107150883662453899819189152393920231895130696630235814969060479941082556209075075391358574014018056501126640326377740) (3330894789919344300859497012574304430867534995754424170923879895125953078517309509352985607593124654879393621516491348398699316423144745599) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (3330894789919344300859497012574304430867534995754424170923879895125953078517309509352985607593124654879393621516491348398699316423144745599 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (3330894789919344300859497012574304430867534995754424170923879895125953078517309509352985607593124654879393621516491348398699316423144745599 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-58170127714189811833107150883662453899819189152393920231895130696630235814969060479941082556209075075391358574014018056501126640326377740 : Int) * (3330894789919344300859497012574304430867534995754424170923879895125953078517309509352985607593124654879393621516491348398699316423144745599 : Int) = (-116340255428379623666214301767324907799638378304787840463790261393260471629938120959882165112418150150782717148028036113002253280652755480 : Int) * 1 * 3330894789919344300859497012574304430867534995754424170923879895125953078517309509352985607593124654879393621516491348398699316423144745599 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G009082F01LogY * q11EdgeS005G009082F01LogH0)) = N3.frac (-116340255428379623666214301767324907799638378304787840463790261393260471629938120959882165112418150150782717148028036113002253280652755480) (3330894789919344300859497012574304430867534995754424170923879895125953078517309509352985607593124654879393621516491348398699316423144745599) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2161282850107 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (10388175735877976137394287147323296821729386121503154425380914370973125724794576407082069996376074393240211530526809323188670085383444312536808318801 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (22451786061850734322198459946186453551026822325357828195478212470818512277586462214194116101224953226046465071376547089194148567428461565751872354603372352961707 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (37740405445 : Int) * (8349851230760364040083042472366641926511662674619304737342168310223597426428076357301819428642670026004291261568752812744140625 : Int) * (22451786061850734322198459946186453551026822325357828195478212470818512277586462214194116101224953226046465071376547089194148567428461565751872354603372352961707 : Int) = (315126770854328394508532254376272274999686043861205671811302663723269105479854159855989351473152612808750645521475277895948030235595703125 : Int) * 2161282850107 * 10388175735877976137394287147323296821729386121503154425380914370973125724794576407082069996376074393240211530526809323188670085383444312536808318801 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G009082F01LogY) * q11EdgeS005G009082F01LogP6) = N3.frac (315126770854328394508532254376272274999686043861205671811302663723269105479854159855989351473152612808750645521475277895948030235595703125) (22451786061850734322198459946186453551026822325357828195478212470818512277586462214194116101224953226046465071376547089194148567428461565751872354603372352961707) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2161282850107 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (2161282850107 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (4671143558166637029911449 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-37740405445 : Int) * (-37740405445 : Int) * (4671143558166637029911449 : Int) = (1424338203152985648025 : Int) * 2161282850107 * 2161282850107 := by decide +kernel
  have hBridge37 : (q11EdgeS005G009082F01LogY * q11EdgeS005G009082F01LogY) = N3.frac (1424338203152985648025) (4671143558166637029911449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G009082F01LogY ^ 2) = (q11EdgeS005G009082F01LogY * q11EdgeS005G009082F01LogY) := pow_two q11EdgeS005G009082F01LogY
  have hBridge39 : (q11EdgeS005G009082F01LogY ^ 2) = N3.frac (1424338203152985648025) (4671143558166637029911449) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (4671143558166637029911449 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (4671143558166637029911449 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 4671143558166637029911449 - (1424338203152985648025 : Int) * 1) * (4671143558166637029911449 : Int) = (4669719219963484044263424 : Int) * 1 * 4671143558166637029911449 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G009082F01LogY ^ 2)) = N3.frac (4669719219963484044263424) (4671143558166637029911449) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (22451786061850734322198459946186453551026822325357828195478212470818512277586462214194116101224953226046465071376547089194148567428461565751872354603372352961707 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (4671143558166637029911449 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (22444940000234622690922322262989160572827715494097059987964253827030401106453387502070509524724993751836173522706328056101147121073410264979079438091668403781632 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (4669719219963484044263424 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (315126770854328394508532254376272274999686043861205671811302663723269105479854159855989351473152612808750645521475277895948030235595703125 : Int) * 4671143558166637029911449 * (22444940000234622690922322262989160572827715494097059987964253827030401106453387502070509524724993751836173522706328056101147121073410264979079438091668403781632 : Int) = (315126770854328394508532254376272274999686043861205671811302663723269105479854159855989351473152612808750645521475277895948030235595703125 : Int) * 22451786061850734322198459946186453551026822325357828195478212470818512277586462214194116101224953226046465071376547089194148567428461565751872354603372352961707 * (4669719219963484044263424 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G009082F01LogY) * q11EdgeS005G009082F01LogP6) / ((1 : Rat) - (q11EdgeS005G009082F01LogY ^ 2))) = N3.frac (315126770854328394508532254376272274999686043861205671811302663723269105479854159855989351473152612808750645521475277895948030235595703125) (22444940000234622690922322262989160572827715494097059987964253827030401106453387502070509524724993751836173522706328056101147121073410264979079438091668403781632) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (22444940000234622690922322262989160572827715494097059987964253827030401106453387502070509524724993751836173522706328056101147121073410264979079438091668403781632 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (11222470000117311345461161131494580286413857747048529993982126913515200553226693751035254762362496875918086761353164028050573560536705132489539719045834201890816 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (315126770854328394508532254376272274999686043861205671811302663723269105479854159855989351473152612808750645521475277895948030235595703125 : Int) * (11222470000117311345461161131494580286413857747048529993982126913515200553226693751035254762362496875918086761353164028050573560536705132489539719045834201890816 : Int) = (315126770854328394508532254376272274999686043861205671811302663723269105479854159855989351473152612808750645521475277895948030235595703125 : Int) * 1 * 22444940000234622690922322262989160572827715494097059987964253827030401106453387502070509524724993751836173522706328056101147121073410264979079438091668403781632 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G009082F01LogY) * q11EdgeS005G009082F01LogP6) / ((1 : Rat) - (q11EdgeS005G009082F01LogY ^ 2)))) = N3.frac (315126770854328394508532254376272274999686043861205671811302663723269105479854159855989351473152612808750645521475277895948030235595703125) (11222470000117311345461161131494580286413857747048529993982126913515200553226693751035254762362496875918086761353164028050573560536705132489539719045834201890816) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS005G009082F01LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS005G009082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS005G009082F01LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G009082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((265442805583 : Int) * 1099511627776 - (1061771222331 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := by decide +kernel
  have hBridge71 : (q11EdgeS005G009082F01LogUp - q11EdgeS005G009082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1061771222331 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1061771222331 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 1099511627776 * (1061771222331 : Int) = (1 : Int) * 1099511627776 * (1061771222331 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G009082F01LogUp - q11EdgeS005G009082F01LogDown) / q11EdgeS005G009082F01LogDown) = N3.frac (1) (1061771222331) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (3330894789919344300859497012574304430867534995754424170923879895125953078517309509352985607593124654879393621516491348398699316423144745599 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (11222470000117311345461161131494580286413857747048529993982126913515200553226693751035254762362496875918086761353164028050573560536705132489539719045834201890816 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (864130190009032973600509407125082682053867046522736809536623772340670442598455418829714616701912259445692680624193630159894164161326295201694558366529233545592832 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-116340255428379623666214301767324907799638378304787840463790261393260471629938120959882165112418150150782717148028036113002253280652755480 : Int) * 11222470000117311345461161131494580286413857747048529993982126913515200553226693751035254762362496875918086761353164028050573560536705132489539719045834201890816 - (315126770854328394508532254376272274999686043861205671811302663723269105479854159855989351473152612808750645521475277895948030235595703125 : Int) * 3330894789919344300859497012574304430867534995754424170923879895125953078517309509352985607593124654879393621516491348398699316423144745599) * (864130190009032973600509407125082682053867046522736809536623772340670442598455418829714616701912259445692680624193630159894164161326295201694558366529233545592832 : Int) = (-30182018157186965915184438847946367941457252643439136371295978629365204511432551338202623561767703276156808710509897698748643981733240401245246859317931568005265 : Int) * 3330894789919344300859497012574304430867534995754424170923879895125953078517309509352985607593124654879393621516491348398699316423144745599 * 11222470000117311345461161131494580286413857747048529993982126913515200553226693751035254762362496875918086761353164028050573560536705132489539719045834201890816 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G009082F01LogY * q11EdgeS005G009082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS005G009082F01LogY) * q11EdgeS005G009082F01LogP6) / ((1 : Rat) - (q11EdgeS005G009082F01LogY ^ 2))))) = N3.frac (-30182018157186965915184438847946367941457252643439136371295978629365204511432551338202623561767703276156808710509897698748643981733240401245246859317931568005265) (864130190009032973600509407125082682053867046522736809536623772340670442598455418829714616701912259445692680624193630159894164161326295201694558366529233545592832) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G009082F01LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (864130190009032973600509407125082682053867046522736809536623772340670442598455418829714616701912259445692680624193630159894164161326295201694558366529233545592832 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (412049384121433722305540755808392849947865985165947346466361890955291005419948300757272060728984956477018680870148482398936349945700786209914473708405129216000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-30182018157186965915184438847946367941457252643439136371295978629365204511432551338202623561767703276156808710509897698748643981733240401245246859317931568005265 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 864130190009032973600509407125082682053867046522736809536623772340670442598455418829714616701912259445692680624193630159894164161326295201694558366529233545592832) * (412049384121433722305540755808392849947865985165947346466361890955291005419948300757272060728984956477018680870148482398936349945700786209914473708405129216000000000000000000000 : Int) = (842440698798792893640029477487469212827867194178645510266251103950618996175968465021352533198366681909252821906139074678016143697221337385807242496219123846471828035941020428091 : Int) * 864130190009032973600509407125082682053867046522736809536623772340670442598455418829714616701912259445692680624193630159894164161326295201694558366529233545592832 * 1000000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G009082F01LogY * q11EdgeS005G009082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS005G009082F01LogY) * q11EdgeS005G009082F01LogP6) / ((1 : Rat) - (q11EdgeS005G009082F01LogY ^ 2))))) + ((q11EdgeS005G009082F01LogK : Rat) * L2.lo)) = N3.frac (842440698798792893640029477487469212827867194178645510266251103950618996175968465021352533198366681909252821906139074678016143697221337385807242496219123846471828035941020428091) (412049384121433722305540755808392849947865985165947346466361890955291005419948300757272060728984956477018680870148482398936349945700786209914473708405129216000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (3330894789919344300859497012574304430867534995754424170923879895125953078517309509352985607593124654879393621516491348398699316423144745599 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (11222470000117311345461161131494580286413857747048529993982126913515200553226693751035254762362496875918086761353164028050573560536705132489539719045834201890816 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (288043396669677657866836469041694227351289015507578936512207924113556814199485139609904872233970753148564226874731210053298054720442098400564852788843077848530944 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-116340255428379623666214301767324907799638378304787840463790261393260471629938120959882165112418150150782717148028036113002253280652755480 : Int) * 11222470000117311345461161131494580286413857747048529993982126913515200553226693751035254762362496875918086761353164028050573560536705132489539719045834201890816 + (315126770854328394508532254376272274999686043861205671811302663723269105479854159855989351473152612808750645521475277895948030235595703125 : Int) * 3330894789919344300859497012574304430867534995754424170923879895125953078517309509352985607593124654879393621516491348398699316423144745599) * (288043396669677657866836469041694227351289015507578936512207924113556814199485139609904872233970753148564226874731210053298054720442098400564852788843077848530944 : Int) = (-10060672719062321971711969775078267122900979558755063480315342326203526279324536909329746706507935245179662116794344065458698794107644402816423620887216609908005 : Int) * 3330894789919344300859497012574304430867534995754424170923879895125953078517309509352985607593124654879393621516491348398699316423144745599 * 11222470000117311345461161131494580286413857747048529993982126913515200553226693751035254762362496875918086761353164028050573560536705132489539719045834201890816 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G009082F01LogY * q11EdgeS005G009082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS005G009082F01LogY) * q11EdgeS005G009082F01LogP6) / ((1 : Rat) - (q11EdgeS005G009082F01LogY ^ 2))))) = N3.frac (-10060672719062321971711969775078267122900979558755063480315342326203526279324536909329746706507935245179662116794344065458698794107644402816423620887216609908005) (288043396669677657866836469041694227351289015507578936512207924113556814199485139609904872233970753148564226874731210053298054720442098400564852788843077848530944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (288043396669677657866836469041694227351289015507578936512207924113556814199485139609904872233970753148564226874731210053298054720442098400564852788843077848530944 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (1061771222331 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (864130190009032973600509407125082682053867046522736809536623772340670442598455418829714616701912259445692680624193630159894164161326295201694558366529233545592832 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-10060672719062321971711969775078267122900979558755063480315342326203526279324536909329746706507935245179662116794344065458698794107644402816423620887216609908005 : Int) * 1061771222331 + (1 : Int) * 288043396669677657866836469041694227351289015507578936512207924113556814199485139609904872233970753148564226874731210053298054720442098400564852788843077848530944) * (864130190009032973600509407125082682053867046522736809536623772340670442598455418829714616701912259445692680624193630159894164161326295201694558366529233545592832 : Int) = (-30182018156373108681265950256792887093999786986279827626942784274315895630578175875121692271696982379545604822651361018208667702299360982573361891720668073688943 : Int) * 288043396669677657866836469041694227351289015507578936512207924113556814199485139609904872233970753148564226874731210053298054720442098400564852788843077848530944 * 1061771222331 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G009082F01LogY * q11EdgeS005G009082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS005G009082F01LogY) * q11EdgeS005G009082F01LogP6) / ((1 : Rat) - (q11EdgeS005G009082F01LogY ^ 2))))) + ((q11EdgeS005G009082F01LogUp - q11EdgeS005G009082F01LogDown) / q11EdgeS005G009082F01LogDown)) = N3.frac (-30182018156373108681265950256792887093999786986279827626942784274315895630578175875121692271696982379545604822651361018208667702299360982573361891720668073688943) (864130190009032973600509407125082682053867046522736809536623772340670442598455418829714616701912259445692680624193630159894164161326295201694558366529233545592832) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G009082F01LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (864130190009032973600509407125082682053867046522736809536623772340670442598455418829714616701912259445692680624193630159894164161326295201694558366529233545592832 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (412049384121433722305540755808392849947865985165947346466361890955291005419948300757272060728984956477018680870148482398936349945700786209914473708405129216000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-30182018156373108681265950256792887093999786986279827626942784274315895630578175875121692271696982379545604822651361018208667702299360982573361891720668073688943 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 864130190009032973600509407125082682053867046522736809536623772340670442598455418829714616701912259445692680624193630159894164161326295201694558366529233545592832) * (412049384121433722305540755808392849947865985165947346466361890955291005419948300757272060728984956477018680870148482398936349945700786209914473708405129216000000000000000000000 : Int) = (842440698799180971011870373693934256738970916693052933662607112239296936215347702568322396430915437151171551563295195673955901197539130425678252065425954052351709739842114721989 : Int) * 864130190009032973600509407125082682053867046522736809536623772340670442598455418829714616701912259445692680624193630159894164161326295201694558366529233545592832 * 500000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G009082F01LogY * q11EdgeS005G009082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS005G009082F01LogY) * q11EdgeS005G009082F01LogP6) / ((1 : Rat) - (q11EdgeS005G009082F01LogY ^ 2))))) + ((q11EdgeS005G009082F01LogUp - q11EdgeS005G009082F01LogDown) / q11EdgeS005G009082F01LogDown)) + ((q11EdgeS005G009082F01LogK : Rat) * L2.hi)) = N3.frac (842440698799180971011870373693934256738970916693052933662607112239296936215347702568322396430915437151171551563295195673955901197539130425678252065425954052351709739842114721989) (412049384121433722305540755808392849947865985165947346466361890955291005419948300757272060728984956477018680870148482398936349945700786209914473708405129216000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (412049384121433722305540755808392849947865985165947346466361890955291005419948300757272060728984956477018680870148482398936349945700786209914473708405129216000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (2247966820812 : Int) * 412049384121433722305540755808392849947865985165947346466361890955291005419948300757272060728984956477018680870148482398936349945700786209914473708405129216000000000000000000000 ≤ (842440698798792893640029477487469212827867194178645510266251103950618996175968465021352533198366681909252821906139074678016143697221337385807242496219123846471828035941020428091 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (842440698798792893640029477487469212827867194178645510266251103950618996175968465021352533198366681909252821906139074678016143697221337385807242496219123846471828035941020428091 : Int) * 1099511627776 < ((2247966820812 : Int)+1) * 412049384121433722305540755808392849947865985165947346466361890955291005419948300757272060728984956477018680870148482398936349945700786209914473708405129216000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G009082F01LogY * q11EdgeS005G009082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS005G009082F01LogY) * q11EdgeS005G009082F01LogP6) / ((1 : Rat) - (q11EdgeS005G009082F01LogY ^ 2))))) + ((q11EdgeS005G009082F01LogK : Rat) * L2.lo))) = N3.frac (2247966820812) 1099511627776 := root129_rdn_cert (2247966820812 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (412049384121433722305540755808392849947865985165947346466361890955291005419948300757272060728984956477018680870148482398936349945700786209914473708405129216000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((2247966820814 : Int)-1) * 412049384121433722305540755808392849947865985165947346466361890955291005419948300757272060728984956477018680870148482398936349945700786209914473708405129216000000000000000000000 < (842440698799180971011870373693934256738970916693052933662607112239296936215347702568322396430915437151171551563295195673955901197539130425678252065425954052351709739842114721989 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (842440698799180971011870373693934256738970916693052933662607112239296936215347702568322396430915437151171551563295195673955901197539130425678252065425954052351709739842114721989 : Int) * 1099511627776 ≤ (2247966820814 : Int) * 412049384121433722305540755808392849947865985165947346466361890955291005419948300757272060728984956477018680870148482398936349945700786209914473708405129216000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G009082F01LogY * q11EdgeS005G009082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS005G009082F01LogY) * q11EdgeS005G009082F01LogP6) / ((1 : Rat) - (q11EdgeS005G009082F01LogY ^ 2))))) + ((q11EdgeS005G009082F01LogUp - q11EdgeS005G009082F01LogDown) / q11EdgeS005G009082F01LogDown)) + ((q11EdgeS005G009082F01LogK : Rat) * L2.hi))) = N3.frac (2247966820814) 1099511627776 := root129_rup_cert (2247966820814 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G009082F01LogPositive.lo = N3.frac (561991705203) (274877906944) := by simp only [q11EdgeS005G009082F01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G009082F01LogPositive.hi = N3.frac (1123983410407) (549755813888) := by simp only [q11EdgeS005G009082F01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (2247966820812 : Int) * 274877906944 = (561991705203 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G009082F01LogY * q11EdgeS005G009082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS005G009082F01LogY) * q11EdgeS005G009082F01LogP6) / ((1 : Rat) - (q11EdgeS005G009082F01LogY ^ 2))))) + ((q11EdgeS005G009082F01LogK : Rat) * L2.lo))) = q11EdgeS005G009082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (2247966820814 : Int) * 549755813888 = (1123983410407 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G009082F01LogY * q11EdgeS005G009082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS005G009082F01LogY) * q11EdgeS005G009082F01LogP6) / ((1 : Rat) - (q11EdgeS005G009082F01LogY ^ 2))))) + ((q11EdgeS005G009082F01LogUp - q11EdgeS005G009082F01LogDown) / q11EdgeS005G009082F01LogDown)) + ((q11EdgeS005G009082F01LogK : Rat) * L2.hi))) = q11EdgeS005G009082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G009082F01LogValue : QI := ⟨((561991705203 : Rat) / 274877906944), ((1123983410407 : Rat) / 549755813888)⟩
theorem q11EdgeS005G009082F01LogValue_exact : logI q11EdgeS005G009082F01LogArgument = q11EdgeS005G009082F01LogValue := by
  refine q11LogI082_exact q11EdgeS005G009082F01LogArgument q11EdgeS005G009082F01LogK q11EdgeS005G009082F01LogPositive q11EdgeS005G009082F01LogValue q11EdgeS005G009082F01LogK_exact q11EdgeS005G009082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G009082F01LogArgument = N3.frac (219750992499333959550251140531271568145321) (28445248654619148752787401572908025000000) := by simp only [q11EdgeS005G009082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (28445248654619148752787401572908025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 28445248654619148752787401572908025000000 < (219750992499333959550251140531271568145321 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G009082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G009082F01LogPositive.lo = N3.frac (561991705203) (274877906944) := by simp only [q11EdgeS005G009082F01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G009082F01LogPositive.hi = N3.frac (1123983410407) (549755813888) := by simp only [q11EdgeS005G009082F01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G009082F01LogValue.lo = N3.frac (561991705203) (274877906944) := by simp only [q11EdgeS005G009082F01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G009082F01LogValue.hi = N3.frac (1123983410407) (549755813888) := by simp only [q11EdgeS005G009082F01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (561991705203 : Int) * 274877906944 = (561991705203 : Int) * 274877906944 := by decide +kernel
  have hBridge16 : q11EdgeS005G009082F01LogPositive.lo = q11EdgeS005G009082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1123983410407 : Int) * 549755813888 = (1123983410407 : Int) * 549755813888 := by decide +kernel
  have hBridge20 : q11EdgeS005G009082F01LogPositive.hi = q11EdgeS005G009082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G009082F01AtanMagnitude : Rat := ((427387853727165182861 : Rat) / 192589239018750000000)
def q11EdgeS005G009082F01AtanReduced : Rat := ((192589239018750000000 : Rat) / 427387853727165182861)
def q11EdgeS005G009082F01AtanRatio : Rat := ((-42209375689665182861 : Rat) / 1047364946473080365722)
def q11EdgeS005G009082F01AtanDown : Rat := ((-11077728811 : Rat) / 274877906944)
def q11EdgeS005G009082F01AtanUp : Rat := ((-44310915243 : Rat) / 1099511627776)
def q11EdgeS005G009082F01AtanIndex : Nat := 2
theorem q11EdgeS005G009082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G009082F01AtanArgument = q11EdgeS005G009082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS005G009082F01AtanArgument = N3.frac (427387853727165182861) (192589239018750000000) := by simp only [q11EdgeS005G009082F01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (192589239018750000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 192589239018750000000 ≤ (427387853727165182861 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G009082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G009082F01AtanMagnitude = N3.frac (427387853727165182861) (192589239018750000000) := by simp only [q11EdgeS005G009082F01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (192589239018750000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (192589239018750000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (427387853727165182861 : Int) * 192589239018750000000 = (427387853727165182861 : Int) * 192589239018750000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G009082F01AtanArgument = q11EdgeS005G009082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G009082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS005G009082F01AtanMagnitude = q11EdgeS005G009082F01AtanReduced := by
  have hBridge1 : q11EdgeS005G009082F01AtanMagnitude = N3.frac (427387853727165182861) (192589239018750000000) := by simp only [q11EdgeS005G009082F01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (192589239018750000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 192589239018750000000 < (427387853727165182861 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G009082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (192589239018750000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (427387853727165182861 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (427387853727165182861 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 192589239018750000000 * (427387853727165182861 : Int) = (192589239018750000000 : Int) * 1 * (427387853727165182861 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G009082F01AtanMagnitude) = N3.frac (192589239018750000000) (427387853727165182861) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G009082F01AtanReduced = N3.frac (192589239018750000000) (427387853727165182861) := by simp only [q11EdgeS005G009082F01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (427387853727165182861 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (427387853727165182861 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (192589239018750000000 : Int) * 427387853727165182861 = (192589239018750000000 : Int) * 427387853727165182861 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G009082F01AtanMagnitude) = q11EdgeS005G009082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G009082F01AtanIndex_exact : atIdx q11EdgeS005G009082F01AtanReduced = q11EdgeS005G009082F01AtanIndex := by
  have hBridge1 : q11EdgeS005G009082F01AtanReduced = N3.frac (192589239018750000000) (427387853727165182861) := by simp only [q11EdgeS005G009082F01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (427387853727165182861 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 427387853727165182861 ≤ (192589239018750000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G009082F01AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (427387853727165182861 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 427387853727165182861 ≤ (192589239018750000000 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G009082F01AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (427387853727165182861 : Int) := by decide +kernel
  have hInt35 : 0 < (8 : Int) := by decide +kernel
  have hInt36 : (192589239018750000000 : Int) * 8 < (5 : Int) * 427387853727165182861 := by decide +kernel
  have hBridge37 : q11EdgeS005G009082F01AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS005G009082F01AtanIndex]
theorem q11EdgeS005G009082F01AtanRatio_exact : (q11EdgeS005G009082F01AtanReduced - (q11EdgeS005G009082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS005G009082F01AtanReduced * ((q11EdgeS005G009082F01AtanIndex : Rat) / 4)) = q11EdgeS005G009082F01AtanRatio := by
  have hBridge1 : q11EdgeS005G009082F01AtanReduced = N3.frac (192589239018750000000) (427387853727165182861) := by simp only [q11EdgeS005G009082F01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS005G009082F01AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS005G009082F01AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G009082F01AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G009082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (427387853727165182861 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (854775707454330365722 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((192589239018750000000 : Int) * 2 - (1 : Int) * 427387853727165182861) * (854775707454330365722 : Int) = (-42209375689665182861 : Int) * 427387853727165182861 * 2 := by decide +kernel
  have hBridge16 : (q11EdgeS005G009082F01AtanReduced - ((q11EdgeS005G009082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (-42209375689665182861) (854775707454330365722) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (427387853727165182861 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (427387853727165182861 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (192589239018750000000 : Int) * (1 : Int) * (427387853727165182861 : Int) = (96294619509375000000 : Int) * 427387853727165182861 * 2 := by decide +kernel
  have hBridge22 : (q11EdgeS005G009082F01AtanReduced * ((q11EdgeS005G009082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (96294619509375000000) (427387853727165182861) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (427387853727165182861 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (427387853727165182861 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 427387853727165182861 + (96294619509375000000 : Int) * 1) * (427387853727165182861 : Int) = (523682473236540182861 : Int) * 1 * 427387853727165182861 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G009082F01AtanReduced * ((q11EdgeS005G009082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (523682473236540182861) (427387853727165182861) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (854775707454330365722 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (427387853727165182861 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1047364946473080365722 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (523682473236540182861 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-42209375689665182861 : Int) * 427387853727165182861 * (1047364946473080365722 : Int) = (-42209375689665182861 : Int) * 854775707454330365722 * (523682473236540182861 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G009082F01AtanReduced - ((q11EdgeS005G009082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G009082F01AtanReduced * ((q11EdgeS005G009082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-42209375689665182861) (1047364946473080365722) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G009082F01AtanRatio = N3.frac (-42209375689665182861) (1047364946473080365722) := by simp only [q11EdgeS005G009082F01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (1047364946473080365722 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (1047364946473080365722 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-42209375689665182861 : Int) * 1047364946473080365722 = (-42209375689665182861 : Int) * 1047364946473080365722 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G009082F01AtanReduced - ((q11EdgeS005G009082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G009082F01AtanReduced * ((q11EdgeS005G009082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G009082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G009082F01AtanDown_exact : rdn q11EdgeS005G009082F01AtanRatio = q11EdgeS005G009082F01AtanDown := by
  have hBridge1 : q11EdgeS005G009082F01AtanRatio = N3.frac (-42209375689665182861) (1047364946473080365722) := by simp only [q11EdgeS005G009082F01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1047364946473080365722 : Nat) := by decide +kernel
  have hInt3 : (-44310915244 : Int) * 1047364946473080365722 ≤ (-42209375689665182861 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-42209375689665182861 : Int) * 1099511627776 < ((-44310915244 : Int)+1) * 1047364946473080365722 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G009082F01AtanRatio) = N3.frac (-44310915244) 1099511627776 := root129_rdn_cert (-44310915244 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G009082F01AtanDown = N3.frac (-11077728811) (274877906944) := by simp only [q11EdgeS005G009082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-44310915244 : Int) * 274877906944 = (-11077728811 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G009082F01AtanRatio) = q11EdgeS005G009082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G009082F01AtanUp_exact : rup q11EdgeS005G009082F01AtanRatio = q11EdgeS005G009082F01AtanUp := by
  have hBridge1 : q11EdgeS005G009082F01AtanRatio = N3.frac (-42209375689665182861) (1047364946473080365722) := by simp only [q11EdgeS005G009082F01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1047364946473080365722 : Nat) := by decide +kernel
  have hInt3 : ((-44310915243 : Int)-1) * 1047364946473080365722 < (-42209375689665182861 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-42209375689665182861 : Int) * 1099511627776 ≤ (-44310915243 : Int) * 1047364946473080365722 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G009082F01AtanRatio) = N3.frac (-44310915243) 1099511627776 := root129_rup_cert (-44310915243 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G009082F01AtanUp = N3.frac (-44310915243) (1099511627776) := by simp only [q11EdgeS005G009082F01AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-44310915243 : Int) * 1099511627776 = (-44310915243 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G009082F01AtanRatio) = q11EdgeS005G009082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G009082F01AtanH0 : Rat := ((8528381887291216870361530028284481204084177777829152215005183956474203889682969901383341785797621374105910556224135613 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS005G009082F01AtanH1 : Rat := ((37607783597377518621095143705728687954023536565830092435492481486707467295231521182945990410587 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS005G009082F01AtanH2 : Rat := ((298585536586215928396042131044882099456124714644861747061323127654333133 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS005G009082F01AtanH3 : Rat := ((564477078375498402176098144808544889050951141775 : Rat) / (693 * 2 ^ 152))
def q11EdgeS005G009082F01AtanH4 : Rat := ((830032056304567022347007 : Rat) / (99 * 2 ^ 76))
def q11EdgeS005G009082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G009082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G009082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G009082F01AtanP1 : Rat := ((122716075610059473721 : Rat) / (1 * 2 ^ 76))
def q11EdgeS005G009082F01AtanP2 : Rat := ((15059235213133833635386091626743489585841 : Rat) / (1 * 2 ^ 152))
def q11EdgeS005G009082F01AtanP3 : Rat := ((1848010247044601622202740088767133334232001119876204713184361 : Rat) / (1 * 2 ^ 228))
def q11EdgeS005G009082F01AtanP4 : Rat := ((226780565204490019758397979193760679096040502430222925206845613299186021707677281 : Rat) / (1 * 2 ^ 304))
def q11EdgeS005G009082F01AtanP5 : Rat := ((27829620986526219860225154494595137785016186275418953683884876071441289194629856211657358752168232601 : Rat) / (1 * 2 ^ 380))
def q11EdgeS005G009082F01AtanP6 : Rat := ((3415141873181849518728962095741819954600007687280739215341732786527976297799665916134614330810574310006406323220774978321 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS005G009082F01AtanH6_exact : hsum (-q11EdgeS005G009082F01AtanDown ^ 2) 6 0 = q11EdgeS005G009082F01AtanH6 := by
  have hBridge1 : q11EdgeS005G009082F01AtanDown = N3.frac (-11077728811) (274877906944) := by simp only [q11EdgeS005G009082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-11077728811 : Int) * (-11077728811 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (122716075610059473721 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G009082F01AtanDown * q11EdgeS005G009082F01AtanDown) = N3.frac (122716075610059473721) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082F01AtanDown ^ 2) = (q11EdgeS005G009082F01AtanDown * q11EdgeS005G009082F01AtanDown) := pow_two q11EdgeS005G009082F01AtanDown
  have hBridge8 : (q11EdgeS005G009082F01AtanDown ^ 2) = N3.frac (122716075610059473721) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G009082F01AtanDown ^ 2)) = N3.frac (-122716075610059473721) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (122716075610059473721) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G009082F01AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G009082F01AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G009082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G009082F01AtanH5_exact : hsum (-q11EdgeS005G009082F01AtanDown ^ 2) 5 1 = q11EdgeS005G009082F01AtanH5 := by
  have hBridge1 : q11EdgeS005G009082F01AtanDown = N3.frac (-11077728811) (274877906944) := by simp only [q11EdgeS005G009082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-11077728811 : Int) * (-11077728811 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (122716075610059473721 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G009082F01AtanDown * q11EdgeS005G009082F01AtanDown) = N3.frac (122716075610059473721) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082F01AtanDown ^ 2) = (q11EdgeS005G009082F01AtanDown * q11EdgeS005G009082F01AtanDown) := pow_two q11EdgeS005G009082F01AtanDown
  have hBridge8 : (q11EdgeS005G009082F01AtanDown ^ 2) = N3.frac (122716075610059473721) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G009082F01AtanDown ^ 2)) = N3.frac (-122716075610059473721) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (122716075610059473721) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G009082F01AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G009082F01AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G009082F01AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G009082F01AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-122716075610059473721 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G009082F01AtanDown ^ 2)) * q11EdgeS005G009082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G009082F01AtanDown ^ 2)) * q11EdgeS005G009082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G009082F01AtanDown ^ 2)) * q11EdgeS005G009082F01AtanH6)) = q11EdgeS005G009082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G009082F01AtanDown ^ 2) 5 0 q11EdgeS005G009082F01AtanH6 q11EdgeS005G009082F01AtanH5 q11EdgeS005G009082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_4b4f2c3a623254b0 : q11EdgeS005G009082F01AtanH4 = N3.frac (830032056304567022347007) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS005G009082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082F01AtanH4_exact : hsum (-q11EdgeS005G009082F01AtanDown ^ 2) 4 2 = q11EdgeS005G009082F01AtanH4 := by
  have hBridge1 : q11EdgeS005G009082F01AtanDown = N3.frac (-11077728811) (274877906944) := by simp only [q11EdgeS005G009082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-11077728811 : Int) * (-11077728811 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (122716075610059473721 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G009082F01AtanDown * q11EdgeS005G009082F01AtanDown) = N3.frac (122716075610059473721) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082F01AtanDown ^ 2) = (q11EdgeS005G009082F01AtanDown * q11EdgeS005G009082F01AtanDown) := pow_two q11EdgeS005G009082F01AtanDown
  have hBridge8 : (q11EdgeS005G009082F01AtanDown ^ 2) = N3.frac (122716075610059473721) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G009082F01AtanDown ^ 2)) = N3.frac (-122716075610059473721) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (122716075610059473721) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G009082F01AtanH4 = N3.frac (830032056304567022347007) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_4b4f2c3a623254b0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G009082F01AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G009082F01AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-122716075610059473721 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-122716075610059473721 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G009082F01AtanDown ^ 2)) * q11EdgeS005G009082F01AtanH5) = N3.frac (-122716075610059473721) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-122716075610059473721 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (830032056304567022347007 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G009082F01AtanDown ^ 2)) * q11EdgeS005G009082F01AtanH5)) = N3.frac (830032056304567022347007) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (830032056304567022347007 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (830032056304567022347007 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G009082F01AtanDown ^ 2)) * q11EdgeS005G009082F01AtanH5)) = q11EdgeS005G009082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G009082F01AtanDown ^ 2) 4 1 q11EdgeS005G009082F01AtanH5 q11EdgeS005G009082F01AtanH4 q11EdgeS005G009082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_a7896af49c1ffab1 : q11EdgeS005G009082F01AtanH3 = N3.frac (564477078375498402176098144808544889050951141775) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS005G009082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082F01AtanH3_exact : hsum (-q11EdgeS005G009082F01AtanDown ^ 2) 3 3 = q11EdgeS005G009082F01AtanH3 := by
  have hBridge1 : q11EdgeS005G009082F01AtanDown = N3.frac (-11077728811) (274877906944) := by simp only [q11EdgeS005G009082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-11077728811 : Int) * (-11077728811 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (122716075610059473721 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G009082F01AtanDown * q11EdgeS005G009082F01AtanDown) = N3.frac (122716075610059473721) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082F01AtanDown ^ 2) = (q11EdgeS005G009082F01AtanDown * q11EdgeS005G009082F01AtanDown) := pow_two q11EdgeS005G009082F01AtanDown
  have hBridge8 : (q11EdgeS005G009082F01AtanDown ^ 2) = N3.frac (122716075610059473721) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G009082F01AtanDown ^ 2)) = N3.frac (-122716075610059473721) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (122716075610059473721) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G009082F01AtanH3 = N3.frac (564477078375498402176098144808544889050951141775) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_a7896af49c1ffab1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G009082F01AtanH4 = N3.frac (830032056304567022347007) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_4b4f2c3a623254b0
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-122716075610059473721 : Int) * (830032056304567022347007 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-101858276580244388997585584779312136659503047 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G009082F01AtanDown ^ 2)) * q11EdgeS005G009082F01AtanH4) = N3.frac (-101858276580244388997585584779312136659503047) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-101858276580244388997585584779312136659503047 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (564477078375498402176098144808544889050951141775 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G009082F01AtanDown ^ 2)) * q11EdgeS005G009082F01AtanH4)) = N3.frac (564477078375498402176098144808544889050951141775) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (564477078375498402176098144808544889050951141775 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (564477078375498402176098144808544889050951141775 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G009082F01AtanDown ^ 2)) * q11EdgeS005G009082F01AtanH4)) = q11EdgeS005G009082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G009082F01AtanDown ^ 2) 3 2 q11EdgeS005G009082F01AtanH4 q11EdgeS005G009082F01AtanH3 q11EdgeS005G009082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_6449537c406f8078 : q11EdgeS005G009082F01AtanH2 = N3.frac (298585536586215928396042131044882099456124714644861747061323127654333133) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS005G009082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082F01AtanH2_exact : hsum (-q11EdgeS005G009082F01AtanDown ^ 2) 2 4 = q11EdgeS005G009082F01AtanH2 := by
  have hBridge1 : q11EdgeS005G009082F01AtanDown = N3.frac (-11077728811) (274877906944) := by simp only [q11EdgeS005G009082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-11077728811 : Int) * (-11077728811 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (122716075610059473721 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G009082F01AtanDown * q11EdgeS005G009082F01AtanDown) = N3.frac (122716075610059473721) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082F01AtanDown ^ 2) = (q11EdgeS005G009082F01AtanDown * q11EdgeS005G009082F01AtanDown) := pow_two q11EdgeS005G009082F01AtanDown
  have hBridge8 : (q11EdgeS005G009082F01AtanDown ^ 2) = N3.frac (122716075610059473721) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G009082F01AtanDown ^ 2)) = N3.frac (-122716075610059473721) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (122716075610059473721) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G009082F01AtanH2 = N3.frac (298585536586215928396042131044882099456124714644861747061323127654333133) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_6449537c406f8078
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G009082F01AtanH3 = N3.frac (564477078375498402176098144808544889050951141775) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_a7896af49c1ffab1
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-122716075610059473721 : Int) * (564477078375498402176098144808544889050951141775 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-69270411830073129445146447998313090632788542453624121830740557794775 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G009082F01AtanDown ^ 2)) * q11EdgeS005G009082F01AtanH3) = N3.frac (-69270411830073129445146447998313090632788542453624121830740557794775) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-69270411830073129445146447998313090632788542453624121830740557794775 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (298585536586215928396042131044882099456124714644861747061323127654333133 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G009082F01AtanDown ^ 2)) * q11EdgeS005G009082F01AtanH3)) = N3.frac (298585536586215928396042131044882099456124714644861747061323127654333133) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (298585536586215928396042131044882099456124714644861747061323127654333133 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (298585536586215928396042131044882099456124714644861747061323127654333133 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G009082F01AtanDown ^ 2)) * q11EdgeS005G009082F01AtanH3)) = q11EdgeS005G009082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G009082F01AtanDown ^ 2) 2 3 q11EdgeS005G009082F01AtanH3 q11EdgeS005G009082F01AtanH2 q11EdgeS005G009082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_a73dcd775e91142b : q11EdgeS005G009082F01AtanH1 = N3.frac (37607783597377518621095143705728687954023536565830092435492481486707467295231521182945990410587) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS005G009082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082F01AtanH1_exact : hsum (-q11EdgeS005G009082F01AtanDown ^ 2) 1 5 = q11EdgeS005G009082F01AtanH1 := by
  have hBridge1 : q11EdgeS005G009082F01AtanDown = N3.frac (-11077728811) (274877906944) := by simp only [q11EdgeS005G009082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-11077728811 : Int) * (-11077728811 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (122716075610059473721 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G009082F01AtanDown * q11EdgeS005G009082F01AtanDown) = N3.frac (122716075610059473721) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082F01AtanDown ^ 2) = (q11EdgeS005G009082F01AtanDown * q11EdgeS005G009082F01AtanDown) := pow_two q11EdgeS005G009082F01AtanDown
  have hBridge8 : (q11EdgeS005G009082F01AtanDown ^ 2) = N3.frac (122716075610059473721) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G009082F01AtanDown ^ 2)) = N3.frac (-122716075610059473721) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (122716075610059473721) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G009082F01AtanH1 = N3.frac (37607783597377518621095143705728687954023536565830092435492481486707467295231521182945990410587) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_a73dcd775e91142b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G009082F01AtanH2 = N3.frac (298585536586215928396042131044882099456124714644861747061323127654333133) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_6449537c406f8078
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-122716075610059473721 : Int) * (298585536586215928396042131044882099456124714644861747061323127654333133 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-36641245283784253145732616076620462207599349116409476263394017361499124394941147323193097893 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G009082F01AtanDown ^ 2)) * q11EdgeS005G009082F01AtanH2) = N3.frac (-36641245283784253145732616076620462207599349116409476263394017361499124394941147323193097893) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-36641245283784253145732616076620462207599349116409476263394017361499124394941147323193097893 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37607783597377518621095143705728687954023536565830092435492481486707467295231521182945990410587 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G009082F01AtanDown ^ 2)) * q11EdgeS005G009082F01AtanH2)) = N3.frac (37607783597377518621095143705728687954023536565830092435492481486707467295231521182945990410587) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37607783597377518621095143705728687954023536565830092435492481486707467295231521182945990410587 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37607783597377518621095143705728687954023536565830092435492481486707467295231521182945990410587 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G009082F01AtanDown ^ 2)) * q11EdgeS005G009082F01AtanH2)) = q11EdgeS005G009082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G009082F01AtanDown ^ 2) 1 4 q11EdgeS005G009082F01AtanH2 q11EdgeS005G009082F01AtanH1 q11EdgeS005G009082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_a22b0b17b3f93de6 : q11EdgeS005G009082F01AtanH0 = N3.frac (8528381887291216870361530028284481204084177777829152215005183956474203889682969901383341785797621374105910556224135613) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS005G009082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082F01AtanH0_exact : hsum (-q11EdgeS005G009082F01AtanDown ^ 2) 0 6 = q11EdgeS005G009082F01AtanH0 := by
  have hBridge1 : q11EdgeS005G009082F01AtanDown = N3.frac (-11077728811) (274877906944) := by simp only [q11EdgeS005G009082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-11077728811 : Int) * (-11077728811 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (122716075610059473721 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G009082F01AtanDown * q11EdgeS005G009082F01AtanDown) = N3.frac (122716075610059473721) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082F01AtanDown ^ 2) = (q11EdgeS005G009082F01AtanDown * q11EdgeS005G009082F01AtanDown) := pow_two q11EdgeS005G009082F01AtanDown
  have hBridge8 : (q11EdgeS005G009082F01AtanDown ^ 2) = N3.frac (122716075610059473721) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G009082F01AtanDown ^ 2)) = N3.frac (-122716075610059473721) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (122716075610059473721) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G009082F01AtanH0 = N3.frac (8528381887291216870361530028284481204084177777829152215005183956474203889682969901383341785797621374105910556224135613) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_a22b0b17b3f93de6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G009082F01AtanH1 = N3.frac (37607783597377518621095143705728687954023536565830092435492481486707467295231521182945990410587) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_a73dcd775e91142b
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-122716075610059473721 : Int) * (37607783597377518621095143705728687954023536565830092435492481486707467295231521182945990410587 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-4615079615462534047649593402870160578403257931021079022368333882760231456894771651060250025893169356274817926684227 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G009082F01AtanDown ^ 2)) * q11EdgeS005G009082F01AtanH1) = N3.frac (-4615079615462534047649593402870160578403257931021079022368333882760231456894771651060250025893169356274817926684227) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-4615079615462534047649593402870160578403257931021079022368333882760231456894771651060250025893169356274817926684227 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8528381887291216870361530028284481204084177777829152215005183956474203889682969901383341785797621374105910556224135613 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G009082F01AtanDown ^ 2)) * q11EdgeS005G009082F01AtanH1)) = N3.frac (8528381887291216870361530028284481204084177777829152215005183956474203889682969901383341785797621374105910556224135613) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8528381887291216870361530028284481204084177777829152215005183956474203889682969901383341785797621374105910556224135613 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8528381887291216870361530028284481204084177777829152215005183956474203889682969901383341785797621374105910556224135613 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G009082F01AtanDown ^ 2)) * q11EdgeS005G009082F01AtanH1)) = q11EdgeS005G009082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G009082F01AtanDown ^ 2) 0 5 q11EdgeS005G009082F01AtanH1 q11EdgeS005G009082F01AtanH0 q11EdgeS005G009082F01AtanH1_exact hBridge33
theorem q11EdgeS005G009082F01AtanP0_exact : (q11EdgeS005G009082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G009082F01AtanP0 := by
  have hBridge1 : q11EdgeS005G009082F01AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G009082F01AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G009082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_9490de0513010bbd : q11EdgeS005G009082F01AtanP1 = N3.frac (122716075610059473721) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS005G009082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082F01AtanP1_exact : (q11EdgeS005G009082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G009082F01AtanP1 := by
  have hBridge1 : q11EdgeS005G009082F01AtanP1 = N3.frac (122716075610059473721) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_9490de0513010bbd
  have hBridge2 : q11EdgeS005G009082F01AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G009082F01AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G009082F01AtanDown = N3.frac (-11077728811) (274877906944) := by simp only [q11EdgeS005G009082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-11077728811 : Int) * (-11077728811 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (122716075610059473721 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G009082F01AtanDown * q11EdgeS005G009082F01AtanDown) = N3.frac (122716075610059473721) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G009082F01AtanDown ^ 2) = (q11EdgeS005G009082F01AtanDown * q11EdgeS005G009082F01AtanDown) := pow_two q11EdgeS005G009082F01AtanDown
  have hBridge10 : (q11EdgeS005G009082F01AtanDown ^ 2) = N3.frac (122716075610059473721) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (122716075610059473721 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (122716075610059473721 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G009082F01AtanP0 * (q11EdgeS005G009082F01AtanDown ^ 2)) = N3.frac (122716075610059473721) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (122716075610059473721 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (122716075610059473721 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G009082F01AtanP0 * (q11EdgeS005G009082F01AtanDown ^ 2)) = q11EdgeS005G009082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G009082F01AtanDown ^ 2) 0 q11EdgeS005G009082F01AtanP0 q11EdgeS005G009082F01AtanP1 q11EdgeS005G009082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_ed33d5cb1e4c56f1 : q11EdgeS005G009082F01AtanP2 = N3.frac (15059235213133833635386091626743489585841) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS005G009082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082F01AtanP2_exact : (q11EdgeS005G009082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G009082F01AtanP2 := by
  have hBridge1 : q11EdgeS005G009082F01AtanP2 = N3.frac (15059235213133833635386091626743489585841) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_ed33d5cb1e4c56f1
  have hBridge2 : q11EdgeS005G009082F01AtanP1 = N3.frac (122716075610059473721) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_9490de0513010bbd
  have hBridge3 : q11EdgeS005G009082F01AtanDown = N3.frac (-11077728811) (274877906944) := by simp only [q11EdgeS005G009082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-11077728811 : Int) * (-11077728811 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (122716075610059473721 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G009082F01AtanDown * q11EdgeS005G009082F01AtanDown) = N3.frac (122716075610059473721) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G009082F01AtanDown ^ 2) = (q11EdgeS005G009082F01AtanDown * q11EdgeS005G009082F01AtanDown) := pow_two q11EdgeS005G009082F01AtanDown
  have hBridge10 : (q11EdgeS005G009082F01AtanDown ^ 2) = N3.frac (122716075610059473721) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (122716075610059473721 : Int) * (122716075610059473721 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (15059235213133833635386091626743489585841 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G009082F01AtanP1 * (q11EdgeS005G009082F01AtanDown ^ 2)) = N3.frac (15059235213133833635386091626743489585841) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15059235213133833635386091626743489585841 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (15059235213133833635386091626743489585841 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G009082F01AtanP1 * (q11EdgeS005G009082F01AtanDown ^ 2)) = q11EdgeS005G009082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G009082F01AtanDown ^ 2) 1 q11EdgeS005G009082F01AtanP1 q11EdgeS005G009082F01AtanP2 q11EdgeS005G009082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_90a773f123c9483b : q11EdgeS005G009082F01AtanP3 = N3.frac (1848010247044601622202740088767133334232001119876204713184361) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS005G009082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082F01AtanP3_exact : (q11EdgeS005G009082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G009082F01AtanP3 := by
  have hBridge1 : q11EdgeS005G009082F01AtanP3 = N3.frac (1848010247044601622202740088767133334232001119876204713184361) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_90a773f123c9483b
  have hBridge2 : q11EdgeS005G009082F01AtanP2 = N3.frac (15059235213133833635386091626743489585841) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_ed33d5cb1e4c56f1
  have hBridge3 : q11EdgeS005G009082F01AtanDown = N3.frac (-11077728811) (274877906944) := by simp only [q11EdgeS005G009082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-11077728811 : Int) * (-11077728811 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (122716075610059473721 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G009082F01AtanDown * q11EdgeS005G009082F01AtanDown) = N3.frac (122716075610059473721) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G009082F01AtanDown ^ 2) = (q11EdgeS005G009082F01AtanDown * q11EdgeS005G009082F01AtanDown) := pow_two q11EdgeS005G009082F01AtanDown
  have hBridge10 : (q11EdgeS005G009082F01AtanDown ^ 2) = N3.frac (122716075610059473721) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15059235213133833635386091626743489585841 : Int) * (122716075610059473721 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (1848010247044601622202740088767133334232001119876204713184361 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G009082F01AtanP2 * (q11EdgeS005G009082F01AtanDown ^ 2)) = N3.frac (1848010247044601622202740088767133334232001119876204713184361) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1848010247044601622202740088767133334232001119876204713184361 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (1848010247044601622202740088767133334232001119876204713184361 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G009082F01AtanP2 * (q11EdgeS005G009082F01AtanDown ^ 2)) = q11EdgeS005G009082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G009082F01AtanDown ^ 2) 2 q11EdgeS005G009082F01AtanP2 q11EdgeS005G009082F01AtanP3 q11EdgeS005G009082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_72c1f9bbd47ecc99 : q11EdgeS005G009082F01AtanP4 = N3.frac (226780565204490019758397979193760679096040502430222925206845613299186021707677281) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS005G009082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082F01AtanP4_exact : (q11EdgeS005G009082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G009082F01AtanP4 := by
  have hBridge1 : q11EdgeS005G009082F01AtanP4 = N3.frac (226780565204490019758397979193760679096040502430222925206845613299186021707677281) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_72c1f9bbd47ecc99
  have hBridge2 : q11EdgeS005G009082F01AtanP3 = N3.frac (1848010247044601622202740088767133334232001119876204713184361) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_90a773f123c9483b
  have hBridge3 : q11EdgeS005G009082F01AtanDown = N3.frac (-11077728811) (274877906944) := by simp only [q11EdgeS005G009082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-11077728811 : Int) * (-11077728811 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (122716075610059473721 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G009082F01AtanDown * q11EdgeS005G009082F01AtanDown) = N3.frac (122716075610059473721) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G009082F01AtanDown ^ 2) = (q11EdgeS005G009082F01AtanDown * q11EdgeS005G009082F01AtanDown) := pow_two q11EdgeS005G009082F01AtanDown
  have hBridge10 : (q11EdgeS005G009082F01AtanDown ^ 2) = N3.frac (122716075610059473721) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1848010247044601622202740088767133334232001119876204713184361 : Int) * (122716075610059473721 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (226780565204490019758397979193760679096040502430222925206845613299186021707677281 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G009082F01AtanP3 * (q11EdgeS005G009082F01AtanDown ^ 2)) = N3.frac (226780565204490019758397979193760679096040502430222925206845613299186021707677281) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (226780565204490019758397979193760679096040502430222925206845613299186021707677281 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (226780565204490019758397979193760679096040502430222925206845613299186021707677281 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G009082F01AtanP3 * (q11EdgeS005G009082F01AtanDown ^ 2)) = q11EdgeS005G009082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G009082F01AtanDown ^ 2) 3 q11EdgeS005G009082F01AtanP3 q11EdgeS005G009082F01AtanP4 q11EdgeS005G009082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_6b0754f4e28a0c64 : q11EdgeS005G009082F01AtanP5 = N3.frac (27829620986526219860225154494595137785016186275418953683884876071441289194629856211657358752168232601) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS005G009082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082F01AtanP5_exact : (q11EdgeS005G009082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G009082F01AtanP5 := by
  have hBridge1 : q11EdgeS005G009082F01AtanP5 = N3.frac (27829620986526219860225154494595137785016186275418953683884876071441289194629856211657358752168232601) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_6b0754f4e28a0c64
  have hBridge2 : q11EdgeS005G009082F01AtanP4 = N3.frac (226780565204490019758397979193760679096040502430222925206845613299186021707677281) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_72c1f9bbd47ecc99
  have hBridge3 : q11EdgeS005G009082F01AtanDown = N3.frac (-11077728811) (274877906944) := by simp only [q11EdgeS005G009082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-11077728811 : Int) * (-11077728811 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (122716075610059473721 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G009082F01AtanDown * q11EdgeS005G009082F01AtanDown) = N3.frac (122716075610059473721) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G009082F01AtanDown ^ 2) = (q11EdgeS005G009082F01AtanDown * q11EdgeS005G009082F01AtanDown) := pow_two q11EdgeS005G009082F01AtanDown
  have hBridge10 : (q11EdgeS005G009082F01AtanDown ^ 2) = N3.frac (122716075610059473721) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (226780565204490019758397979193760679096040502430222925206845613299186021707677281 : Int) * (122716075610059473721 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (27829620986526219860225154494595137785016186275418953683884876071441289194629856211657358752168232601 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G009082F01AtanP4 * (q11EdgeS005G009082F01AtanDown ^ 2)) = N3.frac (27829620986526219860225154494595137785016186275418953683884876071441289194629856211657358752168232601) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (27829620986526219860225154494595137785016186275418953683884876071441289194629856211657358752168232601 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (27829620986526219860225154494595137785016186275418953683884876071441289194629856211657358752168232601 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G009082F01AtanP4 * (q11EdgeS005G009082F01AtanDown ^ 2)) = q11EdgeS005G009082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G009082F01AtanDown ^ 2) 4 q11EdgeS005G009082F01AtanP4 q11EdgeS005G009082F01AtanP5 q11EdgeS005G009082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_126c03a637ccbd9e : q11EdgeS005G009082F01AtanP6 = N3.frac (3415141873181849518728962095741819954600007687280739215341732786527976297799665916134614330810574310006406323220774978321) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS005G009082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082F01AtanP6_exact : (q11EdgeS005G009082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G009082F01AtanP6 := by
  have hBridge1 : q11EdgeS005G009082F01AtanP6 = N3.frac (3415141873181849518728962095741819954600007687280739215341732786527976297799665916134614330810574310006406323220774978321) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_126c03a637ccbd9e
  have hBridge2 : q11EdgeS005G009082F01AtanP5 = N3.frac (27829620986526219860225154494595137785016186275418953683884876071441289194629856211657358752168232601) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_6b0754f4e28a0c64
  have hBridge3 : q11EdgeS005G009082F01AtanDown = N3.frac (-11077728811) (274877906944) := by simp only [q11EdgeS005G009082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-11077728811 : Int) * (-11077728811 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (122716075610059473721 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G009082F01AtanDown * q11EdgeS005G009082F01AtanDown) = N3.frac (122716075610059473721) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G009082F01AtanDown ^ 2) = (q11EdgeS005G009082F01AtanDown * q11EdgeS005G009082F01AtanDown) := pow_two q11EdgeS005G009082F01AtanDown
  have hBridge10 : (q11EdgeS005G009082F01AtanDown ^ 2) = N3.frac (122716075610059473721) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (27829620986526219860225154494595137785016186275418953683884876071441289194629856211657358752168232601 : Int) * (122716075610059473721 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (3415141873181849518728962095741819954600007687280739215341732786527976297799665916134614330810574310006406323220774978321 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G009082F01AtanP5 * (q11EdgeS005G009082F01AtanDown ^ 2)) = N3.frac (3415141873181849518728962095741819954600007687280739215341732786527976297799665916134614330810574310006406323220774978321) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3415141873181849518728962095741819954600007687280739215341732786527976297799665916134614330810574310006406323220774978321 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (3415141873181849518728962095741819954600007687280739215341732786527976297799665916134614330810574310006406323220774978321 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G009082F01AtanP5 * (q11EdgeS005G009082F01AtanDown ^ 2)) = q11EdgeS005G009082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G009082F01AtanDown ^ 2) 5 q11EdgeS005G009082F01AtanP5 q11EdgeS005G009082F01AtanP6 q11EdgeS005G009082F01AtanP5_exact hBridge19
def q11EdgeS005G009082F01AtanSeries : QI := ⟨((-92798379219901020072094594345052767692086320017790304851126017892394259062203554624977276938842725534533559560065479947619924513745188787789753899538739 : Rat) / (45045 * 2 ^ 494)), ((-92798379217805630988421407583586290267482318474479010897702547634965487852190952989169893790437023952651715249500745648649770329988734528162169483175629 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS005G009082F01AtanShifted : QI := ⟨((93021523964658606800163181378293976147035396520024633938402751084773873038331880904996271715699561241384605384220554676105283669368180463615897785633867408024784653117 : Rat) / (4295825958251953125 * 2 ^ 494)), ((18604304792971687735116122663587083291535325202688451520517840008490942232522336003048264997934192022276717865889731897570516727250051767414014912041542549229194224679 : Rat) / (859165191650390625 * 2 ^ 494))⟩
def q11EdgeS005G009082F01AtanPositive : QI := ⟨((50421965651601765124920276187883263328933269866755509139843754926785021175783015887898975437248520507283242576885318189435066366690361515120774447464274578426207362009 : Rat) / (859165191650390625 * 2 ^ 494)), ((252109828258208657501117400093502943440171516696070428552799329867671128577339024840726843506894754081089565489127312913929619332461727834435591621773917767843018912963 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS005G009082F01AtanValue : QI := ⟨((1261609838533 : Rat) / 1099511627776), ((1261609838535 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_b320b991cfb76c77 : q11EdgeS005G009082F01AtanSeries.lo = N3.frac (-92798379219901020072094594345052767692086320017790304851126017892394259062203554624977276938842725534533559560065479947619924513745188787789753899538739) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G009082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c6cefa0441f738bb : q11EdgeS005G009082F01AtanSeries.hi = N3.frac (-92798379217805630988421407583586290267482318474479010897702547634965487852190952989169893790437023952651715249500745648649770329988734528162169483175629) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G009082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082F01AtanSeries_exact : atser q11EdgeS005G009082F01AtanRatio = q11EdgeS005G009082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G009082F01AtanRatio q11EdgeS005G009082F01AtanDown q11EdgeS005G009082F01AtanUp q11EdgeS005G009082F01AtanH0 q11EdgeS005G009082F01AtanP6 q11EdgeS005G009082F01AtanSeries
    q11EdgeS005G009082F01AtanDown_exact q11EdgeS005G009082F01AtanUp_exact q11EdgeS005G009082F01AtanH0_exact q11EdgeS005G009082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G009082F01AtanDown = N3.frac (-11077728811) (274877906944) := by simp only [q11EdgeS005G009082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G009082F01AtanUp = N3.frac (-44310915243) (1099511627776) := by simp only [q11EdgeS005G009082F01AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G009082F01AtanH0 = N3.frac (8528381887291216870361530028284481204084177777829152215005183956474203889682969901383341785797621374105910556224135613) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_a22b0b17b3f93de6
  have hBridge7 : q11EdgeS005G009082F01AtanP6 = N3.frac (3415141873181849518728962095741819954600007687280739215341732786527976297799665916134614330810574310006406323220774978321) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_126c03a637ccbd9e
  have hInt8 : 0 < (274877906944 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-11077728811 : Int) * 1 < (0 : Int) * 274877906944 := by decide +kernel
  have hBridge11 : q11EdgeS005G009082F01AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-11077728811 : Int) * (8528381887291216870361530028284481204084177777829152215005183956474203889682969901383341785797621374105910556224135613 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (-94475101744056467872053173180368642338671267038703956527867392828989258407029301332600074055990500911202454734073142453701246143 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G009082F01AtanDown * q11EdgeS005G009082F01AtanH0) = N3.frac (-94475101744056467872053173180368642338671267038703956527867392828989258407029301332600074055990500911202454734073142453701246143) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G009082F01AtanDown) = N3.frac (11077728811) (274877906944) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-11077728811) (274877906944))
  have hInt18 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11077728811 : Int) * (3415141873181849518728962095741819954600007687280739215341732786527976297799665916134614330810574310006406323220774978321 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (37832015522199082655890307508126099328647217138211323051168646499984275691660475025339126926793784017414412921315357291094442106331 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G009082F01AtanDown) * q11EdgeS005G009082F01AtanP6) = N3.frac (37832015522199082655890307508126099328647217138211323051168646499984275691660475025339126926793784017414412921315357291094442106331) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (37832015522199082655890307508126099328647217138211323051168646499984275691660475025339126926793784017414412921315357291094442106331 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (37832015522199082655890307508126099328647217138211323051168646499984275691660475025339126926793784017414412921315357291094442106331 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G009082F01AtanDown) * q11EdgeS005G009082F01AtanP6) / (13 : Rat)) = N3.frac (37832015522199082655890307508126099328647217138211323051168646499984275691660475025339126926793784017414412921315357291094442106331) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-94475101744056467872053173180368642338671267038703956527867392828989258407029301332600074055990500911202454734073142453701246143 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (37832015522199082655890307508126099328647217138211323051168646499984275691660475025339126926793784017414412921315357291094442106331 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (-92798379219901020072094594345052767692086320017790304851126017892394259062203554624977276938842725534533559560065479947619924513745188787789753899538739 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G009082F01AtanDown * q11EdgeS005G009082F01AtanH0) - (((-q11EdgeS005G009082F01AtanDown) * q11EdgeS005G009082F01AtanP6) / (13 : Rat))) = N3.frac (-92798379219901020072094594345052767692086320017790304851126017892394259062203554624977276938842725534533559560065479947619924513745188787789753899538739) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-94475101744056467872053173180368642338671267038703956527867392828989258407029301332600074055990500911202454734073142453701246143 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (37832015522199082655890307508126099328647217138211323051168646499984275691660475025339126926793784017414412921315357291094442106331 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (-92798379219901019809918726776213124886766488986476436503600803124589790317604834380086246395635633608933409957384556706938042969029762760505270102664909 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G009082F01AtanDown * q11EdgeS005G009082F01AtanH0) + (((-q11EdgeS005G009082F01AtanDown) * q11EdgeS005G009082F01AtanP6) / (13 : Rat))) = N3.frac (-92798379219901019809918726776213124886766488986476436503600803124589790317604834380086246395635633608933409957384556706938042969029762760505270102664909) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-44310915243 : Int) * 274877906944 - (-11077728811 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := by decide +kernel
  have hBridge44 : (q11EdgeS005G009082F01AtanUp - q11EdgeS005G009082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-92798379219901019809918726776213124886766488986476436503600803124589790317604834380086246395635633608933409957384556706938042969029762760505270102664909 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 494 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (-92798379217805630988421407583586290267482318474479010897702547634965487852190952989169893790437023952651715249500745648649770329988734528162169483175629 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G009082F01AtanDown * q11EdgeS005G009082F01AtanH0) + (((-q11EdgeS005G009082F01AtanDown) * q11EdgeS005G009082F01AtanP6) / (13 : Rat))) + (q11EdgeS005G009082F01AtanUp - q11EdgeS005G009082F01AtanDown)) = N3.frac (-92798379217805630988421407583586290267482318474479010897702547634965487852190952989169893790437023952651715249500745648649770329988734528162169483175629) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G009082F01AtanSeries.lo = N3.frac (-92798379219901020072094594345052767692086320017790304851126017892394259062203554624977276938842725534533559560065479947619924513745188787789753899538739) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b320b991cfb76c77
  have hBridge53 : q11EdgeS005G009082F01AtanSeries.hi = N3.frac (-92798379217805630988421407583586290267482318474479010897702547634965487852190952989169893790437023952651715249500745648649770329988734528162169483175629) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c6cefa0441f738bb
  have hInt54 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-92798379219901020072094594345052767692086320017790304851126017892394259062203554624977276938842725534533559560065479947619924513745188787789753899538739 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (-92798379219901020072094594345052767692086320017790304851126017892394259062203554624977276938842725534533559560065479947619924513745188787789753899538739 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G009082F01AtanDown * q11EdgeS005G009082F01AtanH0) - (((-q11EdgeS005G009082F01AtanDown) * q11EdgeS005G009082F01AtanP6) / (13 : Rat))) = q11EdgeS005G009082F01AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-92798379217805630988421407583586290267482318474479010897702547634965487852190952989169893790437023952651715249500745648649770329988734528162169483175629 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (-92798379217805630988421407583586290267482318474479010897702547634965487852190952989169893790437023952651715249500745648649770329988734528162169483175629 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G009082F01AtanDown * q11EdgeS005G009082F01AtanH0) + (((-q11EdgeS005G009082F01AtanDown) * q11EdgeS005G009082F01AtanP6) / (13 : Rat))) + (q11EdgeS005G009082F01AtanUp - q11EdgeS005G009082F01AtanDown)) = q11EdgeS005G009082F01AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_3dc6799e39bed1d1 : q11EdgeS005G009082F01AtanShifted.lo = N3.frac (93021523964658606800163181378293976147035396520024633938402751084773873038331880904996271715699561241384605384220554676105283669368180463615897785633867408024784653117) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G009082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_76fb3b9a552bb892 : q11EdgeS005G009082F01AtanShifted.hi = N3.frac (18604304792971687735116122663587083291535325202688451520517840008490942232522336003048264997934192022276717865889731897570516727250051767414014912041542549229194224679) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G009082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082F01AtanShifted_exact : atanS q11EdgeS005G009082F01AtanReduced = q11EdgeS005G009082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G009082F01AtanReduced q11EdgeS005G009082F01AtanRatio q11EdgeS005G009082F01AtanIndex q11EdgeS005G009082F01AtanSeries q11EdgeS005G009082F01AtanShifted
    q11EdgeS005G009082F01AtanIndex_exact q11EdgeS005G009082F01AtanRatio_exact q11EdgeS005G009082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G009082F01AtanSeries.lo = N3.frac (-92798379219901020072094594345052767692086320017790304851126017892394259062203554624977276938842725534533559560065479947619924513745188787789753899538739) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b320b991cfb76c77
  have hBridge9 : q11EdgeS005G009082F01AtanSeries.hi = N3.frac (-92798379217805630988421407583586290267482318474479010897702547634965487852190952989169893790437023952651715249500745648649770329988734528162169483175629) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c6cefa0441f738bb
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((463647609000806116214 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (-92798379219901020072094594345052767692086320017790304851126017892394259062203554624977276938842725534533559560065479947619924513745188787789753899538739 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (93021523964658606800163181378293976147035396520024633938402751084773873038331880904996271715699561241384605384220554676105283669368180463615897785633867408024784653117 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS005G009082F01AtanSeries.lo) = N3.frac (93021523964658606800163181378293976147035396520024633938402751084773873038331880904996271715699561241384605384220554676105283669368180463615897785633867408024784653117) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((463647609000806116215 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (-92798379217805630988421407583586290267482318474479010897702547634965487852190952989169893790437023952651715249500745648649770329988734528162169483175629 : Int) * 1000000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (18604304792971687735116122663587083291535325202688451520517840008490942232522336003048264997934192022276717865889731897570516727250051767414014912041542549229194224679 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS005G009082F01AtanSeries.hi) = N3.frac (18604304792971687735116122663587083291535325202688451520517840008490942232522336003048264997934192022276717865889731897570516727250051767414014912041542549229194224679) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G009082F01AtanShifted.lo = N3.frac (93021523964658606800163181378293976147035396520024633938402751084773873038331880904996271715699561241384605384220554676105283669368180463615897785633867408024784653117) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_3dc6799e39bed1d1
  have hBridge21 : q11EdgeS005G009082F01AtanShifted.hi = N3.frac (18604304792971687735116122663587083291535325202688451520517840008490942232522336003048264997934192022276717865889731897570516727250051767414014912041542549229194224679) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_76fb3b9a552bb892
  have hInt22 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (93021523964658606800163181378293976147035396520024633938402751084773873038331880904996271715699561241384605384220554676105283669368180463615897785633867408024784653117 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (93021523964658606800163181378293976147035396520024633938402751084773873038331880904996271715699561241384605384220554676105283669368180463615897785633867408024784653117 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS005G009082F01AtanSeries.lo) = q11EdgeS005G009082F01AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt27 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt28 : (18604304792971687735116122663587083291535325202688451520517840008490942232522336003048264997934192022276717865889731897570516727250051767414014912041542549229194224679 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (18604304792971687735116122663587083291535325202688451520517840008490942232522336003048264997934192022276717865889731897570516727250051767414014912041542549229194224679 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS005G009082F01AtanSeries.hi) = q11EdgeS005G009082F01AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G009082F01AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_c437220d1c3bdec8 : q11EdgeS005G009082F01AtanPositive.lo = N3.frac (50421965651601765124920276187883263328933269866755509139843754926785021175783015887898975437248520507283242576885318189435066366690361515120774447464274578426207362009) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G009082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bc09a747d76a969f : q11EdgeS005G009082F01AtanPositive.hi = N3.frac (252109828258208657501117400093502943440171516696070428552799329867671128577339024840726843506894754081089565489127312913929619332461727834435591621773917767843018912963) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G009082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082F01AtanPositive_exact : atanP q11EdgeS005G009082F01AtanMagnitude = q11EdgeS005G009082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G009082F01AtanMagnitude q11EdgeS005G009082F01AtanReduced q11EdgeS005G009082F01AtanShifted q11EdgeS005G009082F01AtanPositive
    q11EdgeS005G009082F01AtanReduced_exact q11EdgeS005G009082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G009082F01AtanMagnitude = N3.frac (427387853727165182861) (192589239018750000000) := by simp only [q11EdgeS005G009082F01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (192589239018750000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 192589239018750000000 < (427387853727165182861 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G009082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G009082F01AtanShifted.lo = N3.frac (93021523964658606800163181378293976147035396520024633938402751084773873038331880904996271715699561241384605384220554676105283669368180463615897785633867408024784653117) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_3dc6799e39bed1d1
  have hBridge24 : q11EdgeS005G009082F01AtanShifted.hi = N3.frac (18604304792971687735116122663587083291535325202688451520517840008490942232522336003048264997934192022276717865889731897570516727250051767414014912041542549229194224679) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_76fb3b9a552bb892
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt32 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) - (18604304792971687735116122663587083291535325202688451520517840008490942232522336003048264997934192022276717865889731897570516727250051767414014912041542549229194224679 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (50421965651601765124920276187883263328933269866755509139843754926785021175783015887898975437248520507283242576885318189435066366690361515120774447464274578426207362009 : Int) * 100000000000000000000 * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G009082F01AtanShifted.hi) = N3.frac (50421965651601765124920276187883263328933269866755509139843754926785021175783015887898975437248520507283242576885318189435066366690361515120774447464274578426207362009) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) - (93021523964658606800163181378293976147035396520024633938402751084773873038331880904996271715699561241384605384220554676105283669368180463615897785633867408024784653117 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (252109828258208657501117400093502943440171516696070428552799329867671128577339024840726843506894754081089565489127312913929619332461727834435591621773917767843018912963 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G009082F01AtanShifted.lo) = N3.frac (252109828258208657501117400093502943440171516696070428552799329867671128577339024840726843506894754081089565489127312913929619332461727834435591621773917767843018912963) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G009082F01AtanPositive.lo = N3.frac (50421965651601765124920276187883263328933269866755509139843754926785021175783015887898975437248520507283242576885318189435066366690361515120774447464274578426207362009) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c437220d1c3bdec8
  have hBridge46 : q11EdgeS005G009082F01AtanPositive.hi = N3.frac (252109828258208657501117400093502943440171516696070428552799329867671128577339024840726843506894754081089565489127312913929619332461727834435591621773917767843018912963) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_bc09a747d76a969f
  have hInt47 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (50421965651601765124920276187883263328933269866755509139843754926785021175783015887898975437248520507283242576885318189435066366690361515120774447464274578426207362009 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (50421965651601765124920276187883263328933269866755509139843754926785021175783015887898975437248520507283242576885318189435066366690361515120774447464274578426207362009 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G009082F01AtanShifted.hi) = q11EdgeS005G009082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (252109828258208657501117400093502943440171516696070428552799329867671128577339024840726843506894754081089565489127312913929619332461727834435591621773917767843018912963 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (252109828258208657501117400093502943440171516696070428552799329867671128577339024840726843506894754081089565489127312913929619332461727834435591621773917767843018912963 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G009082F01AtanShifted.lo) = q11EdgeS005G009082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G009082F01AtanValue_exact : atanI q11EdgeS005G009082F01AtanArgument = q11EdgeS005G009082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G009082F01AtanArgument q11EdgeS005G009082F01AtanMagnitude q11EdgeS005G009082F01AtanPositive q11EdgeS005G009082F01AtanValue
    q11EdgeS005G009082F01AtanMagnitude_exact q11EdgeS005G009082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G009082F01AtanArgument = N3.frac (427387853727165182861) (192589239018750000000) := by simp only [q11EdgeS005G009082F01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (192589239018750000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 192589239018750000000 ≤ (427387853727165182861 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G009082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G009082F01AtanPositive.lo = N3.frac (50421965651601765124920276187883263328933269866755509139843754926785021175783015887898975437248520507283242576885318189435066366690361515120774447464274578426207362009) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c437220d1c3bdec8
  have hBridge10 : q11EdgeS005G009082F01AtanPositive.hi = N3.frac (252109828258208657501117400093502943440171516696070428552799329867671128577339024840726843506894754081089565489127312913929619332461727834435591621773917767843018912963) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_bc09a747d76a969f
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1261609838533 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) ≤ (50421965651601765124920276187883263328933269866755509139843754926785021175783015887898975437248520507283242576885318189435066366690361515120774447464274578426207362009 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 33818620285260724516623980661352666941063155411701844292210253839194290484747510413194531079060393416614997544817914958568121822530673087112156647615428900630491561984 rfl
  have hInt13 : (50421965651601765124920276187883263328933269866755509139843754926785021175783015887898975437248520507283242576885318189435066366690361515120774447464274578426207362009 : Int) * 1099511627776 < ((1261609838533 : Int)+1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 10124868292546734877933534093657700634701095630905538673555597800282231382482596573780215299844292783664503740295760456533582572617308416519668657984571099369508438015 rfl
  have hBridge14 : (rdn q11EdgeS005G009082F01AtanPositive.lo) = N3.frac (1261609838533) 1099511627776 := root129_rdn_cert (1261609838533 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1261609838535 : Int)-1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) < (252109828258208657501117400093502943440171516696070428552799329867671128577339024840726843506894754081089565489127312913929619332461727834435591621773917767843018912963 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 169093130366927173459713919970616743560450471845508461630187594308545000932295742116555634261209240687377760286928001180817499296936478377672019629846193429902197260287 rfl
  have hInt17 : (252109828258208657501117400093502943440171516696070428552799329867671128577339024840726843506894754081089565489127312913929619332461727834435591621773917767843018912963 : Int) * 1099511627776 ≤ (1261609838535 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 50624312522110123513073653804435094318370783367528453198641663888837608403854792818318097633314190314019746138640375894691022678803429140487106898153806570097802739712 rfl
  have hBridge18 : (rup q11EdgeS005G009082F01AtanPositive.hi) = N3.frac (1261609838535) 1099511627776 := root129_rup_cert (1261609838535 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G009082F01AtanValue.lo = N3.frac (1261609838533) (1099511627776) := by simp only [q11EdgeS005G009082F01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G009082F01AtanValue.hi = N3.frac (1261609838535) (1099511627776) := by simp only [q11EdgeS005G009082F01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1261609838533 : Int) * 1099511627776 = (1261609838533 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G009082F01AtanPositive.lo) = q11EdgeS005G009082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1261609838535 : Int) * 1099511627776 = (1261609838535 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G009082F01AtanPositive.hi) = q11EdgeS005G009082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G009082F01 : EV := ⟨⟨((1502642237289 : Rat) / 1099511627776), ((1502642237295 : Rat) / 1099511627776)⟩, ⟨((561991705203 : Rat) / 549755813888), ((1123983410407 : Rat) / 1099511627776)⟩, ⟨((1261609838533 : Rat) / 1099511627776), ((1261609838535 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G009082F01AtU_exact : edge q11EdgeS005G009082F01U q11EdgeS005G009082Y = q11EdgeS005G009082F01 := by
  refine q11Edge082_exact q11EdgeS005G009082F01U q11EdgeS005G009082Y q11EdgeS005G009082F01LogArgument q11EdgeS005G009082F01AtanArgument q11EdgeS005G009082F01LogValue q11EdgeS005G009082F01AtanValue q11EdgeS005G009082F01
    q11EdgeS005G009082F01LogArgument_exact q11EdgeS005G009082F01AtanArgument_exact q11EdgeS005G009082F01LogValue_exact q11EdgeS005G009082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G009082F01U = N3.frac (427387853727165182861) (168657192715339445000) := by simp only [q11EdgeS005G009082F01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 168657192715339445000 ≤ (427387853727165182861 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G009082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (33731438543067889 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 33731438543067889 ≤ (38517847803750000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G009082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G009082F01LogValue.lo = N3.frac (561991705203) (274877906944) := by simp only [q11EdgeS005G009082F01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G009082F01LogValue.hi = N3.frac (1123983410407) (549755813888) := by simp only [q11EdgeS005G009082F01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (561991705203 : Int) * (549755813888 : Int) = (561991705203 : Int) * 2 * 274877906944 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082F01LogValue.lo) = N3.frac (561991705203) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (1123983410407 : Int) * (1099511627776 : Int) = (1123983410407 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082F01LogValue.hi) = N3.frac (1123983410407) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G009082F01AtanValue.lo = N3.frac (1261609838533) (1099511627776) := by simp only [q11EdgeS005G009082F01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G009082F01AtanValue.hi = N3.frac (1261609838535) (1099511627776) := by simp only [q11EdgeS005G009082F01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((561991705203 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (12235891315 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082F01LogValue.lo) - (1 : Rat)) = N3.frac (12235891315) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (168657192715339445000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (18544054449857340257633042432000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (427387853727165182861 : Int) * (12235891315 : Int) * (18544054449857340257633042432000 : Int) = (1045894265511342168107859350443 : Int) * 168657192715339445000 * 549755813888 := by decide +kernel
  have hBridge47 : (q11EdgeS005G009082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082F01LogValue.lo) - (1 : Rat))) = N3.frac (1045894265511342168107859350443) (18544054449857340257633042432000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (33731438543067889 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (2318006806232167532204130304 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (38517847803750000 : Int) * (1261609838533 : Int) * (2318006806232167532204130304 : Int) = (3037155984270481635743671875 : Int) * 33731438543067889 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G009082Y * q11EdgeS005G009082F01AtanValue.lo) = N3.frac (3037155984270481635743671875) (2318006806232167532204130304) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (18544054449857340257633042432000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2318006806232167532204130304 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (1426465726912103096741003264000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((1045894265511342168107859350443 : Int) * 2318006806232167532204130304 + (3037155984270481635743671875 : Int) * 18544054449857340257633042432000) * (1426465726912103096741003264000 : Int) = (1949472472282707327235171873111 : Int) * 18544054449857340257633042432000 * 2318006806232167532204130304 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G009082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G009082Y * q11EdgeS005G009082F01AtanValue.lo)) = N3.frac (1949472472282707327235171873111) (1426465726912103096741003264000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((1123983410407 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (24471782631 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082F01LogValue.hi) - (1 : Rat)) = N3.frac (24471782631) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (168657192715339445000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (185440544498573402576330424320000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (427387853727165182861 : Int) * (24471782631 : Int) * (185440544498573402576330424320000 : Int) = (10458942655540809534805758687291 : Int) * 168657192715339445000 * 1099511627776 := by decide +kernel
  have hBridge67 : (q11EdgeS005G009082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082F01LogValue.hi) - (1 : Rat))) = N3.frac (10458942655540809534805758687291) (185440544498573402576330424320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (33731438543067889 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (2318006806232167532204130304 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (38517847803750000 : Int) * (1261609838535 : Int) * (2318006806232167532204130304 : Int) = (3037155984275296366719140625 : Int) * 33731438543067889 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G009082Y * q11EdgeS005G009082F01AtanValue.hi) = N3.frac (3037155984275296366719140625) (2318006806232167532204130304) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (185440544498573402576330424320000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (2318006806232167532204130304 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (14264657269121030967410032640000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((10458942655540809534805758687291 : Int) * 2318006806232167532204130304 + (3037155984275296366719140625 : Int) * 185440544498573402576330424320000) * (14264657269121030967410032640000 : Int) = (19494724722889578374795154514407 : Int) * 185440544498573402576330424320000 * 2318006806232167532204130304 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G009082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G009082Y * q11EdgeS005G009082F01AtanValue.hi)) = N3.frac (19494724722889578374795154514407) (14264657269121030967410032640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1426465726912103096741003264000 : Nat) := by decide +kernel
  have hInt79 : (1502642237289 : Int) * 1426465726912103096741003264000 ≤ (1949472472282707327235171873111 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (1949472472282707327235171873111 : Int) * 1099511627776 < ((1502642237289 : Int)+1) * 1426465726912103096741003264000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G009082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G009082Y * q11EdgeS005G009082F01AtanValue.lo))) = N3.frac (1502642237289) 1099511627776 := root129_rdn_cert (1502642237289 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (14264657269121030967410032640000 : Nat) := by decide +kernel
  have hInt83 : ((1502642237295 : Int)-1) * 14264657269121030967410032640000 < (19494724722889578374795154514407 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (19494724722889578374795154514407 : Int) * 1099511627776 ≤ (1502642237295 : Int) * 14264657269121030967410032640000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G009082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G009082Y * q11EdgeS005G009082F01AtanValue.hi))) = N3.frac (1502642237295) 1099511627776 := root129_rup_cert (1502642237295 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G009082F01.g.lo = N3.frac (1502642237289) (1099511627776) := by simp only [q11EdgeS005G009082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1502642237289 : Int) * 1099511627776 = (1502642237289 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G009082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G009082Y * q11EdgeS005G009082F01AtanValue.lo))) = q11EdgeS005G009082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G009082F01.g.hi = N3.frac (1502642237295) (1099511627776) := by simp only [q11EdgeS005G009082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (1502642237295 : Int) * 1099511627776 = (1502642237295 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G009082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G009082Y * q11EdgeS005G009082F01AtanValue.hi))) = q11EdgeS005G009082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G009082F01.l.lo = N3.frac (561991705203) (549755813888) := by simp only [q11EdgeS005G009082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (561991705203 : Int) * 549755813888 = (561991705203 : Int) * 549755813888 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082F01LogValue.lo) = q11EdgeS005G009082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G009082F01.l.hi = N3.frac (1123983410407) (1099511627776) := by simp only [q11EdgeS005G009082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1123983410407 : Int) * 1099511627776 = (1123983410407 : Int) * 1099511627776 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082F01LogValue.hi) = q11EdgeS005G009082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G009082F01.a.lo = N3.frac (1261609838533) (1099511627776) := by simp only [q11EdgeS005G009082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1261609838533 : Int) * 1099511627776 = (1261609838533 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G009082F01AtanValue.lo = q11EdgeS005G009082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G009082F01.a.hi = N3.frac (1261609838535) (1099511627776) := by simp only [q11EdgeS005G009082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (1261609838535 : Int) * 1099511627776 = (1261609838535 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G009082F01AtanValue.hi = q11EdgeS005G009082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G009082F01_exact : edge (q11EdgeS005G009082X + frequencyEdge 1) q11EdgeS005G009082Y = q11EdgeS005G009082F01 := by
  rw [q11EdgeS005G009082F01U_exact]
  exact q11EdgeS005G009082F01AtU_exact

end Li2Lean.P0.Q11Data
end
