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

def q11EdgeS005G009082P02U : Rat := ((90073468296486292861 : Rat) / 168657192715339445000)
def q11EdgeS005G009082P02LogArgument : Rat := ((45203844676779338775663508250458659565321 : Rat) / 28445248654619148752787401572908025000000)
def q11EdgeS005G009082P02AtanArgument : Rat := ((90073468296486292861 : Rat) / 192589239018750000000)
theorem q11EdgeS005G009082P02U_exact : q11EdgeS005G009082X - pinnedEdge 2 = q11EdgeS005G009082P02U := by
  have hBridge1 : q11EdgeS005G009082X = N3.frac (174402064654156015361) (168657192715339445000) := by simp only [q11EdgeS005G009082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (168657192715339445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (168657192715339445000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((174402064654156015361 : Int) * 32 - (16 : Int) * 168657192715339445000) * (168657192715339445000 : Int) = (90073468296486292861 : Int) * 168657192715339445000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G009082X - pinnedEdge 2) = N3.frac (90073468296486292861) (168657192715339445000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G009082P02U = N3.frac (90073468296486292861) (168657192715339445000) := by simp only [q11EdgeS005G009082P02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (168657192715339445000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (168657192715339445000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (90073468296486292861 : Int) * 168657192715339445000 = (90073468296486292861 : Int) * 168657192715339445000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G009082X - pinnedEdge 2) = q11EdgeS005G009082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G009082P02LogArgument_exact : q11EdgeS005G009082P02U ^ 2 + q11EdgeS005G009082Y ^ 2 = q11EdgeS005G009082P02LogArgument := by
  have hBridge1 : q11EdgeS005G009082P02U = N3.frac (90073468296486292861) (168657192715339445000) := by simp only [q11EdgeS005G009082P02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (168657192715339445000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (168657192715339445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (28445248654619148752787401572908025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (90073468296486292861 : Int) * (90073468296486292861 : Int) * (28445248654619148752787401572908025000000 : Int) = (8113229690958121312811945750458659565321 : Int) * 168657192715339445000 * 168657192715339445000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G009082P02U * q11EdgeS005G009082P02U) = N3.frac (8113229690958121312811945750458659565321) (28445248654619148752787401572908025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082P02U ^ 2) = (q11EdgeS005G009082P02U * q11EdgeS005G009082P02U) := pow_two q11EdgeS005G009082P02U
  have hBridge8 : (q11EdgeS005G009082P02U ^ 2) = N3.frac (8113229690958121312811945750458659565321) (28445248654619148752787401572908025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((8113229690958121312811945750458659565321 : Int) * 1137809946184765950111496062916321 + (1483624599432848698514062500000000 : Int) * 28445248654619148752787401572908025000000) * (28445248654619148752787401572908025000000 : Int) = (45203844676779338775663508250458659565321 : Int) * 28445248654619148752787401572908025000000 * 1137809946184765950111496062916321 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G009082P02U ^ 2) + (q11EdgeS005G009082Y ^ 2)) = N3.frac (45203844676779338775663508250458659565321) (28445248654619148752787401572908025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G009082P02LogArgument = N3.frac (45203844676779338775663508250458659565321) (28445248654619148752787401572908025000000) := by simp only [q11EdgeS005G009082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (28445248654619148752787401572908025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (28445248654619148752787401572908025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (45203844676779338775663508250458659565321 : Int) * 28445248654619148752787401572908025000000 = (45203844676779338775663508250458659565321 : Int) * 28445248654619148752787401572908025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G009082P02U ^ 2) + (q11EdgeS005G009082Y ^ 2)) = q11EdgeS005G009082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G009082P02AtanArgument_exact : q11EdgeS005G009082P02U / q11EdgeS005G009082Y = q11EdgeS005G009082P02AtanArgument := by
  have hBridge1 : q11EdgeS005G009082P02U = N3.frac (90073468296486292861) (168657192715339445000) := by simp only [q11EdgeS005G009082P02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G009082Y = N3.frac (38517847803750000) (33731438543067889) := by simp only [q11EdgeS005G009082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (168657192715339445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (33731438543067889 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (192589239018750000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (38517847803750000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (90073468296486292861 : Int) * 33731438543067889 * (192589239018750000000 : Int) = (90073468296486292861 : Int) * 168657192715339445000 * (38517847803750000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G009082P02U / q11EdgeS005G009082Y) = N3.frac (90073468296486292861) (192589239018750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G009082P02AtanArgument = N3.frac (90073468296486292861) (192589239018750000000) := by simp only [q11EdgeS005G009082P02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (192589239018750000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (192589239018750000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (90073468296486292861 : Int) * 192589239018750000000 = (90073468296486292861 : Int) * 192589239018750000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G009082P02U / q11EdgeS005G009082Y) = q11EdgeS005G009082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G009082P02LogK : Int := 1
def q11EdgeS005G009082P02LogDown : Rat := ((436822977413 : Rat) / 549755813888)
def q11EdgeS005G009082P02LogUp : Rat := ((873645954827 : Rat) / 1099511627776)
def q11EdgeS005G009082P02LogY : Rat := ((-112932836475 : Rat) / 986578791301)
theorem q11EdgeS005G009082P02LogK_exact : logRed q11EdgeS005G009082P02LogArgument = q11EdgeS005G009082P02LogK := by
  have hBridge1 : q11EdgeS005G009082P02LogArgument = N3.frac (45203844676779338775663508250458659565321) (28445248654619148752787401572908025000000) := by simp only [q11EdgeS005G009082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (28445248654619148752787401572908025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-11991158355884229210440061405180872070919 : Int) * 45203844676779338775663508250458659565321 + (19055782088444985713680782077980778483105 : Int) * 28445248654619148752787401572908025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G009082P02LogArgument.num = (45203844676779338775663508250458659565321 : Int) ∧ q11EdgeS005G009082P02LogArgument.den = (28445248654619148752787401572908025000000 : Nat) := N3.canonical hInt2 (-11991158355884229210440061405180872070919) (19055782088444985713680782077980778483105) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 135 ≤ 45203844676779338775663508250458659565321 := by decide +kernel
  have hInt6 : (45203844676779338775663508250458659565321 : Nat) < 2 ^ (135 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 45203844676779338775663508250458659565321 = 135 := N3.log2 hInt5 hInt6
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
  have hInt21 : (45203844676779338775663508250458659565321 : Int) * 1 * (56890497309238297505574803145816050000000 : Int) = (45203844676779338775663508250458659565321 : Int) * 28445248654619148752787401572908025000000 * (2 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G009082P02LogArgument / pow2z (1 : Int)) = N3.frac (45203844676779338775663508250458659565321) (56890497309238297505574803145816050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (45203844676779338775663508250458659565321 : Int) * 3 ≤ (4 : Int) * 56890497309238297505574803145816050000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G009082P02LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (56890497309238297505574803145816050000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 56890497309238297505574803145816050000000 ≤ (45203844676779338775663508250458659565321 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G009082P02LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (135 : Int) - 134 = 1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G009082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G009082P02LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 45203844676779338775663508250458659565321 : Int) - (Nat.log2 28445248654619148752787401572908025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G009082P02LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS005G009082P02LogDown_exact : rdn (q11EdgeS005G009082P02LogArgument / pow2z q11EdgeS005G009082P02LogK) = q11EdgeS005G009082P02LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G009082P02LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G009082P02LogK]
  have hBridge8 : pow2z q11EdgeS005G009082P02LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G009082P02LogArgument = N3.frac (45203844676779338775663508250458659565321) (28445248654619148752787401572908025000000) := by simp only [q11EdgeS005G009082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (28445248654619148752787401572908025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (56890497309238297505574803145816050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (45203844676779338775663508250458659565321 : Int) * 1 * (56890497309238297505574803145816050000000 : Int) = (45203844676779338775663508250458659565321 : Int) * 28445248654619148752787401572908025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G009082P02LogArgument / pow2z q11EdgeS005G009082P02LogK) = N3.frac (45203844676779338775663508250458659565321) (56890497309238297505574803145816050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (56890497309238297505574803145816050000000 : Nat) := by decide +kernel
  have hInt17 : (873645954826 : Int) * 56890497309238297505574803145816050000000 ≤ (45203844676779338775663508250458659565321 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (45203844676779338775663508250458659565321 : Int) * 1099511627776 < ((873645954826 : Int)+1) * 56890497309238297505574803145816050000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G009082P02LogArgument / pow2z q11EdgeS005G009082P02LogK)) = N3.frac (873645954826) 1099511627776 := root129_rdn_cert (873645954826 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G009082P02LogDown = N3.frac (436822977413) (549755813888) := by simp only [q11EdgeS005G009082P02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (873645954826 : Int) * 549755813888 = (436822977413 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G009082P02LogArgument / pow2z q11EdgeS005G009082P02LogK)) = q11EdgeS005G009082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G009082P02LogUp_exact : rup (q11EdgeS005G009082P02LogArgument / pow2z q11EdgeS005G009082P02LogK) = q11EdgeS005G009082P02LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G009082P02LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G009082P02LogK]
  have hBridge8 : pow2z q11EdgeS005G009082P02LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G009082P02LogArgument = N3.frac (45203844676779338775663508250458659565321) (28445248654619148752787401572908025000000) := by simp only [q11EdgeS005G009082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (28445248654619148752787401572908025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (56890497309238297505574803145816050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (45203844676779338775663508250458659565321 : Int) * 1 * (56890497309238297505574803145816050000000 : Int) = (45203844676779338775663508250458659565321 : Int) * 28445248654619148752787401572908025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G009082P02LogArgument / pow2z q11EdgeS005G009082P02LogK) = N3.frac (45203844676779338775663508250458659565321) (56890497309238297505574803145816050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (56890497309238297505574803145816050000000 : Nat) := by decide +kernel
  have hInt17 : ((873645954827 : Int)-1) * 56890497309238297505574803145816050000000 < (45203844676779338775663508250458659565321 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (45203844676779338775663508250458659565321 : Int) * 1099511627776 ≤ (873645954827 : Int) * 56890497309238297505574803145816050000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G009082P02LogArgument / pow2z q11EdgeS005G009082P02LogK)) = N3.frac (873645954827) 1099511627776 := root129_rup_cert (873645954827 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G009082P02LogUp = N3.frac (873645954827) (1099511627776) := by simp only [q11EdgeS005G009082P02LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (873645954827 : Int) * 1099511627776 = (873645954827 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G009082P02LogArgument / pow2z q11EdgeS005G009082P02LogK)) = q11EdgeS005G009082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G009082P02LogY_exact : logCoordinate q11EdgeS005G009082P02LogDown = q11EdgeS005G009082P02LogY := by
  have hBridge1 : q11EdgeS005G009082P02LogDown = N3.frac (436822977413) (549755813888) := by simp only [q11EdgeS005G009082P02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((436822977413 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-112932836475 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G009082P02LogDown - (1 : Rat)) = N3.frac (-112932836475) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((436822977413 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (986578791301 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G009082P02LogDown + (1 : Rat)) = N3.frac (986578791301) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (986578791301 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (986578791301 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-112932836475 : Int) * 549755813888 * (986578791301 : Int) = (-112932836475 : Int) * 549755813888 * (986578791301 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G009082P02LogDown - (1 : Rat)) / (q11EdgeS005G009082P02LogDown + (1 : Rat))) = N3.frac (-112932836475) (986578791301) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G009082P02LogDown = ((q11EdgeS005G009082P02LogDown - (1 : Rat)) / (q11EdgeS005G009082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G009082P02LogDown = N3.frac (-112932836475) (986578791301) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G009082P02LogY = N3.frac (-112932836475) (986578791301) := by simp only [q11EdgeS005G009082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (986578791301 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (986578791301 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-112932836475 : Int) * 986578791301 = (-112932836475 : Int) * 986578791301 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G009082P02LogDown = q11EdgeS005G009082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G009082P02LogH0 : Rat := ((67564134006216313580747645497058734582900917463949886510780997957322906572309908141437962536618128916525659755158252075452 : Rat) / 67267993912405212590021968287130216519495112524070286834800934742035392900284669060112526545263007075691644789626415151077)
def q11EdgeS005G009082P02LogH1 : Rat := ((69659121308471143539784235626656392043312358658859149920334358058849914206861134042468317936172877 : Rat) / 207331925357780504974699244755024839082878634591119148108341977889159249105442375668218601201242631)
def q11EdgeS005G009082P02LogH2 : Rat := ((71675163948469274845660153807181203828417800004086293166251926696016627552 : Rat) / 355018823237263175858900026277372210628556994340144391729057827720517653385)
def q11EdgeS005G009082P02LogH3 : Rat := ((10528594705309407343289328820402989807513667024711 : Rat) / 72948745140107559593523409439460477620392572500477)
def q11EdgeS005G009082P02LogH4 : Rat := ((10821499255882965059829236 : Rat) / 96360433433049269213987499)
def q11EdgeS005G009082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G009082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G009082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G009082P02LogP1 : Rat := ((12753825554289090425625 : Rat) / 973337711444942113272601)
def q11EdgeS005G009082P02LogP2 : Rat := ((162660066269237424631589296116688043656640625 : Rat) / 947386300520877397318485836876110098966137305201)
def q11EdgeS005G009082P02LogP3 : Rat := ((2074538109846957178149477153376813945468898311125578069638916015625 : Rat) / 922126813603280976256883185136031715918329855428946472023526825248097801)
def q11EdgeS005G009082P02LogP4 : Rat := ((26458297158712710592977472004718768388965714342162879440545935669914068402270660400390625 : Rat) / 897540802414634220669693700238202766592548201693156485317497739779910169287629331897050221650401)
def q11EdgeS005G009082P02LogP5 : Rat := ((337444506425764602492247561082523140380479009968933125351764011758333140998162827780545613638630008697509765625 : Rat) / 873610310550717046623661925806885928824611850961951777075336814831628479224476221559902942146272819164826555709433963001)
def q11EdgeS005G009082P02LogP6 : Rat := ((4303708369207385767241721367829002313777097280503904341661710587376088622111228172372125780513101832019060659148936331272125244140625 : Rat) / 850317860366140097322524657959013848693078539236852605246260531382332453331151146504076585495009426614339696611915374406070676155576168861035601)
theorem q11EdgeS005G009082P02LogH6_exact : hsum (q11EdgeS005G009082P02LogY ^ 2) 6 0 = q11EdgeS005G009082P02LogH6 := by
  have hBridge1 : q11EdgeS005G009082P02LogY = N3.frac (-112932836475) (986578791301) := by simp only [q11EdgeS005G009082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (986578791301 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (986578791301 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (973337711444942113272601 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-112932836475 : Int) * (-112932836475 : Int) * (973337711444942113272601 : Int) = (12753825554289090425625 : Int) * 986578791301 * 986578791301 := by decide +kernel
  have hBridge6 : (q11EdgeS005G009082P02LogY * q11EdgeS005G009082P02LogY) = N3.frac (12753825554289090425625) (973337711444942113272601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082P02LogY ^ 2) = (q11EdgeS005G009082P02LogY * q11EdgeS005G009082P02LogY) := pow_two q11EdgeS005G009082P02LogY
  have hBridge8 : (q11EdgeS005G009082P02LogY ^ 2) = N3.frac (12753825554289090425625) (973337711444942113272601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G009082P02LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G009082P02LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G009082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G009082P02LogH5_exact : hsum (q11EdgeS005G009082P02LogY ^ 2) 5 1 = q11EdgeS005G009082P02LogH5 := by
  have hBridge1 : q11EdgeS005G009082P02LogY = N3.frac (-112932836475) (986578791301) := by simp only [q11EdgeS005G009082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (986578791301 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (986578791301 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (973337711444942113272601 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-112932836475 : Int) * (-112932836475 : Int) * (973337711444942113272601 : Int) = (12753825554289090425625 : Int) * 986578791301 * 986578791301 := by decide +kernel
  have hBridge6 : (q11EdgeS005G009082P02LogY * q11EdgeS005G009082P02LogY) = N3.frac (12753825554289090425625) (973337711444942113272601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082P02LogY ^ 2) = (q11EdgeS005G009082P02LogY * q11EdgeS005G009082P02LogY) := pow_two q11EdgeS005G009082P02LogY
  have hBridge8 : (q11EdgeS005G009082P02LogY ^ 2) = N3.frac (12753825554289090425625) (973337711444942113272601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G009082P02LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G009082P02LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G009082P02LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G009082P02LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (973337711444942113272601 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (12753825554289090425625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 973337711444942113272601 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G009082P02LogY ^ 2) * q11EdgeS005G009082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G009082P02LogY ^ 2) * q11EdgeS005G009082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G009082P02LogY ^ 2) * q11EdgeS005G009082P02LogH6)) = q11EdgeS005G009082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G009082P02LogY ^ 2) 5 0 q11EdgeS005G009082P02LogH6 q11EdgeS005G009082P02LogH5 q11EdgeS005G009082P02LogH6_exact hBridge32
theorem q11EdgeS005G009082P02LogH4_exact : hsum (q11EdgeS005G009082P02LogY ^ 2) 4 2 = q11EdgeS005G009082P02LogH4 := by
  have hBridge1 : q11EdgeS005G009082P02LogY = N3.frac (-112932836475) (986578791301) := by simp only [q11EdgeS005G009082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (986578791301 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (986578791301 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (973337711444942113272601 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-112932836475 : Int) * (-112932836475 : Int) * (973337711444942113272601 : Int) = (12753825554289090425625 : Int) * 986578791301 * 986578791301 := by decide +kernel
  have hBridge6 : (q11EdgeS005G009082P02LogY * q11EdgeS005G009082P02LogY) = N3.frac (12753825554289090425625) (973337711444942113272601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082P02LogY ^ 2) = (q11EdgeS005G009082P02LogY * q11EdgeS005G009082P02LogY) := pow_two q11EdgeS005G009082P02LogY
  have hBridge8 : (q11EdgeS005G009082P02LogY ^ 2) = N3.frac (12753825554289090425625) (973337711444942113272601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G009082P02LogH4 = N3.frac (10821499255882965059829236) (96360433433049269213987499) := by simp only [q11EdgeS005G009082P02LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G009082P02LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G009082P02LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (973337711444942113272601 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (10706714825894363245998611 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (12753825554289090425625 : Int) * (1 : Int) * (10706714825894363245998611 : Int) = (12753825554289090425625 : Int) * 973337711444942113272601 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G009082P02LogY ^ 2) * q11EdgeS005G009082P02LogH5) = N3.frac (12753825554289090425625) (10706714825894363245998611) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (10706714825894363245998611 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (96360433433049269213987499 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 10706714825894363245998611 + (12753825554289090425625 : Int) * 9) * (96360433433049269213987499 : Int) = (10821499255882965059829236 : Int) * 9 * 10706714825894363245998611 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G009082P02LogY ^ 2) * q11EdgeS005G009082P02LogH5)) = N3.frac (10821499255882965059829236) (96360433433049269213987499) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (96360433433049269213987499 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (96360433433049269213987499 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (10821499255882965059829236 : Int) * 96360433433049269213987499 = (10821499255882965059829236 : Int) * 96360433433049269213987499 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G009082P02LogY ^ 2) * q11EdgeS005G009082P02LogH5)) = q11EdgeS005G009082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G009082P02LogY ^ 2) 4 1 q11EdgeS005G009082P02LogH5 q11EdgeS005G009082P02LogH4 q11EdgeS005G009082P02LogH5_exact hBridge32
theorem q11EdgeS005G009082P02LogH3_exact : hsum (q11EdgeS005G009082P02LogY ^ 2) 3 3 = q11EdgeS005G009082P02LogH3 := by
  have hBridge1 : q11EdgeS005G009082P02LogY = N3.frac (-112932836475) (986578791301) := by simp only [q11EdgeS005G009082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (986578791301 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (986578791301 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (973337711444942113272601 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-112932836475 : Int) * (-112932836475 : Int) * (973337711444942113272601 : Int) = (12753825554289090425625 : Int) * 986578791301 * 986578791301 := by decide +kernel
  have hBridge6 : (q11EdgeS005G009082P02LogY * q11EdgeS005G009082P02LogY) = N3.frac (12753825554289090425625) (973337711444942113272601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082P02LogY ^ 2) = (q11EdgeS005G009082P02LogY * q11EdgeS005G009082P02LogY) := pow_two q11EdgeS005G009082P02LogY
  have hBridge8 : (q11EdgeS005G009082P02LogY ^ 2) = N3.frac (12753825554289090425625) (973337711444942113272601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G009082P02LogH3 = N3.frac (10528594705309407343289328820402989807513667024711) (72948745140107559593523409439460477620392572500477) := by simp only [q11EdgeS005G009082P02LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G009082P02LogH4 = N3.frac (10821499255882965059829236) (96360433433049269213987499) := by simp only [q11EdgeS005G009082P02LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (973337711444942113272601 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (96360433433049269213987499 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (10421249305729651370503344205637211088627510357211 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (12753825554289090425625 : Int) * (10821499255882965059829236 : Int) * (10421249305729651370503344205637211088627510357211 : Int) = (15335057082822281826569230680825531269450952500 : Int) * 973337711444942113272601 * 96360433433049269213987499 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G009082P02LogY ^ 2) * q11EdgeS005G009082P02LogH4) = N3.frac (15335057082822281826569230680825531269450952500) (10421249305729651370503344205637211088627510357211) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (10421249305729651370503344205637211088627510357211 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (72948745140107559593523409439460477620392572500477 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 10421249305729651370503344205637211088627510357211 + (15335057082822281826569230680825531269450952500 : Int) * 7) * (72948745140107559593523409439460477620392572500477 : Int) = (10528594705309407343289328820402989807513667024711 : Int) * 7 * 10421249305729651370503344205637211088627510357211 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G009082P02LogY ^ 2) * q11EdgeS005G009082P02LogH4)) = N3.frac (10528594705309407343289328820402989807513667024711) (72948745140107559593523409439460477620392572500477) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (72948745140107559593523409439460477620392572500477 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (72948745140107559593523409439460477620392572500477 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (10528594705309407343289328820402989807513667024711 : Int) * 72948745140107559593523409439460477620392572500477 = (10528594705309407343289328820402989807513667024711 : Int) * 72948745140107559593523409439460477620392572500477 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G009082P02LogY ^ 2) * q11EdgeS005G009082P02LogH4)) = q11EdgeS005G009082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G009082P02LogY ^ 2) 3 2 q11EdgeS005G009082P02LogH4 q11EdgeS005G009082P02LogH3 q11EdgeS005G009082P02LogH4_exact hBridge32
theorem q11EdgeS005G009082P02LogH2_exact : hsum (q11EdgeS005G009082P02LogY ^ 2) 2 4 = q11EdgeS005G009082P02LogH2 := by
  have hBridge1 : q11EdgeS005G009082P02LogY = N3.frac (-112932836475) (986578791301) := by simp only [q11EdgeS005G009082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (986578791301 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (986578791301 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (973337711444942113272601 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-112932836475 : Int) * (-112932836475 : Int) * (973337711444942113272601 : Int) = (12753825554289090425625 : Int) * 986578791301 * 986578791301 := by decide +kernel
  have hBridge6 : (q11EdgeS005G009082P02LogY * q11EdgeS005G009082P02LogY) = N3.frac (12753825554289090425625) (973337711444942113272601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082P02LogY ^ 2) = (q11EdgeS005G009082P02LogY * q11EdgeS005G009082P02LogY) := pow_two q11EdgeS005G009082P02LogY
  have hBridge8 : (q11EdgeS005G009082P02LogY ^ 2) = N3.frac (12753825554289090425625) (973337711444942113272601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G009082P02LogH2 = N3.frac (71675163948469274845660153807181203828417800004086293166251926696016627552) (355018823237263175858900026277372210628556994340144391729057827720517653385) := by simp only [q11EdgeS005G009082P02LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G009082P02LogH3 = N3.frac (10528594705309407343289328820402989807513667024711) (72948745140107559593523409439460477620392572500477) := by simp only [q11EdgeS005G009082P02LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (973337711444942113272601 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (72948745140107559593523409439460477620392572500477 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (71003764647452635171780005255474442125711398868028878345811565544103530677 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (12753825554289090425625 : Int) * (10528594705309407343289328820402989807513667024711 : Int) * (71003764647452635171780005255474442125711398868028878345811565544103530677 : Int) = (134279860203327934776029710341352340541280227211482964088072230382619375 : Int) * 973337711444942113272601 * 72948745140107559593523409439460477620392572500477 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G009082P02LogY ^ 2) * q11EdgeS005G009082P02LogH3) = N3.frac (134279860203327934776029710341352340541280227211482964088072230382619375) (71003764647452635171780005255474442125711398868028878345811565544103530677) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (71003764647452635171780005255474442125711398868028878345811565544103530677 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (355018823237263175858900026277372210628556994340144391729057827720517653385 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 71003764647452635171780005255474442125711398868028878345811565544103530677 + (134279860203327934776029710341352340541280227211482964088072230382619375 : Int) * 5) * (355018823237263175858900026277372210628556994340144391729057827720517653385 : Int) = (71675163948469274845660153807181203828417800004086293166251926696016627552 : Int) * 5 * 71003764647452635171780005255474442125711398868028878345811565544103530677 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G009082P02LogY ^ 2) * q11EdgeS005G009082P02LogH3)) = N3.frac (71675163948469274845660153807181203828417800004086293166251926696016627552) (355018823237263175858900026277372210628556994340144391729057827720517653385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (355018823237263175858900026277372210628556994340144391729057827720517653385 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (355018823237263175858900026277372210628556994340144391729057827720517653385 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (71675163948469274845660153807181203828417800004086293166251926696016627552 : Int) * 355018823237263175858900026277372210628556994340144391729057827720517653385 = (71675163948469274845660153807181203828417800004086293166251926696016627552 : Int) * 355018823237263175858900026277372210628556994340144391729057827720517653385 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G009082P02LogY ^ 2) * q11EdgeS005G009082P02LogH3)) = q11EdgeS005G009082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G009082P02LogY ^ 2) 2 3 q11EdgeS005G009082P02LogH3 q11EdgeS005G009082P02LogH2 q11EdgeS005G009082P02LogH3_exact hBridge32
theorem q11EdgeS005G009082P02LogH1_exact : hsum (q11EdgeS005G009082P02LogY ^ 2) 1 5 = q11EdgeS005G009082P02LogH1 := by
  have hBridge1 : q11EdgeS005G009082P02LogY = N3.frac (-112932836475) (986578791301) := by simp only [q11EdgeS005G009082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (986578791301 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (986578791301 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (973337711444942113272601 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-112932836475 : Int) * (-112932836475 : Int) * (973337711444942113272601 : Int) = (12753825554289090425625 : Int) * 986578791301 * 986578791301 := by decide +kernel
  have hBridge6 : (q11EdgeS005G009082P02LogY * q11EdgeS005G009082P02LogY) = N3.frac (12753825554289090425625) (973337711444942113272601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082P02LogY ^ 2) = (q11EdgeS005G009082P02LogY * q11EdgeS005G009082P02LogY) := pow_two q11EdgeS005G009082P02LogY
  have hBridge8 : (q11EdgeS005G009082P02LogY ^ 2) = N3.frac (12753825554289090425625) (973337711444942113272601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G009082P02LogH1 = N3.frac (69659121308471143539784235626656392043312358658859149920334358058849914206861134042468317936172877) (207331925357780504974699244755024839082878634591119148108341977889159249105442375668218601201242631) := by simp only [q11EdgeS005G009082P02LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G009082P02LogH2 = N3.frac (71675163948469274845660153807181203828417800004086293166251926696016627552) (355018823237263175858900026277372210628556994340144391729057827720517653385) := by simp only [q11EdgeS005G009082P02LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (973337711444942113272601 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (355018823237263175858900026277372210628556994340144391729057827720517653385 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (69110641785926834991566414918341613027626211530373049369447325963053083035147458556072867067080877 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (12753825554289090425625 : Int) * (71675163948469274845660153807181203828417800004086293166251926696016627552 : Int) * (69110641785926834991566414918341613027626211530373049369447325963053083035147458556072867067080877 : Int) = (182826507514769516072606902771593005228715709495366850295677365265610390571225162131816956364000 : Int) * 973337711444942113272601 * 355018823237263175858900026277372210628556994340144391729057827720517653385 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G009082P02LogY ^ 2) * q11EdgeS005G009082P02LogH2) = N3.frac (182826507514769516072606902771593005228715709495366850295677365265610390571225162131816956364000) (69110641785926834991566414918341613027626211530373049369447325963053083035147458556072867067080877) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (69110641785926834991566414918341613027626211530373049369447325963053083035147458556072867067080877 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (207331925357780504974699244755024839082878634591119148108341977889159249105442375668218601201242631 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 69110641785926834991566414918341613027626211530373049369447325963053083035147458556072867067080877 + (182826507514769516072606902771593005228715709495366850295677365265610390571225162131816956364000 : Int) * 3) * (207331925357780504974699244755024839082878634591119148108341977889159249105442375668218601201242631 : Int) = (69659121308471143539784235626656392043312358658859149920334358058849914206861134042468317936172877 : Int) * 3 * 69110641785926834991566414918341613027626211530373049369447325963053083035147458556072867067080877 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G009082P02LogY ^ 2) * q11EdgeS005G009082P02LogH2)) = N3.frac (69659121308471143539784235626656392043312358658859149920334358058849914206861134042468317936172877) (207331925357780504974699244755024839082878634591119148108341977889159249105442375668218601201242631) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (207331925357780504974699244755024839082878634591119148108341977889159249105442375668218601201242631 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (207331925357780504974699244755024839082878634591119148108341977889159249105442375668218601201242631 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (69659121308471143539784235626656392043312358658859149920334358058849914206861134042468317936172877 : Int) * 207331925357780504974699244755024839082878634591119148108341977889159249105442375668218601201242631 = (69659121308471143539784235626656392043312358658859149920334358058849914206861134042468317936172877 : Int) * 207331925357780504974699244755024839082878634591119148108341977889159249105442375668218601201242631 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G009082P02LogY ^ 2) * q11EdgeS005G009082P02LogH2)) = q11EdgeS005G009082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G009082P02LogY ^ 2) 1 4 q11EdgeS005G009082P02LogH2 q11EdgeS005G009082P02LogH1 q11EdgeS005G009082P02LogH2_exact hBridge32
theorem q11EdgeS005G009082P02LogH0_exact : hsum (q11EdgeS005G009082P02LogY ^ 2) 0 6 = q11EdgeS005G009082P02LogH0 := by
  have hBridge1 : q11EdgeS005G009082P02LogY = N3.frac (-112932836475) (986578791301) := by simp only [q11EdgeS005G009082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (986578791301 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (986578791301 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (973337711444942113272601 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-112932836475 : Int) * (-112932836475 : Int) * (973337711444942113272601 : Int) = (12753825554289090425625 : Int) * 986578791301 * 986578791301 := by decide +kernel
  have hBridge6 : (q11EdgeS005G009082P02LogY * q11EdgeS005G009082P02LogY) = N3.frac (12753825554289090425625) (973337711444942113272601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082P02LogY ^ 2) = (q11EdgeS005G009082P02LogY * q11EdgeS005G009082P02LogY) := pow_two q11EdgeS005G009082P02LogY
  have hBridge8 : (q11EdgeS005G009082P02LogY ^ 2) = N3.frac (12753825554289090425625) (973337711444942113272601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G009082P02LogH0 = N3.frac (67564134006216313580747645497058734582900917463949886510780997957322906572309908141437962536618128916525659755158252075452) (67267993912405212590021968287130216519495112524070286834800934742035392900284669060112526545263007075691644789626415151077) := by simp only [q11EdgeS005G009082P02LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G009082P02LogH1 = N3.frac (69659121308471143539784235626656392043312358658859149920334358058849914206861134042468317936172877) (207331925357780504974699244755024839082878634591119148108341977889159249105442375668218601201242631) := by simp only [q11EdgeS005G009082P02LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (973337711444942113272601 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (207331925357780504974699244755024839082878634591119148108341977889159249105442375668218601201242631 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (67267993912405212590021968287130216519495112524070286834800934742035392900284669060112526545263007075691644789626415151077 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (12753825554289090425625 : Int) * (69659121308471143539784235626656392043312358658859149920334358058849914206861134042468317936172877 : Int) * (67267993912405212590021968287130216519495112524070286834800934742035392900284669060112526545263007075691644789626415151077 : Int) = (296140093811100990725677209928518063405804939879599675980063215287513672025239081325435991355121840834014965531836924375 : Int) * 973337711444942113272601 * 207331925357780504974699244755024839082878634591119148108341977889159249105442375668218601201242631 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G009082P02LogY ^ 2) * q11EdgeS005G009082P02LogH1) = N3.frac (296140093811100990725677209928518063405804939879599675980063215287513672025239081325435991355121840834014965531836924375) (67267993912405212590021968287130216519495112524070286834800934742035392900284669060112526545263007075691644789626415151077) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (67267993912405212590021968287130216519495112524070286834800934742035392900284669060112526545263007075691644789626415151077 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (67267993912405212590021968287130216519495112524070286834800934742035392900284669060112526545263007075691644789626415151077 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 67267993912405212590021968287130216519495112524070286834800934742035392900284669060112526545263007075691644789626415151077 + (296140093811100990725677209928518063405804939879599675980063215287513672025239081325435991355121840834014965531836924375 : Int) * 1) * (67267993912405212590021968287130216519495112524070286834800934742035392900284669060112526545263007075691644789626415151077 : Int) = (67564134006216313580747645497058734582900917463949886510780997957322906572309908141437962536618128916525659755158252075452 : Int) * 1 * 67267993912405212590021968287130216519495112524070286834800934742035392900284669060112526545263007075691644789626415151077 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G009082P02LogY ^ 2) * q11EdgeS005G009082P02LogH1)) = N3.frac (67564134006216313580747645497058734582900917463949886510780997957322906572309908141437962536618128916525659755158252075452) (67267993912405212590021968287130216519495112524070286834800934742035392900284669060112526545263007075691644789626415151077) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (67267993912405212590021968287130216519495112524070286834800934742035392900284669060112526545263007075691644789626415151077 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (67267993912405212590021968287130216519495112524070286834800934742035392900284669060112526545263007075691644789626415151077 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (67564134006216313580747645497058734582900917463949886510780997957322906572309908141437962536618128916525659755158252075452 : Int) * 67267993912405212590021968287130216519495112524070286834800934742035392900284669060112526545263007075691644789626415151077 = (67564134006216313580747645497058734582900917463949886510780997957322906572309908141437962536618128916525659755158252075452 : Int) * 67267993912405212590021968287130216519495112524070286834800934742035392900284669060112526545263007075691644789626415151077 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G009082P02LogY ^ 2) * q11EdgeS005G009082P02LogH1)) = q11EdgeS005G009082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G009082P02LogY ^ 2) 0 5 q11EdgeS005G009082P02LogH1 q11EdgeS005G009082P02LogH0 q11EdgeS005G009082P02LogH1_exact hBridge32
theorem q11EdgeS005G009082P02LogP0_exact : (q11EdgeS005G009082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G009082P02LogP0 := by
  have hBridge1 : q11EdgeS005G009082P02LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G009082P02LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G009082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G009082P02LogP1_exact : (q11EdgeS005G009082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G009082P02LogP1 := by
  have hBridge1 : q11EdgeS005G009082P02LogP1 = N3.frac (12753825554289090425625) (973337711444942113272601) := by simp only [q11EdgeS005G009082P02LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G009082P02LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G009082P02LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G009082P02LogY = N3.frac (-112932836475) (986578791301) := by simp only [q11EdgeS005G009082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (986578791301 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (986578791301 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (973337711444942113272601 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-112932836475 : Int) * (-112932836475 : Int) * (973337711444942113272601 : Int) = (12753825554289090425625 : Int) * 986578791301 * 986578791301 := by decide +kernel
  have hBridge8 : (q11EdgeS005G009082P02LogY * q11EdgeS005G009082P02LogY) = N3.frac (12753825554289090425625) (973337711444942113272601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G009082P02LogY ^ 2) = (q11EdgeS005G009082P02LogY * q11EdgeS005G009082P02LogY) := pow_two q11EdgeS005G009082P02LogY
  have hBridge10 : (q11EdgeS005G009082P02LogY ^ 2) = N3.frac (12753825554289090425625) (973337711444942113272601) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (973337711444942113272601 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (973337711444942113272601 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (12753825554289090425625 : Int) * (973337711444942113272601 : Int) = (12753825554289090425625 : Int) * 1 * 973337711444942113272601 := by decide +kernel
  have hBridge15 : (q11EdgeS005G009082P02LogP0 * (q11EdgeS005G009082P02LogY ^ 2)) = N3.frac (12753825554289090425625) (973337711444942113272601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (973337711444942113272601 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (973337711444942113272601 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (12753825554289090425625 : Int) * 973337711444942113272601 = (12753825554289090425625 : Int) * 973337711444942113272601 := by decide +kernel
  have hBridge19 : (q11EdgeS005G009082P02LogP0 * (q11EdgeS005G009082P02LogY ^ 2)) = q11EdgeS005G009082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G009082P02LogY ^ 2) 0 q11EdgeS005G009082P02LogP0 q11EdgeS005G009082P02LogP1 q11EdgeS005G009082P02LogP0_exact hBridge19
theorem q11EdgeS005G009082P02LogP2_exact : (q11EdgeS005G009082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G009082P02LogP2 := by
  have hBridge1 : q11EdgeS005G009082P02LogP2 = N3.frac (162660066269237424631589296116688043656640625) (947386300520877397318485836876110098966137305201) := by simp only [q11EdgeS005G009082P02LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G009082P02LogP1 = N3.frac (12753825554289090425625) (973337711444942113272601) := by simp only [q11EdgeS005G009082P02LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G009082P02LogY = N3.frac (-112932836475) (986578791301) := by simp only [q11EdgeS005G009082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (986578791301 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (986578791301 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (973337711444942113272601 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-112932836475 : Int) * (-112932836475 : Int) * (973337711444942113272601 : Int) = (12753825554289090425625 : Int) * 986578791301 * 986578791301 := by decide +kernel
  have hBridge8 : (q11EdgeS005G009082P02LogY * q11EdgeS005G009082P02LogY) = N3.frac (12753825554289090425625) (973337711444942113272601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G009082P02LogY ^ 2) = (q11EdgeS005G009082P02LogY * q11EdgeS005G009082P02LogY) := pow_two q11EdgeS005G009082P02LogY
  have hBridge10 : (q11EdgeS005G009082P02LogY ^ 2) = N3.frac (12753825554289090425625) (973337711444942113272601) := hBridge9.trans hBridge8
  have hInt11 : (973337711444942113272601 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (973337711444942113272601 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (947386300520877397318485836876110098966137305201 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (12753825554289090425625 : Int) * (12753825554289090425625 : Int) * (947386300520877397318485836876110098966137305201 : Int) = (162660066269237424631589296116688043656640625 : Int) * 973337711444942113272601 * 973337711444942113272601 := by decide +kernel
  have hBridge15 : (q11EdgeS005G009082P02LogP1 * (q11EdgeS005G009082P02LogY ^ 2)) = N3.frac (162660066269237424631589296116688043656640625) (947386300520877397318485836876110098966137305201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (947386300520877397318485836876110098966137305201 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (947386300520877397318485836876110098966137305201 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (162660066269237424631589296116688043656640625 : Int) * 947386300520877397318485836876110098966137305201 = (162660066269237424631589296116688043656640625 : Int) * 947386300520877397318485836876110098966137305201 := by decide +kernel
  have hBridge19 : (q11EdgeS005G009082P02LogP1 * (q11EdgeS005G009082P02LogY ^ 2)) = q11EdgeS005G009082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G009082P02LogY ^ 2) 1 q11EdgeS005G009082P02LogP1 q11EdgeS005G009082P02LogP2 q11EdgeS005G009082P02LogP1_exact hBridge19
theorem q11EdgeS005G009082P02LogP3_exact : (q11EdgeS005G009082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G009082P02LogP3 := by
  have hBridge1 : q11EdgeS005G009082P02LogP3 = N3.frac (2074538109846957178149477153376813945468898311125578069638916015625) (922126813603280976256883185136031715918329855428946472023526825248097801) := by simp only [q11EdgeS005G009082P02LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G009082P02LogP2 = N3.frac (162660066269237424631589296116688043656640625) (947386300520877397318485836876110098966137305201) := by simp only [q11EdgeS005G009082P02LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G009082P02LogY = N3.frac (-112932836475) (986578791301) := by simp only [q11EdgeS005G009082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (986578791301 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (986578791301 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (973337711444942113272601 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-112932836475 : Int) * (-112932836475 : Int) * (973337711444942113272601 : Int) = (12753825554289090425625 : Int) * 986578791301 * 986578791301 := by decide +kernel
  have hBridge8 : (q11EdgeS005G009082P02LogY * q11EdgeS005G009082P02LogY) = N3.frac (12753825554289090425625) (973337711444942113272601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G009082P02LogY ^ 2) = (q11EdgeS005G009082P02LogY * q11EdgeS005G009082P02LogY) := pow_two q11EdgeS005G009082P02LogY
  have hBridge10 : (q11EdgeS005G009082P02LogY ^ 2) = N3.frac (12753825554289090425625) (973337711444942113272601) := hBridge9.trans hBridge8
  have hInt11 : (947386300520877397318485836876110098966137305201 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (973337711444942113272601 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (922126813603280976256883185136031715918329855428946472023526825248097801 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (162660066269237424631589296116688043656640625 : Int) * (12753825554289090425625 : Int) * (922126813603280976256883185136031715918329855428946472023526825248097801 : Int) = (2074538109846957178149477153376813945468898311125578069638916015625 : Int) * 947386300520877397318485836876110098966137305201 * 973337711444942113272601 := by decide +kernel
  have hBridge15 : (q11EdgeS005G009082P02LogP2 * (q11EdgeS005G009082P02LogY ^ 2)) = N3.frac (2074538109846957178149477153376813945468898311125578069638916015625) (922126813603280976256883185136031715918329855428946472023526825248097801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (922126813603280976256883185136031715918329855428946472023526825248097801 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (922126813603280976256883185136031715918329855428946472023526825248097801 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2074538109846957178149477153376813945468898311125578069638916015625 : Int) * 922126813603280976256883185136031715918329855428946472023526825248097801 = (2074538109846957178149477153376813945468898311125578069638916015625 : Int) * 922126813603280976256883185136031715918329855428946472023526825248097801 := by decide +kernel
  have hBridge19 : (q11EdgeS005G009082P02LogP2 * (q11EdgeS005G009082P02LogY ^ 2)) = q11EdgeS005G009082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G009082P02LogY ^ 2) 2 q11EdgeS005G009082P02LogP2 q11EdgeS005G009082P02LogP3 q11EdgeS005G009082P02LogP2_exact hBridge19
theorem q11EdgeS005G009082P02LogP4_exact : (q11EdgeS005G009082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G009082P02LogP4 := by
  have hBridge1 : q11EdgeS005G009082P02LogP4 = N3.frac (26458297158712710592977472004718768388965714342162879440545935669914068402270660400390625) (897540802414634220669693700238202766592548201693156485317497739779910169287629331897050221650401) := by simp only [q11EdgeS005G009082P02LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G009082P02LogP3 = N3.frac (2074538109846957178149477153376813945468898311125578069638916015625) (922126813603280976256883185136031715918329855428946472023526825248097801) := by simp only [q11EdgeS005G009082P02LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G009082P02LogY = N3.frac (-112932836475) (986578791301) := by simp only [q11EdgeS005G009082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (986578791301 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (986578791301 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (973337711444942113272601 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-112932836475 : Int) * (-112932836475 : Int) * (973337711444942113272601 : Int) = (12753825554289090425625 : Int) * 986578791301 * 986578791301 := by decide +kernel
  have hBridge8 : (q11EdgeS005G009082P02LogY * q11EdgeS005G009082P02LogY) = N3.frac (12753825554289090425625) (973337711444942113272601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G009082P02LogY ^ 2) = (q11EdgeS005G009082P02LogY * q11EdgeS005G009082P02LogY) := pow_two q11EdgeS005G009082P02LogY
  have hBridge10 : (q11EdgeS005G009082P02LogY ^ 2) = N3.frac (12753825554289090425625) (973337711444942113272601) := hBridge9.trans hBridge8
  have hInt11 : (922126813603280976256883185136031715918329855428946472023526825248097801 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (973337711444942113272601 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (897540802414634220669693700238202766592548201693156485317497739779910169287629331897050221650401 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2074538109846957178149477153376813945468898311125578069638916015625 : Int) * (12753825554289090425625 : Int) * (897540802414634220669693700238202766592548201693156485317497739779910169287629331897050221650401 : Int) = (26458297158712710592977472004718768388965714342162879440545935669914068402270660400390625 : Int) * 922126813603280976256883185136031715918329855428946472023526825248097801 * 973337711444942113272601 := by decide +kernel
  have hBridge15 : (q11EdgeS005G009082P02LogP3 * (q11EdgeS005G009082P02LogY ^ 2)) = N3.frac (26458297158712710592977472004718768388965714342162879440545935669914068402270660400390625) (897540802414634220669693700238202766592548201693156485317497739779910169287629331897050221650401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (897540802414634220669693700238202766592548201693156485317497739779910169287629331897050221650401 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (897540802414634220669693700238202766592548201693156485317497739779910169287629331897050221650401 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (26458297158712710592977472004718768388965714342162879440545935669914068402270660400390625 : Int) * 897540802414634220669693700238202766592548201693156485317497739779910169287629331897050221650401 = (26458297158712710592977472004718768388965714342162879440545935669914068402270660400390625 : Int) * 897540802414634220669693700238202766592548201693156485317497739779910169287629331897050221650401 := by decide +kernel
  have hBridge19 : (q11EdgeS005G009082P02LogP3 * (q11EdgeS005G009082P02LogY ^ 2)) = q11EdgeS005G009082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G009082P02LogY ^ 2) 3 q11EdgeS005G009082P02LogP3 q11EdgeS005G009082P02LogP4 q11EdgeS005G009082P02LogP3_exact hBridge19
theorem q11EdgeS005G009082P02LogP5_exact : (q11EdgeS005G009082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G009082P02LogP5 := by
  have hBridge1 : q11EdgeS005G009082P02LogP5 = N3.frac (337444506425764602492247561082523140380479009968933125351764011758333140998162827780545613638630008697509765625) (873610310550717046623661925806885928824611850961951777075336814831628479224476221559902942146272819164826555709433963001) := by simp only [q11EdgeS005G009082P02LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G009082P02LogP4 = N3.frac (26458297158712710592977472004718768388965714342162879440545935669914068402270660400390625) (897540802414634220669693700238202766592548201693156485317497739779910169287629331897050221650401) := by simp only [q11EdgeS005G009082P02LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G009082P02LogY = N3.frac (-112932836475) (986578791301) := by simp only [q11EdgeS005G009082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (986578791301 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (986578791301 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (973337711444942113272601 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-112932836475 : Int) * (-112932836475 : Int) * (973337711444942113272601 : Int) = (12753825554289090425625 : Int) * 986578791301 * 986578791301 := by decide +kernel
  have hBridge8 : (q11EdgeS005G009082P02LogY * q11EdgeS005G009082P02LogY) = N3.frac (12753825554289090425625) (973337711444942113272601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G009082P02LogY ^ 2) = (q11EdgeS005G009082P02LogY * q11EdgeS005G009082P02LogY) := pow_two q11EdgeS005G009082P02LogY
  have hBridge10 : (q11EdgeS005G009082P02LogY ^ 2) = N3.frac (12753825554289090425625) (973337711444942113272601) := hBridge9.trans hBridge8
  have hInt11 : (897540802414634220669693700238202766592548201693156485317497739779910169287629331897050221650401 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (973337711444942113272601 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (873610310550717046623661925806885928824611850961951777075336814831628479224476221559902942146272819164826555709433963001 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (26458297158712710592977472004718768388965714342162879440545935669914068402270660400390625 : Int) * (12753825554289090425625 : Int) * (873610310550717046623661925806885928824611850961951777075336814831628479224476221559902942146272819164826555709433963001 : Int) = (337444506425764602492247561082523140380479009968933125351764011758333140998162827780545613638630008697509765625 : Int) * 897540802414634220669693700238202766592548201693156485317497739779910169287629331897050221650401 * 973337711444942113272601 := by decide +kernel
  have hBridge15 : (q11EdgeS005G009082P02LogP4 * (q11EdgeS005G009082P02LogY ^ 2)) = N3.frac (337444506425764602492247561082523140380479009968933125351764011758333140998162827780545613638630008697509765625) (873610310550717046623661925806885928824611850961951777075336814831628479224476221559902942146272819164826555709433963001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (873610310550717046623661925806885928824611850961951777075336814831628479224476221559902942146272819164826555709433963001 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (873610310550717046623661925806885928824611850961951777075336814831628479224476221559902942146272819164826555709433963001 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (337444506425764602492247561082523140380479009968933125351764011758333140998162827780545613638630008697509765625 : Int) * 873610310550717046623661925806885928824611850961951777075336814831628479224476221559902942146272819164826555709433963001 = (337444506425764602492247561082523140380479009968933125351764011758333140998162827780545613638630008697509765625 : Int) * 873610310550717046623661925806885928824611850961951777075336814831628479224476221559902942146272819164826555709433963001 := by decide +kernel
  have hBridge19 : (q11EdgeS005G009082P02LogP4 * (q11EdgeS005G009082P02LogY ^ 2)) = q11EdgeS005G009082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G009082P02LogY ^ 2) 4 q11EdgeS005G009082P02LogP4 q11EdgeS005G009082P02LogP5 q11EdgeS005G009082P02LogP4_exact hBridge19
theorem q11EdgeS005G009082P02LogP6_exact : (q11EdgeS005G009082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G009082P02LogP6 := by
  have hBridge1 : q11EdgeS005G009082P02LogP6 = N3.frac (4303708369207385767241721367829002313777097280503904341661710587376088622111228172372125780513101832019060659148936331272125244140625) (850317860366140097322524657959013848693078539236852605246260531382332453331151146504076585495009426614339696611915374406070676155576168861035601) := by simp only [q11EdgeS005G009082P02LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G009082P02LogP5 = N3.frac (337444506425764602492247561082523140380479009968933125351764011758333140998162827780545613638630008697509765625) (873610310550717046623661925806885928824611850961951777075336814831628479224476221559902942146272819164826555709433963001) := by simp only [q11EdgeS005G009082P02LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G009082P02LogY = N3.frac (-112932836475) (986578791301) := by simp only [q11EdgeS005G009082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (986578791301 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (986578791301 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (973337711444942113272601 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-112932836475 : Int) * (-112932836475 : Int) * (973337711444942113272601 : Int) = (12753825554289090425625 : Int) * 986578791301 * 986578791301 := by decide +kernel
  have hBridge8 : (q11EdgeS005G009082P02LogY * q11EdgeS005G009082P02LogY) = N3.frac (12753825554289090425625) (973337711444942113272601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G009082P02LogY ^ 2) = (q11EdgeS005G009082P02LogY * q11EdgeS005G009082P02LogY) := pow_two q11EdgeS005G009082P02LogY
  have hBridge10 : (q11EdgeS005G009082P02LogY ^ 2) = N3.frac (12753825554289090425625) (973337711444942113272601) := hBridge9.trans hBridge8
  have hInt11 : (873610310550717046623661925806885928824611850961951777075336814831628479224476221559902942146272819164826555709433963001 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (973337711444942113272601 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (850317860366140097322524657959013848693078539236852605246260531382332453331151146504076585495009426614339696611915374406070676155576168861035601 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (337444506425764602492247561082523140380479009968933125351764011758333140998162827780545613638630008697509765625 : Int) * (12753825554289090425625 : Int) * (850317860366140097322524657959013848693078539236852605246260531382332453331151146504076585495009426614339696611915374406070676155576168861035601 : Int) = (4303708369207385767241721367829002313777097280503904341661710587376088622111228172372125780513101832019060659148936331272125244140625 : Int) * 873610310550717046623661925806885928824611850961951777075336814831628479224476221559902942146272819164826555709433963001 * 973337711444942113272601 := by decide +kernel
  have hBridge15 : (q11EdgeS005G009082P02LogP5 * (q11EdgeS005G009082P02LogY ^ 2)) = N3.frac (4303708369207385767241721367829002313777097280503904341661710587376088622111228172372125780513101832019060659148936331272125244140625) (850317860366140097322524657959013848693078539236852605246260531382332453331151146504076585495009426614339696611915374406070676155576168861035601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (850317860366140097322524657959013848693078539236852605246260531382332453331151146504076585495009426614339696611915374406070676155576168861035601 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (850317860366140097322524657959013848693078539236852605246260531382332453331151146504076585495009426614339696611915374406070676155576168861035601 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (4303708369207385767241721367829002313777097280503904341661710587376088622111228172372125780513101832019060659148936331272125244140625 : Int) * 850317860366140097322524657959013848693078539236852605246260531382332453331151146504076585495009426614339696611915374406070676155576168861035601 = (4303708369207385767241721367829002313777097280503904341661710587376088622111228172372125780513101832019060659148936331272125244140625 : Int) * 850317860366140097322524657959013848693078539236852605246260531382332453331151146504076585495009426614339696611915374406070676155576168861035601 := by decide +kernel
  have hBridge19 : (q11EdgeS005G009082P02LogP5 * (q11EdgeS005G009082P02LogY ^ 2)) = q11EdgeS005G009082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G009082P02LogY ^ 2) 5 q11EdgeS005G009082P02LogP5 q11EdgeS005G009082P02LogP6 q11EdgeS005G009082P02LogP5_exact hBridge19
def q11EdgeS005G009082P02LogPositive : QI := ⟨((254647444223 : Rat) / 549755813888), ((509294888451 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G009082P02LogPositive_exact : logPos q11EdgeS005G009082P02LogArgument q11EdgeS005G009082P02LogK = q11EdgeS005G009082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G009082P02LogArgument q11EdgeS005G009082P02LogK q11EdgeS005G009082P02LogDown q11EdgeS005G009082P02LogUp q11EdgeS005G009082P02LogY q11EdgeS005G009082P02LogH0 q11EdgeS005G009082P02LogP6 q11EdgeS005G009082P02LogPositive
    q11EdgeS005G009082P02LogDown_exact q11EdgeS005G009082P02LogUp_exact q11EdgeS005G009082P02LogY_exact q11EdgeS005G009082P02LogH0_exact q11EdgeS005G009082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G009082P02LogDown = N3.frac (436822977413) (549755813888) := by simp only [q11EdgeS005G009082P02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G009082P02LogUp = N3.frac (873645954827) (1099511627776) := by simp only [q11EdgeS005G009082P02LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G009082P02LogY = N3.frac (-112932836475) (986578791301) := by simp only [q11EdgeS005G009082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G009082P02LogH0 = N3.frac (67564134006216313580747645497058734582900917463949886510780997957322906572309908141437962536618128916525659755158252075452) (67267993912405212590021968287130216519495112524070286834800934742035392900284669060112526545263007075691644789626415151077) := by simp only [q11EdgeS005G009082P02LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G009082P02LogP6 = N3.frac (4303708369207385767241721367829002313777097280503904341661710587376088622111228172372125780513101832019060659148936331272125244140625) (850317860366140097322524657959013848693078539236852605246260531382332453331151146504076585495009426614339696611915374406070676155576168861035601) := by simp only [q11EdgeS005G009082P02LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 549755813888 < (436822977413 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G009082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (986578791301 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-112932836475 : Int) * 1 < (0 : Int) * 986578791301 := by decide +kernel
  have hBridge16 : q11EdgeS005G009082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G009082P02LogY) = N3.frac (112932836475) (986578791301) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-112932836475) (986578791301))
  have hInt18 : (986578791301 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (67267993912405212590021968287130216519495112524070286834800934742035392900284669060112526545263007075691644789626415151077 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (66365176127343760706795821125753882327797911216774250854246279260742256164125485620146608150074854787884473535134263083091179968381177 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-112932836475 : Int) * (67564134006216313580747645497058734582900917463949886510780997957322906572309908141437962536618128916525659755158252075452 : Int) * (66365176127343760706795821125753882327797911216774250854246279260742256164125485620146608150074854787884473535134263083091179968381177 : Int) = (-7630209297299013575091895557160604166121176643083724240916838766851656836702377619159284594505071352450461258270775419383850077711700 : Int) * 986578791301 * 67267993912405212590021968287130216519495112524070286834800934742035392900284669060112526545263007075691644789626415151077 := by decide +kernel
  have hBridge22 : (q11EdgeS005G009082P02LogY * q11EdgeS005G009082P02LogH0) = N3.frac (-7630209297299013575091895557160604166121176643083724240916838766851656836702377619159284594505071352450461258270775419383850077711700) (66365176127343760706795821125753882327797911216774250854246279260742256164125485620146608150074854787884473535134263083091179968381177) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (66365176127343760706795821125753882327797911216774250854246279260742256164125485620146608150074854787884473535134263083091179968381177 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (66365176127343760706795821125753882327797911216774250854246279260742256164125485620146608150074854787884473535134263083091179968381177 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-7630209297299013575091895557160604166121176643083724240916838766851656836702377619159284594505071352450461258270775419383850077711700 : Int) * (66365176127343760706795821125753882327797911216774250854246279260742256164125485620146608150074854787884473535134263083091179968381177 : Int) = (-15260418594598027150183791114321208332242353286167448481833677533703313673404755238318569189010142704900922516541550838767700155423400 : Int) * 1 * 66365176127343760706795821125753882327797911216774250854246279260742256164125485620146608150074854787884473535134263083091179968381177 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G009082P02LogY * q11EdgeS005G009082P02LogH0)) = N3.frac (-15260418594598027150183791114321208332242353286167448481833677533703313673404755238318569189010142704900922516541550838767700155423400) (66365176127343760706795821125753882327797911216774250854246279260742256164125485620146608150074854787884473535134263083091179968381177) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (986578791301 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (850317860366140097322524657959013848693078539236852605246260531382332453331151146504076585495009426614339696611915374406070676155576168861035601 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (838905566901678990523286883410972332441537523764956746239348606501323530513593089208932249386801588876776318557606514956040078438348138106160777069710106901 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (112932836475 : Int) * (4303708369207385767241721367829002313777097280503904341661710587376088622111228172372125780513101832019060659148936331272125244140625 : Int) * (838905566901678990523286883410972332441537523764956746239348606501323530513593089208932249386801588876776318557606514956040078438348138106160777069710106901 : Int) = (486029993495786622214151731030546044064185566779314634615924491532920015685995400451914393618817870790431496502772539369741348922252655029296875 : Int) * 986578791301 * 850317860366140097322524657959013848693078539236852605246260531382332453331151146504076585495009426614339696611915374406070676155576168861035601 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G009082P02LogY) * q11EdgeS005G009082P02LogP6) = N3.frac (486029993495786622214151731030546044064185566779314634615924491532920015685995400451914393618817870790431496502772539369741348922252655029296875) (838905566901678990523286883410972332441537523764956746239348606501323530513593089208932249386801588876776318557606514956040078438348138106160777069710106901) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (986578791301 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (986578791301 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (973337711444942113272601 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-112932836475 : Int) * (-112932836475 : Int) * (973337711444942113272601 : Int) = (12753825554289090425625 : Int) * 986578791301 * 986578791301 := by decide +kernel
  have hBridge37 : (q11EdgeS005G009082P02LogY * q11EdgeS005G009082P02LogY) = N3.frac (12753825554289090425625) (973337711444942113272601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G009082P02LogY ^ 2) = (q11EdgeS005G009082P02LogY * q11EdgeS005G009082P02LogY) := pow_two q11EdgeS005G009082P02LogY
  have hBridge39 : (q11EdgeS005G009082P02LogY ^ 2) = N3.frac (12753825554289090425625) (973337711444942113272601) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (973337711444942113272601 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (973337711444942113272601 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 973337711444942113272601 - (12753825554289090425625 : Int) * 1) * (973337711444942113272601 : Int) = (960583885890653022846976 : Int) * 1 * 973337711444942113272601 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G009082P02LogY ^ 2)) = N3.frac (960583885890653022846976) (973337711444942113272601) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (838905566901678990523286883410972332441537523764956746239348606501323530513593089208932249386801588876776318557606514956040078438348138106160777069710106901 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (973337711444942113272601 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (827913230808071027530324214035420791315483061932288461331339051232958992950168436926428416078429025889353390222301688035550622218881068999758960881383243776 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (960583885890653022846976 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (486029993495786622214151731030546044064185566779314634615924491532920015685995400451914393618817870790431496502772539369741348922252655029296875 : Int) * 973337711444942113272601 * (827913230808071027530324214035420791315483061932288461331339051232958992950168436926428416078429025889353390222301688035550622218881068999758960881383243776 : Int) = (486029993495786622214151731030546044064185566779314634615924491532920015685995400451914393618817870790431496502772539369741348922252655029296875 : Int) * 838905566901678990523286883410972332441537523764956746239348606501323530513593089208932249386801588876776318557606514956040078438348138106160777069710106901 * (960583885890653022846976 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G009082P02LogY) * q11EdgeS005G009082P02LogP6) / ((1 : Rat) - (q11EdgeS005G009082P02LogY ^ 2))) = N3.frac (486029993495786622214151731030546044064185566779314634615924491532920015685995400451914393618817870790431496502772539369741348922252655029296875) (827913230808071027530324214035420791315483061932288461331339051232958992950168436926428416078429025889353390222301688035550622218881068999758960881383243776) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (827913230808071027530324214035420791315483061932288461331339051232958992950168436926428416078429025889353390222301688035550622218881068999758960881383243776 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (413956615404035513765162107017710395657741530966144230665669525616479496475084218463214208039214512944676695111150844017775311109440534499879480440691621888 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (486029993495786622214151731030546044064185566779314634615924491532920015685995400451914393618817870790431496502772539369741348922252655029296875 : Int) * (413956615404035513765162107017710395657741530966144230665669525616479496475084218463214208039214512944676695111150844017775311109440534499879480440691621888 : Int) = (486029993495786622214151731030546044064185566779314634615924491532920015685995400451914393618817870790431496502772539369741348922252655029296875 : Int) * 1 * 827913230808071027530324214035420791315483061932288461331339051232958992950168436926428416078429025889353390222301688035550622218881068999758960881383243776 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G009082P02LogY) * q11EdgeS005G009082P02LogP6) / ((1 : Rat) - (q11EdgeS005G009082P02LogY ^ 2)))) = N3.frac (486029993495786622214151731030546044064185566779314634615924491532920015685995400451914393618817870790431496502772539369741348922252655029296875) (413956615404035513765162107017710395657741530966144230665669525616479496475084218463214208039214512944676695111150844017775311109440534499879480440691621888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS005G009082P02LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS005G009082P02LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS005G009082P02LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G009082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((873645954827 : Int) * 549755813888 - (436822977413 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge71 : (q11EdgeS005G009082P02LogUp - q11EdgeS005G009082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (873645954826 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (436822977413 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 549755813888 * (873645954826 : Int) = (1 : Int) * 1099511627776 * (436822977413 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G009082P02LogUp - q11EdgeS005G009082P02LogDown) / q11EdgeS005G009082P02LogDown) = N3.frac (1) (873645954826) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (66365176127343760706795821125753882327797911216774250854246279260742256164125485620146608150074854787884473535134263083091179968381177 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (413956615404035513765162107017710395657741530966144230665669525616479496475084218463214208039214512944676695111150844017775311109440534499879480440691621888 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (31874659386110734559917482240363700465646097884393105761256553472468921228581484821667494019019517496740105523558614989368698955426921156490719993933254885376 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-15260418594598027150183791114321208332242353286167448481833677533703313673404755238318569189010142704900922516541550838767700155423400 : Int) * 413956615404035513765162107017710395657741530966144230665669525616479496475084218463214208039214512944676695111150844017775311109440534499879480440691621888 - (486029993495786622214151731030546044064185566779314634615924491532920015685995400451914393618817870790431496502772539369741348922252655029296875 : Int) * 66365176127343760706795821125753882327797911216774250854246279260742256164125485620146608150074854787884473535134263083091179968381177) * (31874659386110734559917482240363700465646097884393105761256553472468921228581484821667494019019517496740105523558614989368698955426921156490719993933254885376 : Int) = (-7329456096995899751723154864285812429599716457300840369813564274086118849792377342065779717457343410066757944663750798330826995680018511138429707614600678575 : Int) * 66365176127343760706795821125753882327797911216774250854246279260742256164125485620146608150074854787884473535134263083091179968381177 * 413956615404035513765162107017710395657741530966144230665669525616479496475084218463214208039214512944676695111150844017775311109440534499879480440691621888 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G009082P02LogY * q11EdgeS005G009082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G009082P02LogY) * q11EdgeS005G009082P02LogP6) / ((1 : Rat) - (q11EdgeS005G009082P02LogY ^ 2))))) = N3.frac (-7329456096995899751723154864285812429599716457300840369813564274086118849792377342065779717457343410066757944663750798330826995680018511138429707614600678575) (31874659386110734559917482240363700465646097884393105761256553472468921228581484821667494019019517496740105523558614989368698955426921156490719993933254885376) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G009082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (31874659386110734559917482240363700465646097884393105761256553472468921228581484821667494019019517496740105523558614989368698955426921156490719993933254885376 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (15199022000365607528647175903493738396475838606068184738758351074442349066057913218339678773412474392290165673999125952419614293778858736272201535193088000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-7329456096995899751723154864285812429599716457300840369813564274086118849792377342065779717457343410066757944663750798330826995680018511138429707614600678575 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 31874659386110734559917482240363700465646097884393105761256553472468921228581484821667494019019517496740105523558614989368698955426921156490719993933254885376) * (15199022000365607528647175903493738396475838606068184738758351074442349066057913218339678773412474392290165673999125952419614293778858736272201535193088000000000000000000000 : Int) = (7040202230355907959332202681875476189420517822800406531685989247619308329726042819280674916247747188630192756446604930151975688314975684479095273329120511215525822314162821 : Int) * 31874659386110734559917482240363700465646097884393105761256553472468921228581484821667494019019517496740105523558614989368698955426921156490719993933254885376 * 1000000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G009082P02LogY * q11EdgeS005G009082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G009082P02LogY) * q11EdgeS005G009082P02LogP6) / ((1 : Rat) - (q11EdgeS005G009082P02LogY ^ 2))))) + ((q11EdgeS005G009082P02LogK : Rat) * L2.lo)) = N3.frac (7040202230355907959332202681875476189420517822800406531685989247619308329726042819280674916247747188630192756446604930151975688314975684479095273329120511215525822314162821) (15199022000365607528647175903493738396475838606068184738758351074442349066057913218339678773412474392290165673999125952419614293778858736272201535193088000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (66365176127343760706795821125753882327797911216774250854246279260742256164125485620146608150074854787884473535134263083091179968381177 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (413956615404035513765162107017710395657741530966144230665669525616479496475084218463214208039214512944676695111150844017775311109440534499879480440691621888 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (31874659386110734559917482240363700465646097884393105761256553472468921228581484821667494019019517496740105523558614989368698955426921156490719993933254885376 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-15260418594598027150183791114321208332242353286167448481833677533703313673404755238318569189010142704900922516541550838767700155423400 : Int) * 413956615404035513765162107017710395657741530966144230665669525616479496475084218463214208039214512944676695111150844017775311109440534499879480440691621888 + (486029993495786622214151731030546044064185566779314634615924491532920015685995400451914393618817870790431496502772539369741348922252655029296875 : Int) * 66365176127343760706795821125753882327797911216774250854246279260742256164125485620146608150074854787884473535134263083091179968381177) * (31874659386110734559917482240363700465646097884393105761256553472468921228581484821667494019019517496740105523558614989368698955426921156490719993933254885376 : Int) = (-7329456096921051132724803724464833063021012366514955792529549820355266478096307659650136425787748593449459992562024347869400024617078343404402798740088959825 : Int) * 66365176127343760706795821125753882327797911216774250854246279260742256164125485620146608150074854787884473535134263083091179968381177 * 413956615404035513765162107017710395657741530966144230665669525616479496475084218463214208039214512944676695111150844017775311109440534499879480440691621888 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G009082P02LogY * q11EdgeS005G009082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G009082P02LogY) * q11EdgeS005G009082P02LogP6) / ((1 : Rat) - (q11EdgeS005G009082P02LogY ^ 2))))) = N3.frac (-7329456096921051132724803724464833063021012366514955792529549820355266478096307659650136425787748593449459992562024347869400024617078343404402798740088959825) (31874659386110734559917482240363700465646097884393105761256553472468921228581484821667494019019517496740105523558614989368698955426921156490719993933254885376) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (31874659386110734559917482240363700465646097884393105761256553472468921228581484821667494019019517496740105523558614989368698955426921156490719993933254885376 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (873645954826 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (31874659386110734559917482240363700465646097884393105761256553472468921228581484821667494019019517496740105523558614989368698955426921156490719993933254885376 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-7329456096921051132724803724464833063021012366514955792529549820355266478096307659650136425787748593449459992562024347869400024617078343404402798740088959825 : Int) * 873645954826 + (1 : Int) * 31874659386110734559917482240363700465646097884393105761256553472468921228581484821667494019019517496740105523558614989368698955426921156490719993933254885376) * (31874659386110734559917482240363700465646097884393105761256553472468921228581484821667494019019517496740105523558614989368698955426921156490719993933254885376 : Int) = (-7329456096884566491309095387365909812245386276538261471841785727678928835580522565645634234532881654476032976719987505519373891252478439589971122672634573649 : Int) * 31874659386110734559917482240363700465646097884393105761256553472468921228581484821667494019019517496740105523558614989368698955426921156490719993933254885376 * 873645954826 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G009082P02LogY * q11EdgeS005G009082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G009082P02LogY) * q11EdgeS005G009082P02LogP6) / ((1 : Rat) - (q11EdgeS005G009082P02LogY ^ 2))))) + ((q11EdgeS005G009082P02LogUp - q11EdgeS005G009082P02LogDown) / q11EdgeS005G009082P02LogDown)) = N3.frac (-7329456096884566491309095387365909812245386276538261471841785727678928835580522565645634234532881654476032976719987505519373891252478439589971122672634573649) (31874659386110734559917482240363700465646097884393105761256553472468921228581484821667494019019517496740105523558614989368698955426921156490719993933254885376) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G009082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (31874659386110734559917482240363700465646097884393105761256553472468921228581484821667494019019517496740105523558614989368698955426921156490719993933254885376 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (15199022000365607528647175903493738396475838606068184738758351074442349066057913218339678773412474392290165673999125952419614293778858736272201535193088000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-7329456096884566491309095387365909812245386276538261471841785727678928835580522565645634234532881654476032976719987505519373891252478439589971122672634573649 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 31874659386110734559917482240363700465646097884393105761256553472468921228581484821667494019019517496740105523558614989368698955426921156490719993933254885376) * (15199022000365607528647175903493738396475838606068184738758351074442349066057913218339678773412474392290165673999125952419614293778858736272201535193088000000000000000000000 : Int) = (7040202230408995794856730296614900585894520500242452982509498771150069628846522083488807852798385025283135634198328606026777901006806646916642615580608732423378529220449659 : Int) * 31874659386110734559917482240363700465646097884393105761256553472468921228581484821667494019019517496740105523558614989368698955426921156490719993933254885376 * 500000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G009082P02LogY * q11EdgeS005G009082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G009082P02LogY) * q11EdgeS005G009082P02LogP6) / ((1 : Rat) - (q11EdgeS005G009082P02LogY ^ 2))))) + ((q11EdgeS005G009082P02LogUp - q11EdgeS005G009082P02LogDown) / q11EdgeS005G009082P02LogDown)) + ((q11EdgeS005G009082P02LogK : Rat) * L2.hi)) = N3.frac (7040202230408995794856730296614900585894520500242452982509498771150069628846522083488807852798385025283135634198328606026777901006806646916642615580608732423378529220449659) (15199022000365607528647175903493738396475838606068184738758351074442349066057913218339678773412474392290165673999125952419614293778858736272201535193088000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (15199022000365607528647175903493738396475838606068184738758351074442349066057913218339678773412474392290165673999125952419614293778858736272201535193088000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (509294888446 : Int) * 15199022000365607528647175903493738396475838606068184738758351074442349066057913218339678773412474392290165673999125952419614293778858736272201535193088000000000000000000000 ≤ (7040202230355907959332202681875476189420517822800406531685989247619308329726042819280674916247747188630192756446604930151975688314975684479095273329120511215525822314162821 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (7040202230355907959332202681875476189420517822800406531685989247619308329726042819280674916247747188630192756446604930151975688314975684479095273329120511215525822314162821 : Int) * 1099511627776 < ((509294888446 : Int)+1) * 15199022000365607528647175903493738396475838606068184738758351074442349066057913218339678773412474392290165673999125952419614293778858736272201535193088000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G009082P02LogY * q11EdgeS005G009082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G009082P02LogY) * q11EdgeS005G009082P02LogP6) / ((1 : Rat) - (q11EdgeS005G009082P02LogY ^ 2))))) + ((q11EdgeS005G009082P02LogK : Rat) * L2.lo))) = N3.frac (509294888446) 1099511627776 := root129_rdn_cert (509294888446 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (15199022000365607528647175903493738396475838606068184738758351074442349066057913218339678773412474392290165673999125952419614293778858736272201535193088000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((509294888451 : Int)-1) * 15199022000365607528647175903493738396475838606068184738758351074442349066057913218339678773412474392290165673999125952419614293778858736272201535193088000000000000000000000 < (7040202230408995794856730296614900585894520500242452982509498771150069628846522083488807852798385025283135634198328606026777901006806646916642615580608732423378529220449659 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (7040202230408995794856730296614900585894520500242452982509498771150069628846522083488807852798385025283135634198328606026777901006806646916642615580608732423378529220449659 : Int) * 1099511627776 ≤ (509294888451 : Int) * 15199022000365607528647175903493738396475838606068184738758351074442349066057913218339678773412474392290165673999125952419614293778858736272201535193088000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G009082P02LogY * q11EdgeS005G009082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G009082P02LogY) * q11EdgeS005G009082P02LogP6) / ((1 : Rat) - (q11EdgeS005G009082P02LogY ^ 2))))) + ((q11EdgeS005G009082P02LogUp - q11EdgeS005G009082P02LogDown) / q11EdgeS005G009082P02LogDown)) + ((q11EdgeS005G009082P02LogK : Rat) * L2.hi))) = N3.frac (509294888451) 1099511627776 := root129_rup_cert (509294888451 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G009082P02LogPositive.lo = N3.frac (254647444223) (549755813888) := by simp only [q11EdgeS005G009082P02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G009082P02LogPositive.hi = N3.frac (509294888451) (1099511627776) := by simp only [q11EdgeS005G009082P02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (509294888446 : Int) * 549755813888 = (254647444223 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G009082P02LogY * q11EdgeS005G009082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G009082P02LogY) * q11EdgeS005G009082P02LogP6) / ((1 : Rat) - (q11EdgeS005G009082P02LogY ^ 2))))) + ((q11EdgeS005G009082P02LogK : Rat) * L2.lo))) = q11EdgeS005G009082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (509294888451 : Int) * 1099511627776 = (509294888451 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G009082P02LogY * q11EdgeS005G009082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G009082P02LogY) * q11EdgeS005G009082P02LogP6) / ((1 : Rat) - (q11EdgeS005G009082P02LogY ^ 2))))) + ((q11EdgeS005G009082P02LogUp - q11EdgeS005G009082P02LogDown) / q11EdgeS005G009082P02LogDown)) + ((q11EdgeS005G009082P02LogK : Rat) * L2.hi))) = q11EdgeS005G009082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G009082P02LogValue : QI := ⟨((254647444223 : Rat) / 549755813888), ((509294888451 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G009082P02LogValue_exact : logI q11EdgeS005G009082P02LogArgument = q11EdgeS005G009082P02LogValue := by
  refine q11LogI082_exact q11EdgeS005G009082P02LogArgument q11EdgeS005G009082P02LogK q11EdgeS005G009082P02LogPositive q11EdgeS005G009082P02LogValue q11EdgeS005G009082P02LogK_exact q11EdgeS005G009082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G009082P02LogArgument = N3.frac (45203844676779338775663508250458659565321) (28445248654619148752787401572908025000000) := by simp only [q11EdgeS005G009082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (28445248654619148752787401572908025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 28445248654619148752787401572908025000000 < (45203844676779338775663508250458659565321 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G009082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G009082P02LogPositive.lo = N3.frac (254647444223) (549755813888) := by simp only [q11EdgeS005G009082P02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G009082P02LogPositive.hi = N3.frac (509294888451) (1099511627776) := by simp only [q11EdgeS005G009082P02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G009082P02LogValue.lo = N3.frac (254647444223) (549755813888) := by simp only [q11EdgeS005G009082P02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G009082P02LogValue.hi = N3.frac (509294888451) (1099511627776) := by simp only [q11EdgeS005G009082P02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (254647444223 : Int) * 549755813888 = (254647444223 : Int) * 549755813888 := by decide +kernel
  have hBridge16 : q11EdgeS005G009082P02LogPositive.lo = q11EdgeS005G009082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (509294888451 : Int) * 1099511627776 = (509294888451 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G009082P02LogPositive.hi = q11EdgeS005G009082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G009082P02AtanMagnitude : Rat := ((90073468296486292861 : Rat) / 192589239018750000000)
def q11EdgeS005G009082P02AtanReduced : Rat := ((90073468296486292861 : Rat) / 192589239018750000000)
def q11EdgeS005G009082P02AtanRatio : Rat := ((-12442302425777414278 : Rat) / 475251946333986292861)
def q11EdgeS005G009082P02AtanDown : Rat := ((-28785692093 : Rat) / 1099511627776)
def q11EdgeS005G009082P02AtanUp : Rat := ((-7196423023 : Rat) / 274877906944)
def q11EdgeS005G009082P02AtanIndex : Nat := 2
theorem q11EdgeS005G009082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G009082P02AtanArgument = q11EdgeS005G009082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS005G009082P02AtanArgument = N3.frac (90073468296486292861) (192589239018750000000) := by simp only [q11EdgeS005G009082P02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (192589239018750000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 192589239018750000000 ≤ (90073468296486292861 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G009082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G009082P02AtanMagnitude = N3.frac (90073468296486292861) (192589239018750000000) := by simp only [q11EdgeS005G009082P02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (192589239018750000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (192589239018750000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (90073468296486292861 : Int) * 192589239018750000000 = (90073468296486292861 : Int) * 192589239018750000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G009082P02AtanArgument = q11EdgeS005G009082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G009082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS005G009082P02AtanMagnitude = q11EdgeS005G009082P02AtanReduced := by
  have hBridge1 : q11EdgeS005G009082P02AtanMagnitude = N3.frac (90073468296486292861) (192589239018750000000) := by simp only [q11EdgeS005G009082P02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (192589239018750000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (90073468296486292861 : Int) * 1 ≤ (1 : Int) * 192589239018750000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G009082P02AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G009082P02AtanReduced = N3.frac (90073468296486292861) (192589239018750000000) := by simp only [q11EdgeS005G009082P02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (192589239018750000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (192589239018750000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (90073468296486292861 : Int) * 192589239018750000000 = (90073468296486292861 : Int) * 192589239018750000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G009082P02AtanMagnitude = q11EdgeS005G009082P02AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G009082P02AtanIndex_exact : atIdx q11EdgeS005G009082P02AtanReduced = q11EdgeS005G009082P02AtanIndex := by
  have hBridge1 : q11EdgeS005G009082P02AtanReduced = N3.frac (90073468296486292861) (192589239018750000000) := by simp only [q11EdgeS005G009082P02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt12 : (1 : Int) * 192589239018750000000 ≤ (90073468296486292861 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G009082P02AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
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
  have hInt24 : (3 : Int) * 192589239018750000000 ≤ (90073468296486292861 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G009082P02AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (192589239018750000000 : Int) := by decide +kernel
  have hInt35 : 0 < (8 : Int) := by decide +kernel
  have hInt36 : (90073468296486292861 : Int) * 8 < (5 : Int) * 192589239018750000000 := by decide +kernel
  have hBridge37 : q11EdgeS005G009082P02AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS005G009082P02AtanIndex]
theorem q11EdgeS005G009082P02AtanRatio_exact : (q11EdgeS005G009082P02AtanReduced - (q11EdgeS005G009082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS005G009082P02AtanReduced * ((q11EdgeS005G009082P02AtanIndex : Rat) / 4)) = q11EdgeS005G009082P02AtanRatio := by
  have hBridge1 : q11EdgeS005G009082P02AtanReduced = N3.frac (90073468296486292861) (192589239018750000000) := by simp only [q11EdgeS005G009082P02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS005G009082P02AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS005G009082P02AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G009082P02AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G009082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (192589239018750000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (192589239018750000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((90073468296486292861 : Int) * 2 - (1 : Int) * 192589239018750000000) * (192589239018750000000 : Int) = (-6221151212888707139 : Int) * 192589239018750000000 * 2 := by decide +kernel
  have hBridge16 : (q11EdgeS005G009082P02AtanReduced - ((q11EdgeS005G009082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (-6221151212888707139) (192589239018750000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (192589239018750000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (385178478037500000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (90073468296486292861 : Int) * (1 : Int) * (385178478037500000000 : Int) = (90073468296486292861 : Int) * 192589239018750000000 * 2 := by decide +kernel
  have hBridge22 : (q11EdgeS005G009082P02AtanReduced * ((q11EdgeS005G009082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (90073468296486292861) (385178478037500000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (385178478037500000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (385178478037500000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 385178478037500000000 + (90073468296486292861 : Int) * 1) * (385178478037500000000 : Int) = (475251946333986292861 : Int) * 1 * 385178478037500000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G009082P02AtanReduced * ((q11EdgeS005G009082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (475251946333986292861) (385178478037500000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (192589239018750000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (385178478037500000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (475251946333986292861 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (475251946333986292861 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-6221151212888707139 : Int) * 385178478037500000000 * (475251946333986292861 : Int) = (-12442302425777414278 : Int) * 192589239018750000000 * (475251946333986292861 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G009082P02AtanReduced - ((q11EdgeS005G009082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G009082P02AtanReduced * ((q11EdgeS005G009082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-12442302425777414278) (475251946333986292861) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G009082P02AtanRatio = N3.frac (-12442302425777414278) (475251946333986292861) := by simp only [q11EdgeS005G009082P02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (475251946333986292861 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (475251946333986292861 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-12442302425777414278 : Int) * 475251946333986292861 = (-12442302425777414278 : Int) * 475251946333986292861 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G009082P02AtanReduced - ((q11EdgeS005G009082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G009082P02AtanReduced * ((q11EdgeS005G009082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G009082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G009082P02AtanDown_exact : rdn q11EdgeS005G009082P02AtanRatio = q11EdgeS005G009082P02AtanDown := by
  have hBridge1 : q11EdgeS005G009082P02AtanRatio = N3.frac (-12442302425777414278) (475251946333986292861) := by simp only [q11EdgeS005G009082P02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (475251946333986292861 : Nat) := by decide +kernel
  have hInt3 : (-28785692093 : Int) * 475251946333986292861 ≤ (-12442302425777414278 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-12442302425777414278 : Int) * 1099511627776 < ((-28785692093 : Int)+1) * 475251946333986292861 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G009082P02AtanRatio) = N3.frac (-28785692093) 1099511627776 := root129_rdn_cert (-28785692093 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G009082P02AtanDown = N3.frac (-28785692093) (1099511627776) := by simp only [q11EdgeS005G009082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-28785692093 : Int) * 1099511627776 = (-28785692093 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G009082P02AtanRatio) = q11EdgeS005G009082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G009082P02AtanUp_exact : rup q11EdgeS005G009082P02AtanRatio = q11EdgeS005G009082P02AtanUp := by
  have hBridge1 : q11EdgeS005G009082P02AtanRatio = N3.frac (-12442302425777414278) (475251946333986292861) := by simp only [q11EdgeS005G009082P02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (475251946333986292861 : Nat) := by decide +kernel
  have hInt3 : ((-28785692092 : Int)-1) * 475251946333986292861 < (-12442302425777414278 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-12442302425777414278 : Int) * 1099511627776 ≤ (-28785692092 : Int) * 475251946333986292861 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G009082P02AtanRatio) = N3.frac (-28785692092) 1099511627776 := root129_rup_cert (-28785692092 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G009082P02AtanUp = N3.frac (-7196423023) (274877906944) := by simp only [q11EdgeS005G009082P02AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-28785692092 : Int) * 274877906944 = (-7196423023 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G009082P02AtanRatio) = q11EdgeS005G009082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G009082P02AtanH0 : Rat := ((8945452418130714215755732376747484301299379119882884270791017314012260103545723621955350277356558391504247072267636941569933 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS005G009082P02AtanH1 : Rat := ((2466050944699708430184326047862923316574489955656299364203692878542390016547239621995092172275510043 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS005G009082P02AtanH2 : Rat := ((1223825878530732654044728825547191178260809202131526885542424452529166713213 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS005G009082P02AtanH3 : Rat := ((144611571729075312899710275799187730874655880397039 : Rat) / (693 * 2 ^ 160))
def q11EdgeS005G009082P02AtanH4 : Rat := ((13290726471137463897282095 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G009082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G009082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G009082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G009082P02AtanP1 : Rat := ((828616069273002720649 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G009082P02AtanP2 : Rat := ((686604590257441643495489503043755930981201 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G009082P02AtanP3 : Rat := ((568931596723921913780505379235499143216044421168266741073519449 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G009082P02AtanP4 : Rat := ((471425863362589328228569673978982298854017523777318193098755753162237625506615402401 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G009082P02AtanP5 : Rat := ((390631045853140434100398754916768677823116314240834611402803834929352717041217745084309383472160926878249 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G009082P02AtanP6 : Rat := ((323683161750831316097097575441705038908168132233506399551058961202695266471727147365597224792548965734390895172096527381263601 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G009082P02AtanH6_exact : hsum (-q11EdgeS005G009082P02AtanDown ^ 2) 6 0 = q11EdgeS005G009082P02AtanH6 := by
  have hBridge1 : q11EdgeS005G009082P02AtanDown = N3.frac (-28785692093) (1099511627776) := by simp only [q11EdgeS005G009082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-28785692093 : Int) * (-28785692093 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (828616069273002720649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G009082P02AtanDown * q11EdgeS005G009082P02AtanDown) = N3.frac (828616069273002720649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082P02AtanDown ^ 2) = (q11EdgeS005G009082P02AtanDown * q11EdgeS005G009082P02AtanDown) := pow_two q11EdgeS005G009082P02AtanDown
  have hBridge8 : (q11EdgeS005G009082P02AtanDown ^ 2) = N3.frac (828616069273002720649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G009082P02AtanDown ^ 2)) = N3.frac (-828616069273002720649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (828616069273002720649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G009082P02AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G009082P02AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G009082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G009082P02AtanH5_exact : hsum (-q11EdgeS005G009082P02AtanDown ^ 2) 5 1 = q11EdgeS005G009082P02AtanH5 := by
  have hBridge1 : q11EdgeS005G009082P02AtanDown = N3.frac (-28785692093) (1099511627776) := by simp only [q11EdgeS005G009082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-28785692093 : Int) * (-28785692093 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (828616069273002720649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G009082P02AtanDown * q11EdgeS005G009082P02AtanDown) = N3.frac (828616069273002720649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082P02AtanDown ^ 2) = (q11EdgeS005G009082P02AtanDown * q11EdgeS005G009082P02AtanDown) := pow_two q11EdgeS005G009082P02AtanDown
  have hBridge8 : (q11EdgeS005G009082P02AtanDown ^ 2) = N3.frac (828616069273002720649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G009082P02AtanDown ^ 2)) = N3.frac (-828616069273002720649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (828616069273002720649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G009082P02AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G009082P02AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G009082P02AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G009082P02AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-828616069273002720649 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G009082P02AtanDown ^ 2)) * q11EdgeS005G009082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G009082P02AtanDown ^ 2)) * q11EdgeS005G009082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G009082P02AtanDown ^ 2)) * q11EdgeS005G009082P02AtanH6)) = q11EdgeS005G009082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G009082P02AtanDown ^ 2) 5 0 q11EdgeS005G009082P02AtanH6 q11EdgeS005G009082P02AtanH5 q11EdgeS005G009082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_43811c1ff388ff8d : q11EdgeS005G009082P02AtanH4 = N3.frac (13290726471137463897282095) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G009082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082P02AtanH4_exact : hsum (-q11EdgeS005G009082P02AtanDown ^ 2) 4 2 = q11EdgeS005G009082P02AtanH4 := by
  have hBridge1 : q11EdgeS005G009082P02AtanDown = N3.frac (-28785692093) (1099511627776) := by simp only [q11EdgeS005G009082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-28785692093 : Int) * (-28785692093 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (828616069273002720649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G009082P02AtanDown * q11EdgeS005G009082P02AtanDown) = N3.frac (828616069273002720649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082P02AtanDown ^ 2) = (q11EdgeS005G009082P02AtanDown * q11EdgeS005G009082P02AtanDown) := pow_two q11EdgeS005G009082P02AtanDown
  have hBridge8 : (q11EdgeS005G009082P02AtanDown ^ 2) = N3.frac (828616069273002720649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G009082P02AtanDown ^ 2)) = N3.frac (-828616069273002720649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (828616069273002720649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G009082P02AtanH4 = N3.frac (13290726471137463897282095) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_43811c1ff388ff8d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G009082P02AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G009082P02AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-828616069273002720649 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-828616069273002720649 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G009082P02AtanDown ^ 2)) * q11EdgeS005G009082P02AtanH5) = N3.frac (-828616069273002720649) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-828616069273002720649 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13290726471137463897282095 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G009082P02AtanDown ^ 2)) * q11EdgeS005G009082P02AtanH5)) = N3.frac (13290726471137463897282095) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13290726471137463897282095 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13290726471137463897282095 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G009082P02AtanDown ^ 2)) * q11EdgeS005G009082P02AtanH5)) = q11EdgeS005G009082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G009082P02AtanDown ^ 2) 4 1 q11EdgeS005G009082P02AtanH5 q11EdgeS005G009082P02AtanH4 q11EdgeS005G009082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_7414a47ff5cb8d49 : q11EdgeS005G009082P02AtanH3 = N3.frac (144611571729075312899710275799187730874655880397039) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G009082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082P02AtanH3_exact : hsum (-q11EdgeS005G009082P02AtanDown ^ 2) 3 3 = q11EdgeS005G009082P02AtanH3 := by
  have hBridge1 : q11EdgeS005G009082P02AtanDown = N3.frac (-28785692093) (1099511627776) := by simp only [q11EdgeS005G009082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-28785692093 : Int) * (-28785692093 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (828616069273002720649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G009082P02AtanDown * q11EdgeS005G009082P02AtanDown) = N3.frac (828616069273002720649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082P02AtanDown ^ 2) = (q11EdgeS005G009082P02AtanDown * q11EdgeS005G009082P02AtanDown) := pow_two q11EdgeS005G009082P02AtanDown
  have hBridge8 : (q11EdgeS005G009082P02AtanDown ^ 2) = N3.frac (828616069273002720649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G009082P02AtanDown ^ 2)) = N3.frac (-828616069273002720649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (828616069273002720649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G009082P02AtanH3 = N3.frac (144611571729075312899710275799187730874655880397039) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7414a47ff5cb8d49
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G009082P02AtanH4 = N3.frac (13290726471137463897282095) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_43811c1ff388ff8d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-828616069273002720649 : Int) * (13290726471137463897282095 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-11012909526296571779217519960612581611634479655 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G009082P02AtanDown ^ 2)) * q11EdgeS005G009082P02AtanH4) = N3.frac (-11012909526296571779217519960612581611634479655) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-11012909526296571779217519960612581611634479655 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144611571729075312899710275799187730874655880397039 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G009082P02AtanDown ^ 2)) * q11EdgeS005G009082P02AtanH4)) = N3.frac (144611571729075312899710275799187730874655880397039) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144611571729075312899710275799187730874655880397039 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144611571729075312899710275799187730874655880397039 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G009082P02AtanDown ^ 2)) * q11EdgeS005G009082P02AtanH4)) = q11EdgeS005G009082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G009082P02AtanDown ^ 2) 3 2 q11EdgeS005G009082P02AtanH4 q11EdgeS005G009082P02AtanH3 q11EdgeS005G009082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_4c19c2190890c4cd : q11EdgeS005G009082P02AtanH2 = N3.frac (1223825878530732654044728825547191178260809202131526885542424452529166713213) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G009082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082P02AtanH2_exact : hsum (-q11EdgeS005G009082P02AtanDown ^ 2) 2 4 = q11EdgeS005G009082P02AtanH2 := by
  have hBridge1 : q11EdgeS005G009082P02AtanDown = N3.frac (-28785692093) (1099511627776) := by simp only [q11EdgeS005G009082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-28785692093 : Int) * (-28785692093 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (828616069273002720649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G009082P02AtanDown * q11EdgeS005G009082P02AtanDown) = N3.frac (828616069273002720649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082P02AtanDown ^ 2) = (q11EdgeS005G009082P02AtanDown * q11EdgeS005G009082P02AtanDown) := pow_two q11EdgeS005G009082P02AtanDown
  have hBridge8 : (q11EdgeS005G009082P02AtanDown ^ 2) = N3.frac (828616069273002720649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G009082P02AtanDown ^ 2)) = N3.frac (-828616069273002720649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (828616069273002720649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G009082P02AtanH2 = N3.frac (1223825878530732654044728825547191178260809202131526885542424452529166713213) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4c19c2190890c4cd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G009082P02AtanH3 = N3.frac (144611571729075312899710275799187730874655880397039) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7414a47ff5cb8d49
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-828616069273002720649 : Int) * (144611571729075312899710275799187730874655880397039 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-119827472137537271299268493530270641527427680655410487169728993323758311 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G009082P02AtanDown ^ 2)) * q11EdgeS005G009082P02AtanH3) = N3.frac (-119827472137537271299268493530270641527427680655410487169728993323758311) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-119827472137537271299268493530270641527427680655410487169728993323758311 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1223825878530732654044728825547191178260809202131526885542424452529166713213 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G009082P02AtanDown ^ 2)) * q11EdgeS005G009082P02AtanH3)) = N3.frac (1223825878530732654044728825547191178260809202131526885542424452529166713213) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1223825878530732654044728825547191178260809202131526885542424452529166713213 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1223825878530732654044728825547191178260809202131526885542424452529166713213 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G009082P02AtanDown ^ 2)) * q11EdgeS005G009082P02AtanH3)) = q11EdgeS005G009082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G009082P02AtanDown ^ 2) 2 3 q11EdgeS005G009082P02AtanH3 q11EdgeS005G009082P02AtanH2 q11EdgeS005G009082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_e8a13ea1698dad75 : q11EdgeS005G009082P02AtanH1 = N3.frac (2466050944699708430184326047862923316574489955656299364203692878542390016547239621995092172275510043) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G009082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082P02AtanH1_exact : hsum (-q11EdgeS005G009082P02AtanDown ^ 2) 1 5 = q11EdgeS005G009082P02AtanH1 := by
  have hBridge1 : q11EdgeS005G009082P02AtanDown = N3.frac (-28785692093) (1099511627776) := by simp only [q11EdgeS005G009082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-28785692093 : Int) * (-28785692093 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (828616069273002720649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G009082P02AtanDown * q11EdgeS005G009082P02AtanDown) = N3.frac (828616069273002720649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082P02AtanDown ^ 2) = (q11EdgeS005G009082P02AtanDown * q11EdgeS005G009082P02AtanDown) := pow_two q11EdgeS005G009082P02AtanDown
  have hBridge8 : (q11EdgeS005G009082P02AtanDown ^ 2) = N3.frac (828616069273002720649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G009082P02AtanDown ^ 2)) = N3.frac (-828616069273002720649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (828616069273002720649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G009082P02AtanH1 = N3.frac (2466050944699708430184326047862923316574489955656299364203692878542390016547239621995092172275510043) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e8a13ea1698dad75
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G009082P02AtanH2 = N3.frac (1223825878530732654044728825547191178260809202131526885542424452529166713213) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4c19c2190890c4cd
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-828616069273002720649 : Int) * (1223825878530732654044728825547191178260809202131526885542424452529166713213 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-1014081788942714981924022762909375791633767665634585085140178492273766729400213281429038136235237 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G009082P02AtanDown ^ 2)) * q11EdgeS005G009082P02AtanH2) = N3.frac (-1014081788942714981924022762909375791633767665634585085140178492273766729400213281429038136235237) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-1014081788942714981924022762909375791633767665634585085140178492273766729400213281429038136235237 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2466050944699708430184326047862923316574489955656299364203692878542390016547239621995092172275510043 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G009082P02AtanDown ^ 2)) * q11EdgeS005G009082P02AtanH2)) = N3.frac (2466050944699708430184326047862923316574489955656299364203692878542390016547239621995092172275510043) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2466050944699708430184326047862923316574489955656299364203692878542390016547239621995092172275510043 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2466050944699708430184326047862923316574489955656299364203692878542390016547239621995092172275510043 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G009082P02AtanDown ^ 2)) * q11EdgeS005G009082P02AtanH2)) = q11EdgeS005G009082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G009082P02AtanDown ^ 2) 1 4 q11EdgeS005G009082P02AtanH2 q11EdgeS005G009082P02AtanH1 q11EdgeS005G009082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_d011603a54239d1a : q11EdgeS005G009082P02AtanH0 = N3.frac (8945452418130714215755732376747484301299379119882884270791017314012260103545723621955350277356558391504247072267636941569933) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G009082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082P02AtanH0_exact : hsum (-q11EdgeS005G009082P02AtanDown ^ 2) 0 6 = q11EdgeS005G009082P02AtanH0 := by
  have hBridge1 : q11EdgeS005G009082P02AtanDown = N3.frac (-28785692093) (1099511627776) := by simp only [q11EdgeS005G009082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-28785692093 : Int) * (-28785692093 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (828616069273002720649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G009082P02AtanDown * q11EdgeS005G009082P02AtanDown) = N3.frac (828616069273002720649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082P02AtanDown ^ 2) = (q11EdgeS005G009082P02AtanDown * q11EdgeS005G009082P02AtanDown) := pow_two q11EdgeS005G009082P02AtanDown
  have hBridge8 : (q11EdgeS005G009082P02AtanDown ^ 2) = N3.frac (828616069273002720649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G009082P02AtanDown ^ 2)) = N3.frac (-828616069273002720649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (828616069273002720649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G009082P02AtanH0 = N3.frac (8945452418130714215755732376747484301299379119882884270791017314012260103545723621955350277356558391504247072267636941569933) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d011603a54239d1a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G009082P02AtanH1 = N3.frac (2466050944699708430184326047862923316574489955656299364203692878542390016547239621995092172275510043) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e8a13ea1698dad75
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-828616069273002720649 : Int) * (2466050944699708430184326047862923316574489955656299364203692878542390016547239621995092172275510043 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-2043409440424047402027554242951843253051452270375201167217356401083906742631117436370871759119194421157418617933122977907 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G009082P02AtanDown ^ 2)) * q11EdgeS005G009082P02AtanH1) = N3.frac (-2043409440424047402027554242951843253051452270375201167217356401083906742631117436370871759119194421157418617933122977907) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-2043409440424047402027554242951843253051452270375201167217356401083906742631117436370871759119194421157418617933122977907 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8945452418130714215755732376747484301299379119882884270791017314012260103545723621955350277356558391504247072267636941569933 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G009082P02AtanDown ^ 2)) * q11EdgeS005G009082P02AtanH1)) = N3.frac (8945452418130714215755732376747484301299379119882884270791017314012260103545723621955350277356558391504247072267636941569933) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8945452418130714215755732376747484301299379119882884270791017314012260103545723621955350277356558391504247072267636941569933 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8945452418130714215755732376747484301299379119882884270791017314012260103545723621955350277356558391504247072267636941569933 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G009082P02AtanDown ^ 2)) * q11EdgeS005G009082P02AtanH1)) = q11EdgeS005G009082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G009082P02AtanDown ^ 2) 0 5 q11EdgeS005G009082P02AtanH1 q11EdgeS005G009082P02AtanH0 q11EdgeS005G009082P02AtanH1_exact hBridge33
theorem q11EdgeS005G009082P02AtanP0_exact : (q11EdgeS005G009082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G009082P02AtanP0 := by
  have hBridge1 : q11EdgeS005G009082P02AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G009082P02AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G009082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_d67f18237c5f31f6 : q11EdgeS005G009082P02AtanP1 = N3.frac (828616069273002720649) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G009082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082P02AtanP1_exact : (q11EdgeS005G009082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G009082P02AtanP1 := by
  have hBridge1 : q11EdgeS005G009082P02AtanP1 = N3.frac (828616069273002720649) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d67f18237c5f31f6
  have hBridge2 : q11EdgeS005G009082P02AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G009082P02AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G009082P02AtanDown = N3.frac (-28785692093) (1099511627776) := by simp only [q11EdgeS005G009082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-28785692093 : Int) * (-28785692093 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (828616069273002720649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G009082P02AtanDown * q11EdgeS005G009082P02AtanDown) = N3.frac (828616069273002720649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G009082P02AtanDown ^ 2) = (q11EdgeS005G009082P02AtanDown * q11EdgeS005G009082P02AtanDown) := pow_two q11EdgeS005G009082P02AtanDown
  have hBridge10 : (q11EdgeS005G009082P02AtanDown ^ 2) = N3.frac (828616069273002720649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (828616069273002720649 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (828616069273002720649 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G009082P02AtanP0 * (q11EdgeS005G009082P02AtanDown ^ 2)) = N3.frac (828616069273002720649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (828616069273002720649 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (828616069273002720649 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G009082P02AtanP0 * (q11EdgeS005G009082P02AtanDown ^ 2)) = q11EdgeS005G009082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G009082P02AtanDown ^ 2) 0 q11EdgeS005G009082P02AtanP0 q11EdgeS005G009082P02AtanP1 q11EdgeS005G009082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_a6d40527f004b955 : q11EdgeS005G009082P02AtanP2 = N3.frac (686604590257441643495489503043755930981201) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G009082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082P02AtanP2_exact : (q11EdgeS005G009082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G009082P02AtanP2 := by
  have hBridge1 : q11EdgeS005G009082P02AtanP2 = N3.frac (686604590257441643495489503043755930981201) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a6d40527f004b955
  have hBridge2 : q11EdgeS005G009082P02AtanP1 = N3.frac (828616069273002720649) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d67f18237c5f31f6
  have hBridge3 : q11EdgeS005G009082P02AtanDown = N3.frac (-28785692093) (1099511627776) := by simp only [q11EdgeS005G009082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-28785692093 : Int) * (-28785692093 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (828616069273002720649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G009082P02AtanDown * q11EdgeS005G009082P02AtanDown) = N3.frac (828616069273002720649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G009082P02AtanDown ^ 2) = (q11EdgeS005G009082P02AtanDown * q11EdgeS005G009082P02AtanDown) := pow_two q11EdgeS005G009082P02AtanDown
  have hBridge10 : (q11EdgeS005G009082P02AtanDown ^ 2) = N3.frac (828616069273002720649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (828616069273002720649 : Int) * (828616069273002720649 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (686604590257441643495489503043755930981201 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G009082P02AtanP1 * (q11EdgeS005G009082P02AtanDown ^ 2)) = N3.frac (686604590257441643495489503043755930981201) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (686604590257441643495489503043755930981201 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (686604590257441643495489503043755930981201 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G009082P02AtanP1 * (q11EdgeS005G009082P02AtanDown ^ 2)) = q11EdgeS005G009082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G009082P02AtanDown ^ 2) 1 q11EdgeS005G009082P02AtanP1 q11EdgeS005G009082P02AtanP2 q11EdgeS005G009082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_197f8f44a94b1fea : q11EdgeS005G009082P02AtanP3 = N3.frac (568931596723921913780505379235499143216044421168266741073519449) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G009082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082P02AtanP3_exact : (q11EdgeS005G009082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G009082P02AtanP3 := by
  have hBridge1 : q11EdgeS005G009082P02AtanP3 = N3.frac (568931596723921913780505379235499143216044421168266741073519449) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_197f8f44a94b1fea
  have hBridge2 : q11EdgeS005G009082P02AtanP2 = N3.frac (686604590257441643495489503043755930981201) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a6d40527f004b955
  have hBridge3 : q11EdgeS005G009082P02AtanDown = N3.frac (-28785692093) (1099511627776) := by simp only [q11EdgeS005G009082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-28785692093 : Int) * (-28785692093 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (828616069273002720649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G009082P02AtanDown * q11EdgeS005G009082P02AtanDown) = N3.frac (828616069273002720649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G009082P02AtanDown ^ 2) = (q11EdgeS005G009082P02AtanDown * q11EdgeS005G009082P02AtanDown) := pow_two q11EdgeS005G009082P02AtanDown
  have hBridge10 : (q11EdgeS005G009082P02AtanDown ^ 2) = N3.frac (828616069273002720649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (686604590257441643495489503043755930981201 : Int) * (828616069273002720649 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (568931596723921913780505379235499143216044421168266741073519449 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G009082P02AtanP2 * (q11EdgeS005G009082P02AtanDown ^ 2)) = N3.frac (568931596723921913780505379235499143216044421168266741073519449) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (568931596723921913780505379235499143216044421168266741073519449 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (568931596723921913780505379235499143216044421168266741073519449 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G009082P02AtanP2 * (q11EdgeS005G009082P02AtanDown ^ 2)) = q11EdgeS005G009082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G009082P02AtanDown ^ 2) 2 q11EdgeS005G009082P02AtanP2 q11EdgeS005G009082P02AtanP3 q11EdgeS005G009082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_73c1965cc49ca755 : q11EdgeS005G009082P02AtanP4 = N3.frac (471425863362589328228569673978982298854017523777318193098755753162237625506615402401) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G009082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082P02AtanP4_exact : (q11EdgeS005G009082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G009082P02AtanP4 := by
  have hBridge1 : q11EdgeS005G009082P02AtanP4 = N3.frac (471425863362589328228569673978982298854017523777318193098755753162237625506615402401) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_73c1965cc49ca755
  have hBridge2 : q11EdgeS005G009082P02AtanP3 = N3.frac (568931596723921913780505379235499143216044421168266741073519449) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_197f8f44a94b1fea
  have hBridge3 : q11EdgeS005G009082P02AtanDown = N3.frac (-28785692093) (1099511627776) := by simp only [q11EdgeS005G009082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-28785692093 : Int) * (-28785692093 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (828616069273002720649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G009082P02AtanDown * q11EdgeS005G009082P02AtanDown) = N3.frac (828616069273002720649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G009082P02AtanDown ^ 2) = (q11EdgeS005G009082P02AtanDown * q11EdgeS005G009082P02AtanDown) := pow_two q11EdgeS005G009082P02AtanDown
  have hBridge10 : (q11EdgeS005G009082P02AtanDown ^ 2) = N3.frac (828616069273002720649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (568931596723921913780505379235499143216044421168266741073519449 : Int) * (828616069273002720649 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (471425863362589328228569673978982298854017523777318193098755753162237625506615402401 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G009082P02AtanP3 * (q11EdgeS005G009082P02AtanDown ^ 2)) = N3.frac (471425863362589328228569673978982298854017523777318193098755753162237625506615402401) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (471425863362589328228569673978982298854017523777318193098755753162237625506615402401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (471425863362589328228569673978982298854017523777318193098755753162237625506615402401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G009082P02AtanP3 * (q11EdgeS005G009082P02AtanDown ^ 2)) = q11EdgeS005G009082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G009082P02AtanDown ^ 2) 3 q11EdgeS005G009082P02AtanP3 q11EdgeS005G009082P02AtanP4 q11EdgeS005G009082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_1c1994c0229fac79 : q11EdgeS005G009082P02AtanP5 = N3.frac (390631045853140434100398754916768677823116314240834611402803834929352717041217745084309383472160926878249) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G009082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082P02AtanP5_exact : (q11EdgeS005G009082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G009082P02AtanP5 := by
  have hBridge1 : q11EdgeS005G009082P02AtanP5 = N3.frac (390631045853140434100398754916768677823116314240834611402803834929352717041217745084309383472160926878249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1c1994c0229fac79
  have hBridge2 : q11EdgeS005G009082P02AtanP4 = N3.frac (471425863362589328228569673978982298854017523777318193098755753162237625506615402401) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_73c1965cc49ca755
  have hBridge3 : q11EdgeS005G009082P02AtanDown = N3.frac (-28785692093) (1099511627776) := by simp only [q11EdgeS005G009082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-28785692093 : Int) * (-28785692093 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (828616069273002720649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G009082P02AtanDown * q11EdgeS005G009082P02AtanDown) = N3.frac (828616069273002720649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G009082P02AtanDown ^ 2) = (q11EdgeS005G009082P02AtanDown * q11EdgeS005G009082P02AtanDown) := pow_two q11EdgeS005G009082P02AtanDown
  have hBridge10 : (q11EdgeS005G009082P02AtanDown ^ 2) = N3.frac (828616069273002720649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (471425863362589328228569673978982298854017523777318193098755753162237625506615402401 : Int) * (828616069273002720649 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (390631045853140434100398754916768677823116314240834611402803834929352717041217745084309383472160926878249 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G009082P02AtanP4 * (q11EdgeS005G009082P02AtanDown ^ 2)) = N3.frac (390631045853140434100398754916768677823116314240834611402803834929352717041217745084309383472160926878249) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (390631045853140434100398754916768677823116314240834611402803834929352717041217745084309383472160926878249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (390631045853140434100398754916768677823116314240834611402803834929352717041217745084309383472160926878249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G009082P02AtanP4 * (q11EdgeS005G009082P02AtanDown ^ 2)) = q11EdgeS005G009082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G009082P02AtanDown ^ 2) 4 q11EdgeS005G009082P02AtanP4 q11EdgeS005G009082P02AtanP5 q11EdgeS005G009082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_c673f6311bdcd0d3 : q11EdgeS005G009082P02AtanP6 = N3.frac (323683161750831316097097575441705038908168132233506399551058961202695266471727147365597224792548965734390895172096527381263601) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G009082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082P02AtanP6_exact : (q11EdgeS005G009082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G009082P02AtanP6 := by
  have hBridge1 : q11EdgeS005G009082P02AtanP6 = N3.frac (323683161750831316097097575441705038908168132233506399551058961202695266471727147365597224792548965734390895172096527381263601) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_c673f6311bdcd0d3
  have hBridge2 : q11EdgeS005G009082P02AtanP5 = N3.frac (390631045853140434100398754916768677823116314240834611402803834929352717041217745084309383472160926878249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1c1994c0229fac79
  have hBridge3 : q11EdgeS005G009082P02AtanDown = N3.frac (-28785692093) (1099511627776) := by simp only [q11EdgeS005G009082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-28785692093 : Int) * (-28785692093 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (828616069273002720649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G009082P02AtanDown * q11EdgeS005G009082P02AtanDown) = N3.frac (828616069273002720649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G009082P02AtanDown ^ 2) = (q11EdgeS005G009082P02AtanDown * q11EdgeS005G009082P02AtanDown) := pow_two q11EdgeS005G009082P02AtanDown
  have hBridge10 : (q11EdgeS005G009082P02AtanDown ^ 2) = N3.frac (828616069273002720649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (390631045853140434100398754916768677823116314240834611402803834929352717041217745084309383472160926878249 : Int) * (828616069273002720649 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (323683161750831316097097575441705038908168132233506399551058961202695266471727147365597224792548965734390895172096527381263601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G009082P02AtanP5 * (q11EdgeS005G009082P02AtanDown ^ 2)) = N3.frac (323683161750831316097097575441705038908168132233506399551058961202695266471727147365597224792548965734390895172096527381263601) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (323683161750831316097097575441705038908168132233506399551058961202695266471727147365597224792548965734390895172096527381263601 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (323683161750831316097097575441705038908168132233506399551058961202695266471727147365597224792548965734390895172096527381263601 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G009082P02AtanP5 * (q11EdgeS005G009082P02AtanDown ^ 2)) = q11EdgeS005G009082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G009082P02AtanDown ^ 2) 5 q11EdgeS005G009082P02AtanP5 q11EdgeS005G009082P02AtanP6 q11EdgeS005G009082P02AtanP5_exact hBridge19
def q11EdgeS005G009082P02AtanSeries : QI := ⟨((-4046895509192089449822176161007202028004795722777559201224738203572568975395844636030431196299487389804699641458406242984730546171047502484540422024335093557717 : Rat) / (45045 * 2 ^ 520)), ((-4046895509051470286308622405203770335578728219822456203022300386675078288634632576398659166947787593005155693166951849997554202212488635004538709597628212811307 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS005G009082P02AtanShifted : QI := ⟨((6450536396994752886715104869634569877445948653410608121293671914878396737563302821241131060514188159516836529981599016870974024509366703870366614147776926064083992089876475963 : Rat) / (4295825958251953125 * 2 ^ 520)), ((1290107279401632675038718112925016608960330541909966123406881749946599305300065556597684495063725035491347086151468347746784917590545854642503322989799954969452058018656345281 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS005G009082P02AtanPositive : QI := ⟨((6450536396994752886715104869634569877445948653410608121293671914878396737563302821241131060514188159516836529981599016870974024509366703870366614147776926064083992089876475963 : Rat) / (4295825958251953125 * 2 ^ 520)), ((1290107279401632675038718112925016608960330541909966123406881749946599305300065556597684495063725035491347086151468347746784917590545854642503322989799954969452058018656345281 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS005G009082P02AtanValue : QI := ⟨((481006819207 : Rat) / 1099511627776), ((481006819209 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_b4d6fb651eff0885 : q11EdgeS005G009082P02AtanSeries.lo = N3.frac (-4046895509192089449822176161007202028004795722777559201224738203572568975395844636030431196299487389804699641458406242984730546171047502484540422024335093557717) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G009082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_673387118ebe2701 : q11EdgeS005G009082P02AtanSeries.hi = N3.frac (-4046895509051470286308622405203770335578728219822456203022300386675078288634632576398659166947787593005155693166951849997554202212488635004538709597628212811307) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G009082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082P02AtanSeries_exact : atser q11EdgeS005G009082P02AtanRatio = q11EdgeS005G009082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G009082P02AtanRatio q11EdgeS005G009082P02AtanDown q11EdgeS005G009082P02AtanUp q11EdgeS005G009082P02AtanH0 q11EdgeS005G009082P02AtanP6 q11EdgeS005G009082P02AtanSeries
    q11EdgeS005G009082P02AtanDown_exact q11EdgeS005G009082P02AtanUp_exact q11EdgeS005G009082P02AtanH0_exact q11EdgeS005G009082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G009082P02AtanDown = N3.frac (-28785692093) (1099511627776) := by simp only [q11EdgeS005G009082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G009082P02AtanUp = N3.frac (-7196423023) (274877906944) := by simp only [q11EdgeS005G009082P02AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G009082P02AtanH0 = N3.frac (8945452418130714215755732376747484301299379119882884270791017314012260103545723621955350277356558391504247072267636941569933) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d011603a54239d1a
  have hBridge7 : q11EdgeS005G009082P02AtanP6 = N3.frac (323683161750831316097097575441705038908168132233506399551058961202695266471727147365597224792548965734390895172096527381263601) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_c673f6311bdcd0d3
  have hInt8 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-28785692093 : Int) * 1 < (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge11 : q11EdgeS005G009082P02AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-28785692093 : Int) * (8945452418130714215755732376747484301299379119882884270791017314012260103545723621955350277356558391504247072267636941569933 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-257501038940893030040922481496764155909555167157022040839743057951388813767695497728483447677948039832016603324092916288744323364639769 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G009082P02AtanDown * q11EdgeS005G009082P02AtanH0) = N3.frac (-257501038940893030040922481496764155909555167157022040839743057951388813767695497728483447677948039832016603324092916288744323364639769) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G009082P02AtanDown) = N3.frac (28785692093) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-28785692093) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (28785692093 : Int) * (323683161750831316097097575441705038908168132233506399551058961202695266471727147365597224792548965734390895172096527381263601 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (9317443829848145051953005297641759720937112757148623595221816689269218902363724153975317813933620328255783929326610882471597635654406893 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G009082P02AtanDown) * q11EdgeS005G009082P02AtanP6) = N3.frac (9317443829848145051953005297641759720937112757148623595221816689269218902363724153975317813933620328255783929326610882471597635654406893) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (9317443829848145051953005297641759720937112757148623595221816689269218902363724153975317813933620328255783929326610882471597635654406893 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (9317443829848145051953005297641759720937112757148623595221816689269218902363724153975317813933620328255783929326610882471597635654406893 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G009082P02AtanDown) * q11EdgeS005G009082P02AtanP6) / (13 : Rat)) = N3.frac (9317443829848145051953005297641759720937112757148623595221816689269218902363724153975317813933620328255783929326610882471597635654406893) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-257501038940893030040922481496764155909555167157022040839743057951388813767695497728483447677948039832016603324092916288744323364639769 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (9317443829848145051953005297641759720937112757148623595221816689269218902363724153975317813933620328255783929326610882471597635654406893 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-4046895509192089449822176161007202028004795722777559201224738203572568975395844636030431196299487389804699641458406242984730546171047502484540422024335093557717 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G009082P02AtanDown * q11EdgeS005G009082P02AtanH0) - (((-q11EdgeS005G009082P02AtanDown) * q11EdgeS005G009082P02AtanP6) / (13 : Rat))) = N3.frac (-4046895509192089449822176161007202028004795722777559201224738203572568975395844636030431196299487389804699641458406242984730546171047502484540422024335093557717) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-257501038940893030040922481496764155909555167157022040839743057951388813767695497728483447677948039832016603324092916288744323364639769 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (9317443829848145051953005297641759720937112757148623595221816689269218902363724153975317813933620328255783929326610882471597635654406893 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-4046895509192089449757606275266354382794761396064901806358644012165529013880957446373795509306106781417650689007846254109917963540814089069012250409250053789227 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G009082P02AtanDown * q11EdgeS005G009082P02AtanH0) + (((-q11EdgeS005G009082P02AtanDown) * q11EdgeS005G009082P02AtanP6) / (13 : Rat))) = N3.frac (-4046895509192089449757606275266354382794761396064901806358644012165529013880957446373795509306106781417650689007846254109917963540814089069012250409250053789227) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-7196423023 : Int) * 1099511627776 - (-28785692093 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := by decide +kernel
  have hBridge44 : (q11EdgeS005G009082P02AtanUp - q11EdgeS005G009082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-4046895509192089449757606275266354382794761396064901806358644012165529013880957446373795509306106781417650689007846254109917963540814089069012250409250053789227 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-4046895509051470286308622405203770335578728219822456203022300386675078288634632576398659166947787593005155693166951849997554202212488635004538709597628212811307 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G009082P02AtanDown * q11EdgeS005G009082P02AtanH0) + (((-q11EdgeS005G009082P02AtanDown) * q11EdgeS005G009082P02AtanP6) / (13 : Rat))) + (q11EdgeS005G009082P02AtanUp - q11EdgeS005G009082P02AtanDown)) = N3.frac (-4046895509051470286308622405203770335578728219822456203022300386675078288634632576398659166947787593005155693166951849997554202212488635004538709597628212811307) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G009082P02AtanSeries.lo = N3.frac (-4046895509192089449822176161007202028004795722777559201224738203572568975395844636030431196299487389804699641458406242984730546171047502484540422024335093557717) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b4d6fb651eff0885
  have hBridge53 : q11EdgeS005G009082P02AtanSeries.hi = N3.frac (-4046895509051470286308622405203770335578728219822456203022300386675078288634632576398659166947787593005155693166951849997554202212488635004538709597628212811307) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_673387118ebe2701
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-4046895509192089449822176161007202028004795722777559201224738203572568975395844636030431196299487389804699641458406242984730546171047502484540422024335093557717 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-4046895509192089449822176161007202028004795722777559201224738203572568975395844636030431196299487389804699641458406242984730546171047502484540422024335093557717 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G009082P02AtanDown * q11EdgeS005G009082P02AtanH0) - (((-q11EdgeS005G009082P02AtanDown) * q11EdgeS005G009082P02AtanP6) / (13 : Rat))) = q11EdgeS005G009082P02AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-4046895509051470286308622405203770335578728219822456203022300386675078288634632576398659166947787593005155693166951849997554202212488635004538709597628212811307 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-4046895509051470286308622405203770335578728219822456203022300386675078288634632576398659166947787593005155693166951849997554202212488635004538709597628212811307 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G009082P02AtanDown * q11EdgeS005G009082P02AtanH0) + (((-q11EdgeS005G009082P02AtanDown) * q11EdgeS005G009082P02AtanP6) / (13 : Rat))) + (q11EdgeS005G009082P02AtanUp - q11EdgeS005G009082P02AtanDown)) = q11EdgeS005G009082P02AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_a4edbc3e98fdff57 : q11EdgeS005G009082P02AtanShifted.lo = N3.frac (6450536396994752886715104869634569877445948653410608121293671914878396737563302821241131060514188159516836529981599016870974024509366703870366614147776926064083992089876475963) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G009082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a7529bfc8d375941 : q11EdgeS005G009082P02AtanShifted.hi = N3.frac (1290107279401632675038718112925016608960330541909966123406881749946599305300065556597684495063725035491347086151468347746784917590545854642503322989799954969452058018656345281) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G009082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082P02AtanShifted_exact : atanS q11EdgeS005G009082P02AtanReduced = q11EdgeS005G009082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G009082P02AtanReduced q11EdgeS005G009082P02AtanRatio q11EdgeS005G009082P02AtanIndex q11EdgeS005G009082P02AtanSeries q11EdgeS005G009082P02AtanShifted
    q11EdgeS005G009082P02AtanIndex_exact q11EdgeS005G009082P02AtanRatio_exact q11EdgeS005G009082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G009082P02AtanSeries.lo = N3.frac (-4046895509192089449822176161007202028004795722777559201224738203572568975395844636030431196299487389804699641458406242984730546171047502484540422024335093557717) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b4d6fb651eff0885
  have hBridge9 : q11EdgeS005G009082P02AtanSeries.hi = N3.frac (-4046895509051470286308622405203770335578728219822456203022300386675078288634632576398659166947787593005155693166951849997554202212488635004538709597628212811307) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_673387118ebe2701
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((463647609000806116214 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-4046895509192089449822176161007202028004795722777559201224738203572568975395844636030431196299487389804699641458406242984730546171047502484540422024335093557717 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (6450536396994752886715104869634569877445948653410608121293671914878396737563302821241131060514188159516836529981599016870974024509366703870366614147776926064083992089876475963 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS005G009082P02AtanSeries.lo) = N3.frac (6450536396994752886715104869634569877445948653410608121293671914878396737563302821241131060514188159516836529981599016870974024509366703870366614147776926064083992089876475963) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((463647609000806116215 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-4046895509051470286308622405203770335578728219822456203022300386675078288634632576398659166947787593005155693166951849997554202212488635004538709597628212811307 : Int) * 1000000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (1290107279401632675038718112925016608960330541909966123406881749946599305300065556597684495063725035491347086151468347746784917590545854642503322989799954969452058018656345281 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS005G009082P02AtanSeries.hi) = N3.frac (1290107279401632675038718112925016608960330541909966123406881749946599305300065556597684495063725035491347086151468347746784917590545854642503322989799954969452058018656345281) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G009082P02AtanShifted.lo = N3.frac (6450536396994752886715104869634569877445948653410608121293671914878396737563302821241131060514188159516836529981599016870974024509366703870366614147776926064083992089876475963) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a4edbc3e98fdff57
  have hBridge21 : q11EdgeS005G009082P02AtanShifted.hi = N3.frac (1290107279401632675038718112925016608960330541909966123406881749946599305300065556597684495063725035491347086151468347746784917590545854642503322989799954969452058018656345281) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a7529bfc8d375941
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (6450536396994752886715104869634569877445948653410608121293671914878396737563302821241131060514188159516836529981599016870974024509366703870366614147776926064083992089876475963 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (6450536396994752886715104869634569877445948653410608121293671914878396737563302821241131060514188159516836529981599016870974024509366703870366614147776926064083992089876475963 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS005G009082P02AtanSeries.lo) = q11EdgeS005G009082P02AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt27 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt28 : (1290107279401632675038718112925016608960330541909966123406881749946599305300065556597684495063725035491347086151468347746784917590545854642503322989799954969452058018656345281 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (1290107279401632675038718112925016608960330541909966123406881749946599305300065556597684495063725035491347086151468347746784917590545854642503322989799954969452058018656345281 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS005G009082P02AtanSeries.hi) = q11EdgeS005G009082P02AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G009082P02AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_bd366d8f0e7f7fa9 : q11EdgeS005G009082P02AtanPositive.lo = N3.frac (6450536396994752886715104869634569877445948653410608121293671914878396737563302821241131060514188159516836529981599016870974024509366703870366614147776926064083992089876475963) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G009082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4465dff8b2315c5e : q11EdgeS005G009082P02AtanPositive.hi = N3.frac (1290107279401632675038718112925016608960330541909966123406881749946599305300065556597684495063725035491347086151468347746784917590545854642503322989799954969452058018656345281) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G009082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082P02AtanPositive_exact : atanP q11EdgeS005G009082P02AtanMagnitude = q11EdgeS005G009082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G009082P02AtanMagnitude q11EdgeS005G009082P02AtanReduced q11EdgeS005G009082P02AtanShifted q11EdgeS005G009082P02AtanPositive
    q11EdgeS005G009082P02AtanReduced_exact q11EdgeS005G009082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G009082P02AtanMagnitude = N3.frac (90073468296486292861) (192589239018750000000) := by simp only [q11EdgeS005G009082P02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (192589239018750000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (90073468296486292861 : Int) * 1 ≤ (1 : Int) * 192589239018750000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G009082P02AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G009082P02AtanShifted.lo = N3.frac (6450536396994752886715104869634569877445948653410608121293671914878396737563302821241131060514188159516836529981599016870974024509366703870366614147776926064083992089876475963) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a4edbc3e98fdff57
  have hBridge10 : q11EdgeS005G009082P02AtanShifted.hi = N3.frac (1290107279401632675038718112925016608960330541909966123406881749946599305300065556597684495063725035491347086151468347746784917590545854642503322989799954969452058018656345281) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a7529bfc8d375941
  have hBridge11 : q11EdgeS005G009082P02AtanPositive.lo = N3.frac (6450536396994752886715104869634569877445948653410608121293671914878396737563302821241131060514188159516836529981599016870974024509366703870366614147776926064083992089876475963) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bd366d8f0e7f7fa9
  have hBridge12 : q11EdgeS005G009082P02AtanPositive.hi = N3.frac (1290107279401632675038718112925016608960330541909966123406881749946599305300065556597684495063725035491347086151468347746784917590545854642503322989799954969452058018656345281) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4465dff8b2315c5e
  have hInt13 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt14 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt15 : (6450536396994752886715104869634569877445948653410608121293671914878396737563302821241131060514188159516836529981599016870974024509366703870366614147776926064083992089876475963 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (6450536396994752886715104869634569877445948653410608121293671914878396737563302821241131060514188159516836529981599016870974024509366703870366614147776926064083992089876475963 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G009082P02AtanShifted.lo = q11EdgeS005G009082P02AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt19 : (1290107279401632675038718112925016608960330541909966123406881749946599305300065556597684495063725035491347086151468347746784917590545854642503322989799954969452058018656345281 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (1290107279401632675038718112925016608960330541909966123406881749946599305300065556597684495063725035491347086151468347746784917590545854642503322989799954969452058018656345281 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G009082P02AtanShifted.hi = q11EdgeS005G009082P02AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G009082P02AtanValue_exact : atanI q11EdgeS005G009082P02AtanArgument = q11EdgeS005G009082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G009082P02AtanArgument q11EdgeS005G009082P02AtanMagnitude q11EdgeS005G009082P02AtanPositive q11EdgeS005G009082P02AtanValue
    q11EdgeS005G009082P02AtanMagnitude_exact q11EdgeS005G009082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G009082P02AtanArgument = N3.frac (90073468296486292861) (192589239018750000000) := by simp only [q11EdgeS005G009082P02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (192589239018750000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 192589239018750000000 ≤ (90073468296486292861 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G009082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G009082P02AtanPositive.lo = N3.frac (6450536396994752886715104869634569877445948653410608121293671914878396737563302821241131060514188159516836529981599016870974024509366703870366614147776926064083992089876475963) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bd366d8f0e7f7fa9
  have hBridge10 : q11EdgeS005G009082P02AtanPositive.hi = N3.frac (1290107279401632675038718112925016608960330541909966123406881749946599305300065556597684495063725035491347086151468347746784917590545854642503322989799954969452058018656345281) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4465dff8b2315c5e
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (481006819207 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (6450536396994752886715104869634569877445948653410608121293671914878396737563302821241131060514188159516836529981599016870974024509366703870366614147776926064083992089876475963 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 706014016882182804950562799734554985773812702163450163812641176665611507765981318406873421127586840953345642085192668852177282249525323085786522456095289124392176848667148288 rfl
  have hInt13 : (6450536396994752886715104869634569877445948653410608121293671914878396737563302821241131060514188159516836529981599016870974024509366703870366614147776926064083992089876475963 : Int) * 1099511627776 < ((481006819207 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 14038973976385988248523850189625365395386051394237535180414844790923423178138875214064816709754448434932823426567401671008841849861415429922931830070248902875607823151332851711 rfl
  have hBridge14 : (rdn q11EdgeS005G009082P02AtanPositive.lo) = N3.frac (481006819207) 1099511627776 := root129_rdn_cert (481006819207 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((481006819209 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (1290107279401632675038718112925016608960330541909966123406881749946599305300065556597684495063725035491347086151468347746784917590545854642503322989799954969452058018656345281 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 141202807973022361205186265441261393755232195339449796841652284850185853473928287318350718523021218775433164870039105363819270095121087717861369368764679686031576263406125055 rfl
  have hInt17 : (1290107279401632675038718112925016608960330541909966123406881749946599305300065556597684495063725035491347086151468347746784917590545854642503322989799954969452058018656345281 : Int) * 1099511627776 ≤ (481006819209 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2807794790680611849489696332430722682476740623940747272003844908667621083707043019175987307653385836401800648860479762608384556327067062883882301136504158713968423736593874944 rfl
  have hBridge18 : (rup q11EdgeS005G009082P02AtanPositive.hi) = N3.frac (481006819209) 1099511627776 := root129_rup_cert (481006819209 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G009082P02AtanValue.lo = N3.frac (481006819207) (1099511627776) := by simp only [q11EdgeS005G009082P02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G009082P02AtanValue.hi = N3.frac (481006819209) (1099511627776) := by simp only [q11EdgeS005G009082P02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (481006819207 : Int) * 1099511627776 = (481006819207 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G009082P02AtanPositive.lo) = q11EdgeS005G009082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (481006819209 : Int) * 1099511627776 = (481006819209 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G009082P02AtanPositive.hi) = q11EdgeS005G009082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G009082P02 : EV := ⟨⟨((49025154977 : Rat) / 549755813888), ((98050309959 : Rat) / 1099511627776)⟩, ⟨((254647444223 : Rat) / 1099511627776), ((509294888451 : Rat) / 2199023255552)⟩, ⟨((481006819207 : Rat) / 1099511627776), ((481006819209 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G009082P02AtU_exact : edge q11EdgeS005G009082P02U q11EdgeS005G009082Y = q11EdgeS005G009082P02 := by
  refine q11Edge082_exact q11EdgeS005G009082P02U q11EdgeS005G009082Y q11EdgeS005G009082P02LogArgument q11EdgeS005G009082P02AtanArgument q11EdgeS005G009082P02LogValue q11EdgeS005G009082P02AtanValue q11EdgeS005G009082P02
    q11EdgeS005G009082P02LogArgument_exact q11EdgeS005G009082P02AtanArgument_exact q11EdgeS005G009082P02LogValue_exact q11EdgeS005G009082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G009082P02U = N3.frac (90073468296486292861) (168657192715339445000) := by simp only [q11EdgeS005G009082P02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 168657192715339445000 ≤ (90073468296486292861 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G009082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (33731438543067889 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 33731438543067889 ≤ (38517847803750000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G009082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G009082P02LogValue.lo = N3.frac (254647444223) (549755813888) := by simp only [q11EdgeS005G009082P02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G009082P02LogValue.hi = N3.frac (509294888451) (1099511627776) := by simp only [q11EdgeS005G009082P02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (254647444223 : Int) * (1099511627776 : Int) = (254647444223 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082P02LogValue.lo) = N3.frac (254647444223) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (509294888451 : Int) * (2199023255552 : Int) = (509294888451 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082P02LogValue.hi) = N3.frac (509294888451) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G009082P02AtanValue.lo = N3.frac (481006819207) (1099511627776) := by simp only [q11EdgeS005G009082P02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G009082P02AtanValue.hi = N3.frac (481006819209) (1099511627776) := by simp only [q11EdgeS005G009082P02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((254647444223 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-844864183553 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082P02LogValue.lo) - (1 : Rat)) = N3.frac (-844864183553) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (168657192715339445000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (14264657269121030967410032640000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (90073468296486292861 : Int) * (-844864183553 : Int) * (14264657269121030967410032640000 : Int) = (-5853834404007532427435724424241 : Int) * 168657192715339445000 * 1099511627776 := by decide +kernel
  have hBridge47 : (q11EdgeS005G009082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082P02LogValue.lo) - (1 : Rat))) = N3.frac (-5853834404007532427435724424241) (14264657269121030967410032640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (33731438543067889 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (2318006806232167532204130304 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (38517847803750000 : Int) * (481006819207 : Int) * (2318006806232167532204130304 : Int) = (1157959215923819891664140625 : Int) * 33731438543067889 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G009082Y * q11EdgeS005G009082P02AtanValue.lo) = N3.frac (1157959215923819891664140625) (2318006806232167532204130304) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (14264657269121030967410032640000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2318006806232167532204130304 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (5011906608069551420981903360000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-5853834404007532427435724424241 : Int) * 2318006806232167532204130304 + (1157959215923819891664140625 : Int) * 14264657269121030967410032640000) * (5011906608069551420981903360000 : Int) = (446942973562369453418022499591 : Int) * 14264657269121030967410032640000 * 2318006806232167532204130304 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G009082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G009082Y * q11EdgeS005G009082P02AtanValue.lo)) = N3.frac (446942973562369453418022499591) (5011906608069551420981903360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((509294888451 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1689728367101 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082P02LogValue.hi) - (1 : Rat)) = N3.frac (-1689728367101) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (168657192715339445000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (370881088997146805152660848640000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (90073468296486292861 : Int) * (-1689728367101 : Int) * (370881088997146805152660848640000 : Int) = (-152199694503745475771846403565961 : Int) * 168657192715339445000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G009082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082P02LogValue.hi) - (1 : Rat))) = N3.frac (-152199694503745475771846403565961) (370881088997146805152660848640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (33731438543067889 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (2318006806232167532204130304 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (38517847803750000 : Int) * (481006819209 : Int) * (2318006806232167532204130304 : Int) = (1157959215928634622639609375 : Int) * 33731438543067889 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G009082Y * q11EdgeS005G009082P02AtanValue.hi) = N3.frac (1157959215928634622639609375) (2318006806232167532204130304) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (370881088997146805152660848640000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (2318006806232167532204130304 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (370881088997146805152660848640000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-152199694503745475771846403565961 : Int) * 2318006806232167532204130304 + (1157959215928634622639609375 : Int) * 370881088997146805152660848640000) * (370881088997146805152660848640000 : Int) = (33073780044836063850491096434039 : Int) * 370881088997146805152660848640000 * 2318006806232167532204130304 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G009082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G009082Y * q11EdgeS005G009082P02AtanValue.hi)) = N3.frac (33073780044836063850491096434039) (370881088997146805152660848640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5011906608069551420981903360000 : Nat) := by decide +kernel
  have hInt79 : (98050309954 : Int) * 5011906608069551420981903360000 ≤ (446942973562369453418022499591 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (446942973562369453418022499591 : Int) * 1099511627776 < ((98050309954 : Int)+1) * 5011906608069551420981903360000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G009082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G009082Y * q11EdgeS005G009082P02AtanValue.lo))) = N3.frac (98050309954) 1099511627776 := root129_rdn_cert (98050309954 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (370881088997146805152660848640000 : Nat) := by decide +kernel
  have hInt83 : ((98050309959 : Int)-1) * 370881088997146805152660848640000 < (33073780044836063850491096434039 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (33073780044836063850491096434039 : Int) * 1099511627776 ≤ (98050309959 : Int) * 370881088997146805152660848640000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G009082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G009082Y * q11EdgeS005G009082P02AtanValue.hi))) = N3.frac (98050309959) 1099511627776 := root129_rup_cert (98050309959 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G009082P02.g.lo = N3.frac (49025154977) (549755813888) := by simp only [q11EdgeS005G009082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (98050309954 : Int) * 549755813888 = (49025154977 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G009082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G009082Y * q11EdgeS005G009082P02AtanValue.lo))) = q11EdgeS005G009082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G009082P02.g.hi = N3.frac (98050309959) (1099511627776) := by simp only [q11EdgeS005G009082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (98050309959 : Int) * 1099511627776 = (98050309959 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G009082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G009082Y * q11EdgeS005G009082P02AtanValue.hi))) = q11EdgeS005G009082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G009082P02.l.lo = N3.frac (254647444223) (1099511627776) := by simp only [q11EdgeS005G009082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (254647444223 : Int) * 1099511627776 = (254647444223 : Int) * 1099511627776 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082P02LogValue.lo) = q11EdgeS005G009082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G009082P02.l.hi = N3.frac (509294888451) (2199023255552) := by simp only [q11EdgeS005G009082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (509294888451 : Int) * 2199023255552 = (509294888451 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082P02LogValue.hi) = q11EdgeS005G009082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G009082P02.a.lo = N3.frac (481006819207) (1099511627776) := by simp only [q11EdgeS005G009082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (481006819207 : Int) * 1099511627776 = (481006819207 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G009082P02AtanValue.lo = q11EdgeS005G009082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G009082P02.a.hi = N3.frac (481006819209) (1099511627776) := by simp only [q11EdgeS005G009082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (481006819209 : Int) * 1099511627776 = (481006819209 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G009082P02AtanValue.hi = q11EdgeS005G009082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G009082P02_exact : edge (q11EdgeS005G009082X - pinnedEdge 2) q11EdgeS005G009082Y = q11EdgeS005G009082P02 := by
  rw [q11EdgeS005G009082P02U_exact]
  exact q11EdgeS005G009082P02AtU_exact

end Li2Lean.P0.Q11Data
end
