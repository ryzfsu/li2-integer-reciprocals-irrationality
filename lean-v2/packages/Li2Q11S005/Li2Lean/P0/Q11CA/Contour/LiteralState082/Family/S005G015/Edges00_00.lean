/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S005G015.Coordinates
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

def q11EdgeS005G015082P00U : Rat := ((163272509467386279 : Rat) / 390560945858605000)
def q11EdgeS005G015082P00LogArgument : Rat := ((200736431869916552169957955797465841 : Rat) / 152537852429968186100652546025000000)
def q11EdgeS005G015082P00AtanArgument : Rat := ((163272509467386279 : Rat) / 417227179750000000)
theorem q11EdgeS005G015082P00U_exact : q11EdgeS005G015082X - pinnedEdge 0 = q11EdgeS005G015082P00U := by
  have hBridge1 : q11EdgeS005G015082X = N3.frac (260912745932037529) (390560945858605000) := by simp only [q11EdgeS005G015082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (390560945858605000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (390560945858605000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((260912745932037529 : Int) * 32 - (8 : Int) * 390560945858605000) * (390560945858605000 : Int) = (163272509467386279 : Int) * 390560945858605000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G015082X - pinnedEdge 0) = N3.frac (163272509467386279) (390560945858605000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G015082P00U = N3.frac (163272509467386279) (390560945858605000) := by simp only [q11EdgeS005G015082P00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (390560945858605000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (390560945858605000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (163272509467386279 : Int) * 390560945858605000 = (163272509467386279 : Int) * 390560945858605000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G015082X - pinnedEdge 0) = q11EdgeS005G015082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G015082P00LogArgument_exact : q11EdgeS005G015082P00U ^ 2 + q11EdgeS005G015082Y ^ 2 = q11EdgeS005G015082P00LogArgument := by
  have hBridge1 : q11EdgeS005G015082P00U = N3.frac (163272509467386279) (390560945858605000) := by simp only [q11EdgeS005G015082P00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (390560945858605000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (390560945858605000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (152537852429968186100652546025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (163272509467386279 : Int) * (163272509467386279 : Int) * (152537852429968186100652546025000000 : Int) = (26657912347777742107457955797465841 : Int) * 390560945858605000 * 390560945858605000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G015082P00U * q11EdgeS005G015082P00U) = N3.frac (26657912347777742107457955797465841) (152537852429968186100652546025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082P00U ^ 2) = (q11EdgeS005G015082P00U * q11EdgeS005G015082P00U) := pow_two q11EdgeS005G015082P00U
  have hBridge8 : (q11EdgeS005G015082P00U ^ 2) = N3.frac (26657912347777742107457955797465841) (152537852429968186100652546025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G015082Y = N3.frac (83445435950000) (78112189171721) := by simp only [q11EdgeS005G015082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (78112189171721 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (78112189171721 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6101514097198727444026101841 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (83445435950000 : Int) * (83445435950000 : Int) * (6101514097198727444026101841 : Int) = (6963140780885552402500000000 : Int) * 78112189171721 * 78112189171721 := by decide +kernel
  have hBridge14 : (q11EdgeS005G015082Y * q11EdgeS005G015082Y) = N3.frac (6963140780885552402500000000) (6101514097198727444026101841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G015082Y ^ 2) = (q11EdgeS005G015082Y * q11EdgeS005G015082Y) := pow_two q11EdgeS005G015082Y
  have hBridge16 : (q11EdgeS005G015082Y ^ 2) = N3.frac (6963140780885552402500000000) (6101514097198727444026101841) := hBridge15.trans hBridge14
  have hInt17 : (152537852429968186100652546025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (6101514097198727444026101841 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (152537852429968186100652546025000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((26657912347777742107457955797465841 : Int) * 6101514097198727444026101841 + (6963140780885552402500000000 : Int) * 152537852429968186100652546025000000) * (152537852429968186100652546025000000 : Int) = (200736431869916552169957955797465841 : Int) * 152537852429968186100652546025000000 * 6101514097198727444026101841 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G015082P00U ^ 2) + (q11EdgeS005G015082Y ^ 2)) = N3.frac (200736431869916552169957955797465841) (152537852429968186100652546025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G015082P00LogArgument = N3.frac (200736431869916552169957955797465841) (152537852429968186100652546025000000) := by simp only [q11EdgeS005G015082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (152537852429968186100652546025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (152537852429968186100652546025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (200736431869916552169957955797465841 : Int) * 152537852429968186100652546025000000 = (200736431869916552169957955797465841 : Int) * 152537852429968186100652546025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G015082P00U ^ 2) + (q11EdgeS005G015082Y ^ 2)) = q11EdgeS005G015082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G015082P00AtanArgument_exact : q11EdgeS005G015082P00U / q11EdgeS005G015082Y = q11EdgeS005G015082P00AtanArgument := by
  have hBridge1 : q11EdgeS005G015082P00U = N3.frac (163272509467386279) (390560945858605000) := by simp only [q11EdgeS005G015082P00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G015082Y = N3.frac (83445435950000) (78112189171721) := by simp only [q11EdgeS005G015082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (390560945858605000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (78112189171721 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (417227179750000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (83445435950000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (163272509467386279 : Int) * 78112189171721 * (417227179750000000 : Int) = (163272509467386279 : Int) * 390560945858605000 * (83445435950000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G015082P00U / q11EdgeS005G015082Y) = N3.frac (163272509467386279) (417227179750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G015082P00AtanArgument = N3.frac (163272509467386279) (417227179750000000) := by simp only [q11EdgeS005G015082P00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (417227179750000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (417227179750000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (163272509467386279 : Int) * 417227179750000000 = (163272509467386279 : Int) * 417227179750000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G015082P00U / q11EdgeS005G015082Y) = q11EdgeS005G015082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G015082P00LogK : Int := 0
def q11EdgeS005G015082P00LogDown : Rat := ((11304163475 : Rat) / 8589934592)
def q11EdgeS005G015082P00LogUp : Rat := ((1446932924801 : Rat) / 1099511627776)
def q11EdgeS005G015082P00LogY : Rat := ((2714228883 : Rat) / 19894098067)
theorem q11EdgeS005G015082P00LogK_exact : logRed q11EdgeS005G015082P00LogArgument = q11EdgeS005G015082P00LogK := by
  have hBridge1 : q11EdgeS005G015082P00LogArgument = N3.frac (200736431869916552169957955797465841) (152537852429968186100652546025000000) := by simp only [q11EdgeS005G015082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (152537852429968186100652546025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (1533683892415545625611923284695761 : Int) * 200736431869916552169957955797465841 + (-2018293999000716175310779097737939 : Int) * 152537852429968186100652546025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G015082P00LogArgument.num = (200736431869916552169957955797465841 : Int) ∧ q11EdgeS005G015082P00LogArgument.den = (152537852429968186100652546025000000 : Nat) := N3.canonical hInt2 (1533683892415545625611923284695761) (-2018293999000716175310779097737939) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 117 ≤ 200736431869916552169957955797465841 := by decide +kernel
  have hInt6 : (200736431869916552169957955797465841 : Nat) < 2 ^ (117 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 200736431869916552169957955797465841 = 117 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 116 ≤ 152537852429968186100652546025000000 := by decide +kernel
  have hInt9 : (152537852429968186100652546025000000 : Nat) < 2 ^ (116 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 152537852429968186100652546025000000 = 116 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (152537852429968186100652546025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (305075704859936372201305092050000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (200736431869916552169957955797465841 : Int) * 1 * (305075704859936372201305092050000000 : Int) = (200736431869916552169957955797465841 : Int) * 152537852429968186100652546025000000 * (2 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G015082P00LogArgument / pow2z (1 : Int)) = N3.frac (200736431869916552169957955797465841) (305075704859936372201305092050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (305075704859936372201305092050000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (200736431869916552169957955797465841 : Int) * 3 ≤ (4 : Int) * 305075704859936372201305092050000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G015082P00LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (305075704859936372201305092050000000 : Int) := by decide +kernel
  have hInt44 : 0 < (3 : Int) := by decide +kernel
  have hInt45 : (200736431869916552169957955797465841 : Int) * 3 < (2 : Int) * 305075704859936372201305092050000000 := by decide +kernel
  have hBridge46 : (q11EdgeS005G015082P00LogArgument / pow2z (1 : Int)) < ((2 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge38] using N3.lt hInt43 hInt44 hInt45
  have hInt47 : (117 : Int) - 116 = 1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G015082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G015082P00LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 200736431869916552169957955797465841 : Int) - (Nat.log2 152537852429968186100652546025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_lower q11EdgeS005G015082P00LogArgument 1 he hBridge42 hBridge46
theorem q11EdgeS005G015082P00LogDown_exact : rdn (q11EdgeS005G015082P00LogArgument / pow2z q11EdgeS005G015082P00LogK) = q11EdgeS005G015082P00LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G015082P00LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G015082P00LogK]
  have hBridge8 : pow2z q11EdgeS005G015082P00LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G015082P00LogArgument = N3.frac (200736431869916552169957955797465841) (152537852429968186100652546025000000) := by simp only [q11EdgeS005G015082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (152537852429968186100652546025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (152537852429968186100652546025000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (200736431869916552169957955797465841 : Int) * 1 * (152537852429968186100652546025000000 : Int) = (200736431869916552169957955797465841 : Int) * 152537852429968186100652546025000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G015082P00LogArgument / pow2z q11EdgeS005G015082P00LogK) = N3.frac (200736431869916552169957955797465841) (152537852429968186100652546025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (152537852429968186100652546025000000 : Nat) := by decide +kernel
  have hInt17 : (1446932924800 : Int) * 152537852429968186100652546025000000 ≤ (200736431869916552169957955797465841 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (200736431869916552169957955797465841 : Int) * 1099511627776 < ((1446932924800 : Int)+1) * 152537852429968186100652546025000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G015082P00LogArgument / pow2z q11EdgeS005G015082P00LogK)) = N3.frac (1446932924800) 1099511627776 := root129_rdn_cert (1446932924800 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G015082P00LogDown = N3.frac (11304163475) (8589934592) := by simp only [q11EdgeS005G015082P00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (8589934592 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1446932924800 : Int) * 8589934592 = (11304163475 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G015082P00LogArgument / pow2z q11EdgeS005G015082P00LogK)) = q11EdgeS005G015082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G015082P00LogUp_exact : rup (q11EdgeS005G015082P00LogArgument / pow2z q11EdgeS005G015082P00LogK) = q11EdgeS005G015082P00LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G015082P00LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G015082P00LogK]
  have hBridge8 : pow2z q11EdgeS005G015082P00LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G015082P00LogArgument = N3.frac (200736431869916552169957955797465841) (152537852429968186100652546025000000) := by simp only [q11EdgeS005G015082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (152537852429968186100652546025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (152537852429968186100652546025000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (200736431869916552169957955797465841 : Int) * 1 * (152537852429968186100652546025000000 : Int) = (200736431869916552169957955797465841 : Int) * 152537852429968186100652546025000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G015082P00LogArgument / pow2z q11EdgeS005G015082P00LogK) = N3.frac (200736431869916552169957955797465841) (152537852429968186100652546025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (152537852429968186100652546025000000 : Nat) := by decide +kernel
  have hInt17 : ((1446932924801 : Int)-1) * 152537852429968186100652546025000000 < (200736431869916552169957955797465841 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (200736431869916552169957955797465841 : Int) * 1099511627776 ≤ (1446932924801 : Int) * 152537852429968186100652546025000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G015082P00LogArgument / pow2z q11EdgeS005G015082P00LogK)) = N3.frac (1446932924801) 1099511627776 := root129_rup_cert (1446932924801 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G015082P00LogUp = N3.frac (1446932924801) (1099511627776) := by simp only [q11EdgeS005G015082P00LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1446932924801 : Int) * 1099511627776 = (1446932924801 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G015082P00LogArgument / pow2z q11EdgeS005G015082P00LogK)) = q11EdgeS005G015082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G015082P00LogY_exact : logCoordinate q11EdgeS005G015082P00LogDown = q11EdgeS005G015082P00LogY := by
  have hBridge1 : q11EdgeS005G015082P00LogDown = N3.frac (11304163475) (8589934592) := by simp only [q11EdgeS005G015082P00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (8589934592 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (8589934592 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((11304163475 : Int) * 1 - (1 : Int) * 8589934592) * (8589934592 : Int) = (2714228883 : Int) * 8589934592 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G015082P00LogDown - (1 : Rat)) = N3.frac (2714228883) (8589934592) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (8589934592 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (8589934592 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((11304163475 : Int) * 1 + (1 : Int) * 8589934592) * (8589934592 : Int) = (19894098067 : Int) * 8589934592 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G015082P00LogDown + (1 : Rat)) = N3.frac (19894098067) (8589934592) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (8589934592 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (8589934592 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (19894098067 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (19894098067 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2714228883 : Int) * 8589934592 * (19894098067 : Int) = (2714228883 : Int) * 8589934592 * (19894098067 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G015082P00LogDown - (1 : Rat)) / (q11EdgeS005G015082P00LogDown + (1 : Rat))) = N3.frac (2714228883) (19894098067) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G015082P00LogDown = ((q11EdgeS005G015082P00LogDown - (1 : Rat)) / (q11EdgeS005G015082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G015082P00LogDown = N3.frac (2714228883) (19894098067) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G015082P00LogY = N3.frac (2714228883) (19894098067) := by simp only [q11EdgeS005G015082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (19894098067 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (19894098067 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2714228883 : Int) * 19894098067 = (2714228883 : Int) * 19894098067 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G015082P00LogDown = q11EdgeS005G015082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G015082P00LogH0 : Rat := ((3762009974905398768359244649882275185217217840705527993048685449799377657963514337304417260346990686068588 : Rat) / 3738550693888644804215907178193416416710471889365067677650941075636803986931115692209911539641306531257865)
def q11EdgeS005G015082P00LogH1 : Rat := ((9553071254555661762838052191991624650289240136280268473135354866605231732651542096321 : Rat) / 28338445262613766654519357484673509109482481447048683866829196746550936896618380880355)
def q11EdgeS005G015082P00LogH2 : Rat := ((4837893124008038649433576678415143335138407146649386084764615008 : Rat) / 23867462900794968037286293810232449966277878548695894783279795065)
def q11EdgeS005G015082P00LogH3 : Rat := ((1748342823700034486422379310274104844103591 : Rat) / 12061122903006060301572873031773501830028317)
def q11EdgeS005G015082P00LogH4 : Rat := ((4419829862757347350580 : Rat) / 39181738652041900512411)
def q11EdgeS005G015082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G015082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G015082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G015082P00LogP1 : Rat := ((7367038429311427689 : Rat) / 395775137899413136489)
def q11EdgeS005G015082P00LogP2 : Rat := ((54273255218951387546532308367475880721 : Rat) / 156637959779299484436011338074980543247121)
def q11EdgeS005G015082P00LogP3 : Rat := ((399833156881841875585520761060233003760945603605180683769 : Rat) / 61993410131934981915029334572032337574747736490119207229298169)
def q11EdgeS005G015082P00LogP4 : Rat := ((2945586232061434025773254784085087574879497345300766638600191047674619479841 : Rat) / 24535450443821442990925850636080960267950200387055137547038265581429382594474788641)
def q11EdgeS005G015082P00LogP5 : Rat := ((21700246968447233469720854539435468945383484789841566701457414979148248488876433378350264717449 : Rat) / 9710521282827648842119239423879003679767459452896279682210236560095594771249651148597172830237159821449)
def q11EdgeS005G015082P00LogP6 : Rat := ((159866553342099577194281321132658812890597782046991856598070556252359615984463985946053226649351695421114380045361 : Rat) / 3843182899786298871808836853221468052745626455563993394705647701550315794106051375419850656306654298466490566241616306752561)
theorem q11EdgeS005G015082P00LogH6_exact : hsum (q11EdgeS005G015082P00LogY ^ 2) 6 0 = q11EdgeS005G015082P00LogH6 := by
  have hBridge1 : q11EdgeS005G015082P00LogY = N3.frac (2714228883) (19894098067) := by simp only [q11EdgeS005G015082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (19894098067 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (19894098067 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (395775137899413136489 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2714228883 : Int) * (2714228883 : Int) * (395775137899413136489 : Int) = (7367038429311427689 : Int) * 19894098067 * 19894098067 := by decide +kernel
  have hBridge6 : (q11EdgeS005G015082P00LogY * q11EdgeS005G015082P00LogY) = N3.frac (7367038429311427689) (395775137899413136489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082P00LogY ^ 2) = (q11EdgeS005G015082P00LogY * q11EdgeS005G015082P00LogY) := pow_two q11EdgeS005G015082P00LogY
  have hBridge8 : (q11EdgeS005G015082P00LogY ^ 2) = N3.frac (7367038429311427689) (395775137899413136489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G015082P00LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G015082P00LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G015082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G015082P00LogH5_exact : hsum (q11EdgeS005G015082P00LogY ^ 2) 5 1 = q11EdgeS005G015082P00LogH5 := by
  have hBridge1 : q11EdgeS005G015082P00LogY = N3.frac (2714228883) (19894098067) := by simp only [q11EdgeS005G015082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (19894098067 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (19894098067 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (395775137899413136489 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2714228883 : Int) * (2714228883 : Int) * (395775137899413136489 : Int) = (7367038429311427689 : Int) * 19894098067 * 19894098067 := by decide +kernel
  have hBridge6 : (q11EdgeS005G015082P00LogY * q11EdgeS005G015082P00LogY) = N3.frac (7367038429311427689) (395775137899413136489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082P00LogY ^ 2) = (q11EdgeS005G015082P00LogY * q11EdgeS005G015082P00LogY) := pow_two q11EdgeS005G015082P00LogY
  have hBridge8 : (q11EdgeS005G015082P00LogY ^ 2) = N3.frac (7367038429311427689) (395775137899413136489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G015082P00LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G015082P00LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G015082P00LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G015082P00LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (395775137899413136489 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (7367038429311427689 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 395775137899413136489 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G015082P00LogY ^ 2) * q11EdgeS005G015082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G015082P00LogY ^ 2) * q11EdgeS005G015082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G015082P00LogY ^ 2) * q11EdgeS005G015082P00LogH6)) = q11EdgeS005G015082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G015082P00LogY ^ 2) 5 0 q11EdgeS005G015082P00LogH6 q11EdgeS005G015082P00LogH5 q11EdgeS005G015082P00LogH6_exact hBridge32
theorem q11EdgeS005G015082P00LogH4_exact : hsum (q11EdgeS005G015082P00LogY ^ 2) 4 2 = q11EdgeS005G015082P00LogH4 := by
  have hBridge1 : q11EdgeS005G015082P00LogY = N3.frac (2714228883) (19894098067) := by simp only [q11EdgeS005G015082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (19894098067 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (19894098067 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (395775137899413136489 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2714228883 : Int) * (2714228883 : Int) * (395775137899413136489 : Int) = (7367038429311427689 : Int) * 19894098067 * 19894098067 := by decide +kernel
  have hBridge6 : (q11EdgeS005G015082P00LogY * q11EdgeS005G015082P00LogY) = N3.frac (7367038429311427689) (395775137899413136489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082P00LogY ^ 2) = (q11EdgeS005G015082P00LogY * q11EdgeS005G015082P00LogY) := pow_two q11EdgeS005G015082P00LogY
  have hBridge8 : (q11EdgeS005G015082P00LogY ^ 2) = N3.frac (7367038429311427689) (395775137899413136489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G015082P00LogH4 = N3.frac (4419829862757347350580) (39181738652041900512411) := by simp only [q11EdgeS005G015082P00LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G015082P00LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G015082P00LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (395775137899413136489 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (4353526516893544501379 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (7367038429311427689 : Int) * (1 : Int) * (4353526516893544501379 : Int) = (7367038429311427689 : Int) * 395775137899413136489 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G015082P00LogY ^ 2) * q11EdgeS005G015082P00LogH5) = N3.frac (7367038429311427689) (4353526516893544501379) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (4353526516893544501379 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (39181738652041900512411 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 4353526516893544501379 + (7367038429311427689 : Int) * 9) * (39181738652041900512411 : Int) = (4419829862757347350580 : Int) * 9 * 4353526516893544501379 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G015082P00LogY ^ 2) * q11EdgeS005G015082P00LogH5)) = N3.frac (4419829862757347350580) (39181738652041900512411) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (39181738652041900512411 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (39181738652041900512411 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (4419829862757347350580 : Int) * 39181738652041900512411 = (4419829862757347350580 : Int) * 39181738652041900512411 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G015082P00LogY ^ 2) * q11EdgeS005G015082P00LogH5)) = q11EdgeS005G015082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G015082P00LogY ^ 2) 4 1 q11EdgeS005G015082P00LogH5 q11EdgeS005G015082P00LogH4 q11EdgeS005G015082P00LogH5_exact hBridge32
theorem q11EdgeS005G015082P00LogH3_exact : hsum (q11EdgeS005G015082P00LogY ^ 2) 3 3 = q11EdgeS005G015082P00LogH3 := by
  have hBridge1 : q11EdgeS005G015082P00LogY = N3.frac (2714228883) (19894098067) := by simp only [q11EdgeS005G015082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (19894098067 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (19894098067 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (395775137899413136489 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2714228883 : Int) * (2714228883 : Int) * (395775137899413136489 : Int) = (7367038429311427689 : Int) * 19894098067 * 19894098067 := by decide +kernel
  have hBridge6 : (q11EdgeS005G015082P00LogY * q11EdgeS005G015082P00LogY) = N3.frac (7367038429311427689) (395775137899413136489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082P00LogY ^ 2) = (q11EdgeS005G015082P00LogY * q11EdgeS005G015082P00LogY) := pow_two q11EdgeS005G015082P00LogY
  have hBridge8 : (q11EdgeS005G015082P00LogY ^ 2) = N3.frac (7367038429311427689) (395775137899413136489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G015082P00LogH3 = N3.frac (1748342823700034486422379310274104844103591) (12061122903006060301572873031773501830028317) := by simp only [q11EdgeS005G015082P00LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G015082P00LogH4 = N3.frac (4419829862757347350580) (39181738652041900512411) := by simp only [q11EdgeS005G015082P00LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (395775137899413136489 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (39181738652041900512411 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1723017557572294328796124718824785975718331 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (7367038429311427689 : Int) * (4419829862757347350580 : Int) * (1723017557572294328796124718824785975718331 : Int) = (3617895161105736803750655921331266912180 : Int) * 395775137899413136489 * 39181738652041900512411 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G015082P00LogY ^ 2) * q11EdgeS005G015082P00LogH4) = N3.frac (3617895161105736803750655921331266912180) (1723017557572294328796124718824785975718331) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1723017557572294328796124718824785975718331 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (12061122903006060301572873031773501830028317 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1723017557572294328796124718824785975718331 + (3617895161105736803750655921331266912180 : Int) * 7) * (12061122903006060301572873031773501830028317 : Int) = (1748342823700034486422379310274104844103591 : Int) * 7 * 1723017557572294328796124718824785975718331 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G015082P00LogY ^ 2) * q11EdgeS005G015082P00LogH4)) = N3.frac (1748342823700034486422379310274104844103591) (12061122903006060301572873031773501830028317) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (12061122903006060301572873031773501830028317 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (12061122903006060301572873031773501830028317 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1748342823700034486422379310274104844103591 : Int) * 12061122903006060301572873031773501830028317 = (1748342823700034486422379310274104844103591 : Int) * 12061122903006060301572873031773501830028317 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G015082P00LogY ^ 2) * q11EdgeS005G015082P00LogH4)) = q11EdgeS005G015082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G015082P00LogY ^ 2) 3 2 q11EdgeS005G015082P00LogH4 q11EdgeS005G015082P00LogH3 q11EdgeS005G015082P00LogH4_exact hBridge32
theorem q11EdgeS005G015082P00LogH2_exact : hsum (q11EdgeS005G015082P00LogY ^ 2) 2 4 = q11EdgeS005G015082P00LogH2 := by
  have hBridge1 : q11EdgeS005G015082P00LogY = N3.frac (2714228883) (19894098067) := by simp only [q11EdgeS005G015082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (19894098067 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (19894098067 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (395775137899413136489 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2714228883 : Int) * (2714228883 : Int) * (395775137899413136489 : Int) = (7367038429311427689 : Int) * 19894098067 * 19894098067 := by decide +kernel
  have hBridge6 : (q11EdgeS005G015082P00LogY * q11EdgeS005G015082P00LogY) = N3.frac (7367038429311427689) (395775137899413136489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082P00LogY ^ 2) = (q11EdgeS005G015082P00LogY * q11EdgeS005G015082P00LogY) := pow_two q11EdgeS005G015082P00LogY
  have hBridge8 : (q11EdgeS005G015082P00LogY ^ 2) = N3.frac (7367038429311427689) (395775137899413136489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G015082P00LogH2 = N3.frac (4837893124008038649433576678415143335138407146649386084764615008) (23867462900794968037286293810232449966277878548695894783279795065) := by simp only [q11EdgeS005G015082P00LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G015082P00LogH3 = N3.frac (1748342823700034486422379310274104844103591) (12061122903006060301572873031773501830028317) := by simp only [q11EdgeS005G015082P00LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (395775137899413136489 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (12061122903006060301572873031773501830028317 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (4773492580158993607457258762046489993255575709739178956655959013 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (7367038429311427689 : Int) * (1748342823700034486422379310274104844103591 : Int) * (4773492580158993607457258762046489993255575709739178956655959013 : Int) = (12880108769809008395263583273730668376566287382041425621731199 : Int) * 395775137899413136489 * 12061122903006060301572873031773501830028317 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G015082P00LogY ^ 2) * q11EdgeS005G015082P00LogH3) = N3.frac (12880108769809008395263583273730668376566287382041425621731199) (4773492580158993607457258762046489993255575709739178956655959013) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (4773492580158993607457258762046489993255575709739178956655959013 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (23867462900794968037286293810232449966277878548695894783279795065 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 4773492580158993607457258762046489993255575709739178956655959013 + (12880108769809008395263583273730668376566287382041425621731199 : Int) * 5) * (23867462900794968037286293810232449966277878548695894783279795065 : Int) = (4837893124008038649433576678415143335138407146649386084764615008 : Int) * 5 * 4773492580158993607457258762046489993255575709739178956655959013 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G015082P00LogY ^ 2) * q11EdgeS005G015082P00LogH3)) = N3.frac (4837893124008038649433576678415143335138407146649386084764615008) (23867462900794968037286293810232449966277878548695894783279795065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (23867462900794968037286293810232449966277878548695894783279795065 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (23867462900794968037286293810232449966277878548695894783279795065 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (4837893124008038649433576678415143335138407146649386084764615008 : Int) * 23867462900794968037286293810232449966277878548695894783279795065 = (4837893124008038649433576678415143335138407146649386084764615008 : Int) * 23867462900794968037286293810232449966277878548695894783279795065 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G015082P00LogY ^ 2) * q11EdgeS005G015082P00LogH3)) = q11EdgeS005G015082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G015082P00LogY ^ 2) 2 3 q11EdgeS005G015082P00LogH3 q11EdgeS005G015082P00LogH2 q11EdgeS005G015082P00LogH3_exact hBridge32
theorem q11EdgeS005G015082P00LogH1_exact : hsum (q11EdgeS005G015082P00LogY ^ 2) 1 5 = q11EdgeS005G015082P00LogH1 := by
  have hBridge1 : q11EdgeS005G015082P00LogY = N3.frac (2714228883) (19894098067) := by simp only [q11EdgeS005G015082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (19894098067 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (19894098067 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (395775137899413136489 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2714228883 : Int) * (2714228883 : Int) * (395775137899413136489 : Int) = (7367038429311427689 : Int) * 19894098067 * 19894098067 := by decide +kernel
  have hBridge6 : (q11EdgeS005G015082P00LogY * q11EdgeS005G015082P00LogY) = N3.frac (7367038429311427689) (395775137899413136489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082P00LogY ^ 2) = (q11EdgeS005G015082P00LogY * q11EdgeS005G015082P00LogY) := pow_two q11EdgeS005G015082P00LogY
  have hBridge8 : (q11EdgeS005G015082P00LogY ^ 2) = N3.frac (7367038429311427689) (395775137899413136489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G015082P00LogH1 = N3.frac (9553071254555661762838052191991624650289240136280268473135354866605231732651542096321) (28338445262613766654519357484673509109482481447048683866829196746550936896618380880355) := by simp only [q11EdgeS005G015082P00LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G015082P00LogH2 = N3.frac (4837893124008038649433576678415143335138407146649386084764615008) (23867462900794968037286293810232449966277878548695894783279795065) := by simp only [q11EdgeS005G015082P00LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (395775137899413136489 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (23867462900794968037286293810232449966277878548695894783279795065 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (9446148420871255551506452494891169703160827149016227955609732248850312298872793626785 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (7367038429311427689 : Int) * (4837893124008038649433576678415143335138407146649386084764615008 : Int) * (9446148420871255551506452494891169703160827149016227955609732248850312298872793626785 : Int) = (35640944561468737110533232366818315709470995754680172508540872584973144592916156512 : Int) * 395775137899413136489 * 23867462900794968037286293810232449966277878548695894783279795065 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G015082P00LogY ^ 2) * q11EdgeS005G015082P00LogH2) = N3.frac (35640944561468737110533232366818315709470995754680172508540872584973144592916156512) (9446148420871255551506452494891169703160827149016227955609732248850312298872793626785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (9446148420871255551506452494891169703160827149016227955609732248850312298872793626785 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (28338445262613766654519357484673509109482481447048683866829196746550936896618380880355 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 9446148420871255551506452494891169703160827149016227955609732248850312298872793626785 + (35640944561468737110533232366818315709470995754680172508540872584973144592916156512 : Int) * 3) * (28338445262613766654519357484673509109482481447048683866829196746550936896618380880355 : Int) = (9553071254555661762838052191991624650289240136280268473135354866605231732651542096321 : Int) * 3 * 9446148420871255551506452494891169703160827149016227955609732248850312298872793626785 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G015082P00LogY ^ 2) * q11EdgeS005G015082P00LogH2)) = N3.frac (9553071254555661762838052191991624650289240136280268473135354866605231732651542096321) (28338445262613766654519357484673509109482481447048683866829196746550936896618380880355) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (28338445262613766654519357484673509109482481447048683866829196746550936896618380880355 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (28338445262613766654519357484673509109482481447048683866829196746550936896618380880355 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (9553071254555661762838052191991624650289240136280268473135354866605231732651542096321 : Int) * 28338445262613766654519357484673509109482481447048683866829196746550936896618380880355 = (9553071254555661762838052191991624650289240136280268473135354866605231732651542096321 : Int) * 28338445262613766654519357484673509109482481447048683866829196746550936896618380880355 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G015082P00LogY ^ 2) * q11EdgeS005G015082P00LogH2)) = q11EdgeS005G015082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G015082P00LogY ^ 2) 1 4 q11EdgeS005G015082P00LogH2 q11EdgeS005G015082P00LogH1 q11EdgeS005G015082P00LogH2_exact hBridge32
theorem q11EdgeS005G015082P00LogH0_exact : hsum (q11EdgeS005G015082P00LogY ^ 2) 0 6 = q11EdgeS005G015082P00LogH0 := by
  have hBridge1 : q11EdgeS005G015082P00LogY = N3.frac (2714228883) (19894098067) := by simp only [q11EdgeS005G015082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (19894098067 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (19894098067 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (395775137899413136489 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2714228883 : Int) * (2714228883 : Int) * (395775137899413136489 : Int) = (7367038429311427689 : Int) * 19894098067 * 19894098067 := by decide +kernel
  have hBridge6 : (q11EdgeS005G015082P00LogY * q11EdgeS005G015082P00LogY) = N3.frac (7367038429311427689) (395775137899413136489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082P00LogY ^ 2) = (q11EdgeS005G015082P00LogY * q11EdgeS005G015082P00LogY) := pow_two q11EdgeS005G015082P00LogY
  have hBridge8 : (q11EdgeS005G015082P00LogY ^ 2) = N3.frac (7367038429311427689) (395775137899413136489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G015082P00LogH0 = N3.frac (3762009974905398768359244649882275185217217840705527993048685449799377657963514337304417260346990686068588) (3738550693888644804215907178193416416710471889365067677650941075636803986931115692209911539641306531257865) := by simp only [q11EdgeS005G015082P00LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G015082P00LogH1 = N3.frac (9553071254555661762838052191991624650289240136280268473135354866605231732651542096321) (28338445262613766654519357484673509109482481447048683866829196746550936896618380880355) := by simp only [q11EdgeS005G015082P00LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (395775137899413136489 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (28338445262613766654519357484673509109482481447048683866829196746550936896618380880355 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3738550693888644804215907178193416416710471889365067677650941075636803986931115692209911539641306531257865 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (7367038429311427689 : Int) * (9553071254555661762838052191991624650289240136280268473135354866605231732651542096321 : Int) * (3738550693888644804215907178193416416710471889365067677650941075636803986931115692209911539641306531257865 : Int) = (23459281016753964143337471688858768506745951340460315397744374162573671032398645094505720705684154810723 : Int) * 395775137899413136489 * 28338445262613766654519357484673509109482481447048683866829196746550936896618380880355 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G015082P00LogY ^ 2) * q11EdgeS005G015082P00LogH1) = N3.frac (23459281016753964143337471688858768506745951340460315397744374162573671032398645094505720705684154810723) (3738550693888644804215907178193416416710471889365067677650941075636803986931115692209911539641306531257865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (3738550693888644804215907178193416416710471889365067677650941075636803986931115692209911539641306531257865 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (3738550693888644804215907178193416416710471889365067677650941075636803986931115692209911539641306531257865 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 3738550693888644804215907178193416416710471889365067677650941075636803986931115692209911539641306531257865 + (23459281016753964143337471688858768506745951340460315397744374162573671032398645094505720705684154810723 : Int) * 1) * (3738550693888644804215907178193416416710471889365067677650941075636803986931115692209911539641306531257865 : Int) = (3762009974905398768359244649882275185217217840705527993048685449799377657963514337304417260346990686068588 : Int) * 1 * 3738550693888644804215907178193416416710471889365067677650941075636803986931115692209911539641306531257865 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G015082P00LogY ^ 2) * q11EdgeS005G015082P00LogH1)) = N3.frac (3762009974905398768359244649882275185217217840705527993048685449799377657963514337304417260346990686068588) (3738550693888644804215907178193416416710471889365067677650941075636803986931115692209911539641306531257865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3738550693888644804215907178193416416710471889365067677650941075636803986931115692209911539641306531257865 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (3738550693888644804215907178193416416710471889365067677650941075636803986931115692209911539641306531257865 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (3762009974905398768359244649882275185217217840705527993048685449799377657963514337304417260346990686068588 : Int) * 3738550693888644804215907178193416416710471889365067677650941075636803986931115692209911539641306531257865 = (3762009974905398768359244649882275185217217840705527993048685449799377657963514337304417260346990686068588 : Int) * 3738550693888644804215907178193416416710471889365067677650941075636803986931115692209911539641306531257865 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G015082P00LogY ^ 2) * q11EdgeS005G015082P00LogH1)) = q11EdgeS005G015082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G015082P00LogY ^ 2) 0 5 q11EdgeS005G015082P00LogH1 q11EdgeS005G015082P00LogH0 q11EdgeS005G015082P00LogH1_exact hBridge32
theorem q11EdgeS005G015082P00LogP0_exact : (q11EdgeS005G015082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G015082P00LogP0 := by
  have hBridge1 : q11EdgeS005G015082P00LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G015082P00LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G015082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G015082P00LogP1_exact : (q11EdgeS005G015082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G015082P00LogP1 := by
  have hBridge1 : q11EdgeS005G015082P00LogP1 = N3.frac (7367038429311427689) (395775137899413136489) := by simp only [q11EdgeS005G015082P00LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G015082P00LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G015082P00LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G015082P00LogY = N3.frac (2714228883) (19894098067) := by simp only [q11EdgeS005G015082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (19894098067 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (19894098067 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (395775137899413136489 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (2714228883 : Int) * (2714228883 : Int) * (395775137899413136489 : Int) = (7367038429311427689 : Int) * 19894098067 * 19894098067 := by decide +kernel
  have hBridge8 : (q11EdgeS005G015082P00LogY * q11EdgeS005G015082P00LogY) = N3.frac (7367038429311427689) (395775137899413136489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G015082P00LogY ^ 2) = (q11EdgeS005G015082P00LogY * q11EdgeS005G015082P00LogY) := pow_two q11EdgeS005G015082P00LogY
  have hBridge10 : (q11EdgeS005G015082P00LogY ^ 2) = N3.frac (7367038429311427689) (395775137899413136489) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (395775137899413136489 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (395775137899413136489 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (7367038429311427689 : Int) * (395775137899413136489 : Int) = (7367038429311427689 : Int) * 1 * 395775137899413136489 := by decide +kernel
  have hBridge15 : (q11EdgeS005G015082P00LogP0 * (q11EdgeS005G015082P00LogY ^ 2)) = N3.frac (7367038429311427689) (395775137899413136489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (395775137899413136489 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (395775137899413136489 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (7367038429311427689 : Int) * 395775137899413136489 = (7367038429311427689 : Int) * 395775137899413136489 := by decide +kernel
  have hBridge19 : (q11EdgeS005G015082P00LogP0 * (q11EdgeS005G015082P00LogY ^ 2)) = q11EdgeS005G015082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G015082P00LogY ^ 2) 0 q11EdgeS005G015082P00LogP0 q11EdgeS005G015082P00LogP1 q11EdgeS005G015082P00LogP0_exact hBridge19
theorem q11EdgeS005G015082P00LogP2_exact : (q11EdgeS005G015082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G015082P00LogP2 := by
  have hBridge1 : q11EdgeS005G015082P00LogP2 = N3.frac (54273255218951387546532308367475880721) (156637959779299484436011338074980543247121) := by simp only [q11EdgeS005G015082P00LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G015082P00LogP1 = N3.frac (7367038429311427689) (395775137899413136489) := by simp only [q11EdgeS005G015082P00LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G015082P00LogY = N3.frac (2714228883) (19894098067) := by simp only [q11EdgeS005G015082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (19894098067 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (19894098067 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (395775137899413136489 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (2714228883 : Int) * (2714228883 : Int) * (395775137899413136489 : Int) = (7367038429311427689 : Int) * 19894098067 * 19894098067 := by decide +kernel
  have hBridge8 : (q11EdgeS005G015082P00LogY * q11EdgeS005G015082P00LogY) = N3.frac (7367038429311427689) (395775137899413136489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G015082P00LogY ^ 2) = (q11EdgeS005G015082P00LogY * q11EdgeS005G015082P00LogY) := pow_two q11EdgeS005G015082P00LogY
  have hBridge10 : (q11EdgeS005G015082P00LogY ^ 2) = N3.frac (7367038429311427689) (395775137899413136489) := hBridge9.trans hBridge8
  have hInt11 : (395775137899413136489 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (395775137899413136489 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (156637959779299484436011338074980543247121 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7367038429311427689 : Int) * (7367038429311427689 : Int) * (156637959779299484436011338074980543247121 : Int) = (54273255218951387546532308367475880721 : Int) * 395775137899413136489 * 395775137899413136489 := by decide +kernel
  have hBridge15 : (q11EdgeS005G015082P00LogP1 * (q11EdgeS005G015082P00LogY ^ 2)) = N3.frac (54273255218951387546532308367475880721) (156637959779299484436011338074980543247121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (156637959779299484436011338074980543247121 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (156637959779299484436011338074980543247121 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (54273255218951387546532308367475880721 : Int) * 156637959779299484436011338074980543247121 = (54273255218951387546532308367475880721 : Int) * 156637959779299484436011338074980543247121 := by decide +kernel
  have hBridge19 : (q11EdgeS005G015082P00LogP1 * (q11EdgeS005G015082P00LogY ^ 2)) = q11EdgeS005G015082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G015082P00LogY ^ 2) 1 q11EdgeS005G015082P00LogP1 q11EdgeS005G015082P00LogP2 q11EdgeS005G015082P00LogP1_exact hBridge19
theorem q11EdgeS005G015082P00LogP3_exact : (q11EdgeS005G015082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G015082P00LogP3 := by
  have hBridge1 : q11EdgeS005G015082P00LogP3 = N3.frac (399833156881841875585520761060233003760945603605180683769) (61993410131934981915029334572032337574747736490119207229298169) := by simp only [q11EdgeS005G015082P00LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G015082P00LogP2 = N3.frac (54273255218951387546532308367475880721) (156637959779299484436011338074980543247121) := by simp only [q11EdgeS005G015082P00LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G015082P00LogY = N3.frac (2714228883) (19894098067) := by simp only [q11EdgeS005G015082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (19894098067 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (19894098067 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (395775137899413136489 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (2714228883 : Int) * (2714228883 : Int) * (395775137899413136489 : Int) = (7367038429311427689 : Int) * 19894098067 * 19894098067 := by decide +kernel
  have hBridge8 : (q11EdgeS005G015082P00LogY * q11EdgeS005G015082P00LogY) = N3.frac (7367038429311427689) (395775137899413136489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G015082P00LogY ^ 2) = (q11EdgeS005G015082P00LogY * q11EdgeS005G015082P00LogY) := pow_two q11EdgeS005G015082P00LogY
  have hBridge10 : (q11EdgeS005G015082P00LogY ^ 2) = N3.frac (7367038429311427689) (395775137899413136489) := hBridge9.trans hBridge8
  have hInt11 : (156637959779299484436011338074980543247121 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (395775137899413136489 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (61993410131934981915029334572032337574747736490119207229298169 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (54273255218951387546532308367475880721 : Int) * (7367038429311427689 : Int) * (61993410131934981915029334572032337574747736490119207229298169 : Int) = (399833156881841875585520761060233003760945603605180683769 : Int) * 156637959779299484436011338074980543247121 * 395775137899413136489 := by decide +kernel
  have hBridge15 : (q11EdgeS005G015082P00LogP2 * (q11EdgeS005G015082P00LogY ^ 2)) = N3.frac (399833156881841875585520761060233003760945603605180683769) (61993410131934981915029334572032337574747736490119207229298169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (61993410131934981915029334572032337574747736490119207229298169 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (61993410131934981915029334572032337574747736490119207229298169 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (399833156881841875585520761060233003760945603605180683769 : Int) * 61993410131934981915029334572032337574747736490119207229298169 = (399833156881841875585520761060233003760945603605180683769 : Int) * 61993410131934981915029334572032337574747736490119207229298169 := by decide +kernel
  have hBridge19 : (q11EdgeS005G015082P00LogP2 * (q11EdgeS005G015082P00LogY ^ 2)) = q11EdgeS005G015082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G015082P00LogY ^ 2) 2 q11EdgeS005G015082P00LogP2 q11EdgeS005G015082P00LogP3 q11EdgeS005G015082P00LogP2_exact hBridge19
theorem q11EdgeS005G015082P00LogP4_exact : (q11EdgeS005G015082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G015082P00LogP4 := by
  have hBridge1 : q11EdgeS005G015082P00LogP4 = N3.frac (2945586232061434025773254784085087574879497345300766638600191047674619479841) (24535450443821442990925850636080960267950200387055137547038265581429382594474788641) := by simp only [q11EdgeS005G015082P00LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G015082P00LogP3 = N3.frac (399833156881841875585520761060233003760945603605180683769) (61993410131934981915029334572032337574747736490119207229298169) := by simp only [q11EdgeS005G015082P00LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G015082P00LogY = N3.frac (2714228883) (19894098067) := by simp only [q11EdgeS005G015082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (19894098067 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (19894098067 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (395775137899413136489 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (2714228883 : Int) * (2714228883 : Int) * (395775137899413136489 : Int) = (7367038429311427689 : Int) * 19894098067 * 19894098067 := by decide +kernel
  have hBridge8 : (q11EdgeS005G015082P00LogY * q11EdgeS005G015082P00LogY) = N3.frac (7367038429311427689) (395775137899413136489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G015082P00LogY ^ 2) = (q11EdgeS005G015082P00LogY * q11EdgeS005G015082P00LogY) := pow_two q11EdgeS005G015082P00LogY
  have hBridge10 : (q11EdgeS005G015082P00LogY ^ 2) = N3.frac (7367038429311427689) (395775137899413136489) := hBridge9.trans hBridge8
  have hInt11 : (61993410131934981915029334572032337574747736490119207229298169 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (395775137899413136489 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (24535450443821442990925850636080960267950200387055137547038265581429382594474788641 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (399833156881841875585520761060233003760945603605180683769 : Int) * (7367038429311427689 : Int) * (24535450443821442990925850636080960267950200387055137547038265581429382594474788641 : Int) = (2945586232061434025773254784085087574879497345300766638600191047674619479841 : Int) * 61993410131934981915029334572032337574747736490119207229298169 * 395775137899413136489 := by decide +kernel
  have hBridge15 : (q11EdgeS005G015082P00LogP3 * (q11EdgeS005G015082P00LogY ^ 2)) = N3.frac (2945586232061434025773254784085087574879497345300766638600191047674619479841) (24535450443821442990925850636080960267950200387055137547038265581429382594474788641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (24535450443821442990925850636080960267950200387055137547038265581429382594474788641 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (24535450443821442990925850636080960267950200387055137547038265581429382594474788641 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2945586232061434025773254784085087574879497345300766638600191047674619479841 : Int) * 24535450443821442990925850636080960267950200387055137547038265581429382594474788641 = (2945586232061434025773254784085087574879497345300766638600191047674619479841 : Int) * 24535450443821442990925850636080960267950200387055137547038265581429382594474788641 := by decide +kernel
  have hBridge19 : (q11EdgeS005G015082P00LogP3 * (q11EdgeS005G015082P00LogY ^ 2)) = q11EdgeS005G015082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G015082P00LogY ^ 2) 3 q11EdgeS005G015082P00LogP3 q11EdgeS005G015082P00LogP4 q11EdgeS005G015082P00LogP3_exact hBridge19
theorem q11EdgeS005G015082P00LogP5_exact : (q11EdgeS005G015082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G015082P00LogP5 := by
  have hBridge1 : q11EdgeS005G015082P00LogP5 = N3.frac (21700246968447233469720854539435468945383484789841566701457414979148248488876433378350264717449) (9710521282827648842119239423879003679767459452896279682210236560095594771249651148597172830237159821449) := by simp only [q11EdgeS005G015082P00LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G015082P00LogP4 = N3.frac (2945586232061434025773254784085087574879497345300766638600191047674619479841) (24535450443821442990925850636080960267950200387055137547038265581429382594474788641) := by simp only [q11EdgeS005G015082P00LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G015082P00LogY = N3.frac (2714228883) (19894098067) := by simp only [q11EdgeS005G015082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (19894098067 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (19894098067 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (395775137899413136489 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (2714228883 : Int) * (2714228883 : Int) * (395775137899413136489 : Int) = (7367038429311427689 : Int) * 19894098067 * 19894098067 := by decide +kernel
  have hBridge8 : (q11EdgeS005G015082P00LogY * q11EdgeS005G015082P00LogY) = N3.frac (7367038429311427689) (395775137899413136489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G015082P00LogY ^ 2) = (q11EdgeS005G015082P00LogY * q11EdgeS005G015082P00LogY) := pow_two q11EdgeS005G015082P00LogY
  have hBridge10 : (q11EdgeS005G015082P00LogY ^ 2) = N3.frac (7367038429311427689) (395775137899413136489) := hBridge9.trans hBridge8
  have hInt11 : (24535450443821442990925850636080960267950200387055137547038265581429382594474788641 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (395775137899413136489 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (9710521282827648842119239423879003679767459452896279682210236560095594771249651148597172830237159821449 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2945586232061434025773254784085087574879497345300766638600191047674619479841 : Int) * (7367038429311427689 : Int) * (9710521282827648842119239423879003679767459452896279682210236560095594771249651148597172830237159821449 : Int) = (21700246968447233469720854539435468945383484789841566701457414979148248488876433378350264717449 : Int) * 24535450443821442990925850636080960267950200387055137547038265581429382594474788641 * 395775137899413136489 := by decide +kernel
  have hBridge15 : (q11EdgeS005G015082P00LogP4 * (q11EdgeS005G015082P00LogY ^ 2)) = N3.frac (21700246968447233469720854539435468945383484789841566701457414979148248488876433378350264717449) (9710521282827648842119239423879003679767459452896279682210236560095594771249651148597172830237159821449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9710521282827648842119239423879003679767459452896279682210236560095594771249651148597172830237159821449 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (9710521282827648842119239423879003679767459452896279682210236560095594771249651148597172830237159821449 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (21700246968447233469720854539435468945383484789841566701457414979148248488876433378350264717449 : Int) * 9710521282827648842119239423879003679767459452896279682210236560095594771249651148597172830237159821449 = (21700246968447233469720854539435468945383484789841566701457414979148248488876433378350264717449 : Int) * 9710521282827648842119239423879003679767459452896279682210236560095594771249651148597172830237159821449 := by decide +kernel
  have hBridge19 : (q11EdgeS005G015082P00LogP4 * (q11EdgeS005G015082P00LogY ^ 2)) = q11EdgeS005G015082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G015082P00LogY ^ 2) 4 q11EdgeS005G015082P00LogP4 q11EdgeS005G015082P00LogP5 q11EdgeS005G015082P00LogP4_exact hBridge19
theorem q11EdgeS005G015082P00LogP6_exact : (q11EdgeS005G015082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G015082P00LogP6 := by
  have hBridge1 : q11EdgeS005G015082P00LogP6 = N3.frac (159866553342099577194281321132658812890597782046991856598070556252359615984463985946053226649351695421114380045361) (3843182899786298871808836853221468052745626455563993394705647701550315794106051375419850656306654298466490566241616306752561) := by simp only [q11EdgeS005G015082P00LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G015082P00LogP5 = N3.frac (21700246968447233469720854539435468945383484789841566701457414979148248488876433378350264717449) (9710521282827648842119239423879003679767459452896279682210236560095594771249651148597172830237159821449) := by simp only [q11EdgeS005G015082P00LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G015082P00LogY = N3.frac (2714228883) (19894098067) := by simp only [q11EdgeS005G015082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (19894098067 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (19894098067 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (395775137899413136489 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (2714228883 : Int) * (2714228883 : Int) * (395775137899413136489 : Int) = (7367038429311427689 : Int) * 19894098067 * 19894098067 := by decide +kernel
  have hBridge8 : (q11EdgeS005G015082P00LogY * q11EdgeS005G015082P00LogY) = N3.frac (7367038429311427689) (395775137899413136489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G015082P00LogY ^ 2) = (q11EdgeS005G015082P00LogY * q11EdgeS005G015082P00LogY) := pow_two q11EdgeS005G015082P00LogY
  have hBridge10 : (q11EdgeS005G015082P00LogY ^ 2) = N3.frac (7367038429311427689) (395775137899413136489) := hBridge9.trans hBridge8
  have hInt11 : (9710521282827648842119239423879003679767459452896279682210236560095594771249651148597172830237159821449 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (395775137899413136489 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3843182899786298871808836853221468052745626455563993394705647701550315794106051375419850656306654298466490566241616306752561 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (21700246968447233469720854539435468945383484789841566701457414979148248488876433378350264717449 : Int) * (7367038429311427689 : Int) * (3843182899786298871808836853221468052745626455563993394705647701550315794106051375419850656306654298466490566241616306752561 : Int) = (159866553342099577194281321132658812890597782046991856598070556252359615984463985946053226649351695421114380045361 : Int) * 9710521282827648842119239423879003679767459452896279682210236560095594771249651148597172830237159821449 * 395775137899413136489 := by decide +kernel
  have hBridge15 : (q11EdgeS005G015082P00LogP5 * (q11EdgeS005G015082P00LogY ^ 2)) = N3.frac (159866553342099577194281321132658812890597782046991856598070556252359615984463985946053226649351695421114380045361) (3843182899786298871808836853221468052745626455563993394705647701550315794106051375419850656306654298466490566241616306752561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3843182899786298871808836853221468052745626455563993394705647701550315794106051375419850656306654298466490566241616306752561 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3843182899786298871808836853221468052745626455563993394705647701550315794106051375419850656306654298466490566241616306752561 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (159866553342099577194281321132658812890597782046991856598070556252359615984463985946053226649351695421114380045361 : Int) * 3843182899786298871808836853221468052745626455563993394705647701550315794106051375419850656306654298466490566241616306752561 = (159866553342099577194281321132658812890597782046991856598070556252359615984463985946053226649351695421114380045361 : Int) * 3843182899786298871808836853221468052745626455563993394705647701550315794106051375419850656306654298466490566241616306752561 := by decide +kernel
  have hBridge19 : (q11EdgeS005G015082P00LogP5 * (q11EdgeS005G015082P00LogY ^ 2)) = q11EdgeS005G015082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G015082P00LogY ^ 2) 5 q11EdgeS005G015082P00LogP5 q11EdgeS005G015082P00LogP6 q11EdgeS005G015082P00LogP5_exact hBridge19
def q11EdgeS005G015082P00LogPositive : QI := ⟨((301903886733 : Rat) / 1099511627776), ((37737985845 : Rat) / 137438953472)⟩
theorem q11EdgeS005G015082P00LogPositive_exact : logPos q11EdgeS005G015082P00LogArgument q11EdgeS005G015082P00LogK = q11EdgeS005G015082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G015082P00LogArgument q11EdgeS005G015082P00LogK q11EdgeS005G015082P00LogDown q11EdgeS005G015082P00LogUp q11EdgeS005G015082P00LogY q11EdgeS005G015082P00LogH0 q11EdgeS005G015082P00LogP6 q11EdgeS005G015082P00LogPositive
    q11EdgeS005G015082P00LogDown_exact q11EdgeS005G015082P00LogUp_exact q11EdgeS005G015082P00LogY_exact q11EdgeS005G015082P00LogH0_exact q11EdgeS005G015082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G015082P00LogDown = N3.frac (11304163475) (8589934592) := by simp only [q11EdgeS005G015082P00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G015082P00LogUp = N3.frac (1446932924801) (1099511627776) := by simp only [q11EdgeS005G015082P00LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G015082P00LogY = N3.frac (2714228883) (19894098067) := by simp only [q11EdgeS005G015082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G015082P00LogH0 = N3.frac (3762009974905398768359244649882275185217217840705527993048685449799377657963514337304417260346990686068588) (3738550693888644804215907178193416416710471889365067677650941075636803986931115692209911539641306531257865) := by simp only [q11EdgeS005G015082P00LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G015082P00LogP6 = N3.frac (159866553342099577194281321132658812890597782046991856598070556252359615984463985946053226649351695421114380045361) (3843182899786298871808836853221468052745626455563993394705647701550315794106051375419850656306654298466490566241616306752561) := by simp only [q11EdgeS005G015082P00LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (8589934592 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 8589934592 < (11304163475 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G015082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (19894098067 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 19894098067 ≤ (2714228883 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G015082P00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (19894098067 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3738550693888644804215907178193416416710471889365067677650941075636803986931115692209911539641306531257865 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (74375094132671597312801272444349070087805865312875430743279765953557042990464201954546568119019110136851567175046955 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2714228883 : Int) * (3762009974905398768359244649882275185217217840705527993048685449799377657963514337304417260346990686068588 : Int) * (74375094132671597312801272444349070087805865312875430743279765953557042990464201954546568119019110136851567175046955 : Int) = (10210956132022338529713288348773693857470747292145837176497765273027317394669465574496253691517532722259347268627204 : Int) * 19894098067 * 3738550693888644804215907178193416416710471889365067677650941075636803986931115692209911539641306531257865 := by decide +kernel
  have hBridge21 : (q11EdgeS005G015082P00LogY * q11EdgeS005G015082P00LogH0) = N3.frac (10210956132022338529713288348773693857470747292145837176497765273027317394669465574496253691517532722259347268627204) (74375094132671597312801272444349070087805865312875430743279765953557042990464201954546568119019110136851567175046955) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (74375094132671597312801272444349070087805865312875430743279765953557042990464201954546568119019110136851567175046955 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (74375094132671597312801272444349070087805865312875430743279765953557042990464201954546568119019110136851567175046955 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (10210956132022338529713288348773693857470747292145837176497765273027317394669465574496253691517532722259347268627204 : Int) * (74375094132671597312801272444349070087805865312875430743279765953557042990464201954546568119019110136851567175046955 : Int) = (20421912264044677059426576697547387714941494584291674352995530546054634789338931148992507383035065444518694537254408 : Int) * 1 * 74375094132671597312801272444349070087805865312875430743279765953557042990464201954546568119019110136851567175046955 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G015082P00LogY * q11EdgeS005G015082P00LogH0)) = N3.frac (20421912264044677059426576697547387714941494584291674352995530546054634789338931148992507383035065444518694537254408) (74375094132671597312801272444349070087805865312875430743279765953557042990464201954546568119019110136851567175046955) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (19894098067 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (3843182899786298871808836853221468052745626455563993394705647701550315794106051375419850656306654298466490566241616306752561 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (76456657497766063098736462035191570311029021312339702388414393973395130342764766660742742255058892638359451038141074423121802837399587 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2714228883 : Int) * (159866553342099577194281321132658812890597782046991856598070556252359615984463985946053226649351695421114380045361 : Int) * (76456657497766063098736462035191570311029021312339702388414393973395130342764766660742742255058892638359451038141074423121802837399587 : Int) = (433914416506786852282806464245660824532153219167684160444277225852030706607820629928083747627015684937007498365757676361763 : Int) * 19894098067 * 3843182899786298871808836853221468052745626455563993394705647701550315794106051375419850656306654298466490566241616306752561 := by decide +kernel
  have hBridge31 : (q11EdgeS005G015082P00LogY * q11EdgeS005G015082P00LogP6) = N3.frac (433914416506786852282806464245660824532153219167684160444277225852030706607820629928083747627015684937007498365757676361763) (76456657497766063098736462035191570311029021312339702388414393973395130342764766660742742255058892638359451038141074423121802837399587) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (19894098067 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (19894098067 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (395775137899413136489 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (2714228883 : Int) * (2714228883 : Int) * (395775137899413136489 : Int) = (7367038429311427689 : Int) * 19894098067 * 19894098067 := by decide +kernel
  have hBridge36 : (q11EdgeS005G015082P00LogY * q11EdgeS005G015082P00LogY) = N3.frac (7367038429311427689) (395775137899413136489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G015082P00LogY ^ 2) = (q11EdgeS005G015082P00LogY * q11EdgeS005G015082P00LogY) := pow_two q11EdgeS005G015082P00LogY
  have hBridge38 : (q11EdgeS005G015082P00LogY ^ 2) = N3.frac (7367038429311427689) (395775137899413136489) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (395775137899413136489 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (395775137899413136489 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 395775137899413136489 - (7367038429311427689 : Int) * 1) * (395775137899413136489 : Int) = (388408099470101708800 : Int) * 1 * 395775137899413136489 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G015082P00LogY ^ 2)) = N3.frac (388408099470101708800) (395775137899413136489) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (76456657497766063098736462035191570311029021312339702388414393973395130342764766660742742255058892638359451038141074423121802837399587 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (395775137899413136489 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (75033477818132175967502395846400186743182571374525947026100876761397105057710917290415065906864571207409435082649640540873005885030400 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (388408099470101708800 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (433914416506786852282806464245660824532153219167684160444277225852030706607820629928083747627015684937007498365757676361763 : Int) * 395775137899413136489 * (75033477818132175967502395846400186743182571374525947026100876761397105057710917290415065906864571207409435082649640540873005885030400 : Int) = (433914416506786852282806464245660824532153219167684160444277225852030706607820629928083747627015684937007498365757676361763 : Int) * 76456657497766063098736462035191570311029021312339702388414393973395130342764766660742742255058892638359451038141074423121802837399587 * (388408099470101708800 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G015082P00LogY * q11EdgeS005G015082P00LogP6) / ((1 : Rat) - (q11EdgeS005G015082P00LogY ^ 2))) = N3.frac (433914416506786852282806464245660824532153219167684160444277225852030706607820629928083747627015684937007498365757676361763) (75033477818132175967502395846400186743182571374525947026100876761397105057710917290415065906864571207409435082649640540873005885030400) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (75033477818132175967502395846400186743182571374525947026100876761397105057710917290415065906864571207409435082649640540873005885030400 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (37516738909066087983751197923200093371591285687262973513050438380698552528855458645207532953432285603704717541324820270436502942515200 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (433914416506786852282806464245660824532153219167684160444277225852030706607820629928083747627015684937007498365757676361763 : Int) * (37516738909066087983751197923200093371591285687262973513050438380698552528855458645207532953432285603704717541324820270436502942515200 : Int) = (433914416506786852282806464245660824532153219167684160444277225852030706607820629928083747627015684937007498365757676361763 : Int) * 1 * 75033477818132175967502395846400186743182571374525947026100876761397105057710917290415065906864571207409435082649640540873005885030400 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G015082P00LogY * q11EdgeS005G015082P00LogP6) / ((1 : Rat) - (q11EdgeS005G015082P00LogY ^ 2)))) = N3.frac (433914416506786852282806464245660824532153219167684160444277225852030706607820629928083747627015684937007498365757676361763) (37516738909066087983751197923200093371591285687262973513050438380698552528855458645207532953432285603704717541324820270436502942515200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS005G015082P00LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS005G015082P00LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS005G015082P00LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G015082P00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (8589934592 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((1446932924801 : Int) * 8589934592 - (11304163475 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 8589934592 := by decide +kernel
  have hBridge70 : (q11EdgeS005G015082P00LogUp - q11EdgeS005G015082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (8589934592 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1446932924800 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (11304163475 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 8589934592 * (1446932924800 : Int) = (1 : Int) * 1099511627776 * (11304163475 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G015082P00LogUp - q11EdgeS005G015082P00LogDown) / q11EdgeS005G015082P00LogDown) = N3.frac (1) (1446932924800) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (74375094132671597312801272444349070087805865312875430743279765953557042990464201954546568119019110136851567175046955 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (37516738909066087983751197923200093371591285687262973513050438380698552528855458645207532953432285603704717541324820270436502942515200 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (262617172363462615886258385462400653601138999810840814591353068664889867701988210516452730674025999225933022789273741893055520597606400 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((20421912264044677059426576697547387714941494584291674352995530546054634789338931148992507383035065444518694537254408 : Int) * 37516738909066087983751197923200093371591285687262973513050438380698552528855458645207532953432285603704717541324820270436502942515200 - (433914416506786852282806464245660824532153219167684160444277225852030706607820629928083747627015684937007498365757676361763 : Int) * 74375094132671597312801272444349070087805865312875430743279765953557042990464201954546568119019110136851567175046955) * (262617172363462615886258385462400653601138999810840814591353068664889867701988210516452730674025999225933022789273741893055520597606400 : Int) = (72109419360805825630014911764499188190531897332580821948330853839125022665665608934656392985003775028497222123302212840157100457580299 : Int) * 74375094132671597312801272444349070087805865312875430743279765953557042990464201954546568119019110136851567175046955 * 37516738909066087983751197923200093371591285687262973513050438380698552528855458645207532953432285603704717541324820270436502942515200 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G015082P00LogY * q11EdgeS005G015082P00LogH0)) - ((2 : Rat) * ((q11EdgeS005G015082P00LogY * q11EdgeS005G015082P00LogP6) / ((1 : Rat) - (q11EdgeS005G015082P00LogY ^ 2))))) = N3.frac (72109419360805825630014911764499188190531897332580821948330853839125022665665608934656392985003775028497222123302212840157100457580299) (262617172363462615886258385462400653601138999810840814591353068664889867701988210516452730674025999225933022789273741893055520597606400) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G015082P00LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (262617172363462615886258385462400653601138999810840814591353068664889867701988210516452730674025999225933022789273741893055520597606400 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (262617172363462615886258385462400653601138999810840814591353068664889867701988210516452730674025999225933022789273741893055520597606400 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((72109419360805825630014911764499188190531897332580821948330853839125022665665608934656392985003775028497222123302212840157100457580299 : Int) * 1 + (0 : Int) * 262617172363462615886258385462400653601138999810840814591353068664889867701988210516452730674025999225933022789273741893055520597606400) * (262617172363462615886258385462400653601138999810840814591353068664889867701988210516452730674025999225933022789273741893055520597606400 : Int) = (72109419360805825630014911764499188190531897332580821948330853839125022665665608934656392985003775028497222123302212840157100457580299 : Int) * 262617172363462615886258385462400653601138999810840814591353068664889867701988210516452730674025999225933022789273741893055520597606400 * 1 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G015082P00LogY * q11EdgeS005G015082P00LogH0)) - ((2 : Rat) * ((q11EdgeS005G015082P00LogY * q11EdgeS005G015082P00LogP6) / ((1 : Rat) - (q11EdgeS005G015082P00LogY ^ 2))))) + ((q11EdgeS005G015082P00LogK : Rat) * L2.lo)) = N3.frac (72109419360805825630014911764499188190531897332580821948330853839125022665665608934656392985003775028497222123302212840157100457580299) (262617172363462615886258385462400653601138999810840814591353068664889867701988210516452730674025999225933022789273741893055520597606400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (74375094132671597312801272444349070087805865312875430743279765953557042990464201954546568119019110136851567175046955 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (37516738909066087983751197923200093371591285687262973513050438380698552528855458645207532953432285603704717541324820270436502942515200 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (262617172363462615886258385462400653601138999810840814591353068664889867701988210516452730674025999225933022789273741893055520597606400 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((20421912264044677059426576697547387714941494584291674352995530546054634789338931148992507383035065444518694537254408 : Int) * 37516738909066087983751197923200093371591285687262973513050438380698552528855458645207532953432285603704717541324820270436502942515200 + (433914416506786852282806464245660824532153219167684160444277225852030706607820629928083747627015684937007498365757676361763 : Int) * 74375094132671597312801272444349070087805865312875430743279765953557042990464201954546568119019110136851567175046955) * (262617172363462615886258385462400653601138999810840814591353068664889867701988210516452730674025999225933022789273741893055520597606400 : Int) = (72109419366880627461109927696458478689971148876030967016678432085344903827594038827165881803996947495275441712420317817277707926644981 : Int) * 74375094132671597312801272444349070087805865312875430743279765953557042990464201954546568119019110136851567175046955 * 37516738909066087983751197923200093371591285687262973513050438380698552528855458645207532953432285603704717541324820270436502942515200 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G015082P00LogY * q11EdgeS005G015082P00LogH0)) + ((2 : Rat) * ((q11EdgeS005G015082P00LogY * q11EdgeS005G015082P00LogP6) / ((1 : Rat) - (q11EdgeS005G015082P00LogY ^ 2))))) = N3.frac (72109419366880627461109927696458478689971148876030967016678432085344903827594038827165881803996947495275441712420317817277707926644981) (262617172363462615886258385462400653601138999810840814591353068664889867701988210516452730674025999225933022789273741893055520597606400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (262617172363462615886258385462400653601138999810840814591353068664889867701988210516452730674025999225933022789273741893055520597606400 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1446932924800 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (262617172363462615886258385462400653601138999810840814591353068664889867701988210516452730674025999225933022789273741893055520597606400 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((72109419366880627461109927696458478689971148876030967016678432085344903827594038827165881803996947495275441712420317817277707926644981 : Int) * 1446932924800 + (1 : Int) * 262617172363462615886258385462400653601138999810840814591353068664889867701988210516452730674025999225933022789273741893055520597606400) * (262617172363462615886258385462400653601138999810840814591353068664889867701988210516452730674025999225933022789273741893055520597606400 : Int) = (72109419367062126663914897012121298546389140487414568175721489348279164944951460278594580546754627488786932231532135752177238482888949 : Int) * 262617172363462615886258385462400653601138999810840814591353068664889867701988210516452730674025999225933022789273741893055520597606400 * 1446932924800 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G015082P00LogY * q11EdgeS005G015082P00LogH0)) + ((2 : Rat) * ((q11EdgeS005G015082P00LogY * q11EdgeS005G015082P00LogP6) / ((1 : Rat) - (q11EdgeS005G015082P00LogY ^ 2))))) + ((q11EdgeS005G015082P00LogUp - q11EdgeS005G015082P00LogDown) / q11EdgeS005G015082P00LogDown)) = N3.frac (72109419367062126663914897012121298546389140487414568175721489348279164944951460278594580546754627488786932231532135752177238482888949) (262617172363462615886258385462400653601138999810840814591353068664889867701988210516452730674025999225933022789273741893055520597606400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G015082P00LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (262617172363462615886258385462400653601138999810840814591353068664889867701988210516452730674025999225933022789273741893055520597606400 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (262617172363462615886258385462400653601138999810840814591353068664889867701988210516452730674025999225933022789273741893055520597606400 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((72109419367062126663914897012121298546389140487414568175721489348279164944951460278594580546754627488786932231532135752177238482888949 : Int) * 1 + (0 : Int) * 262617172363462615886258385462400653601138999810840814591353068664889867701988210516452730674025999225933022789273741893055520597606400) * (262617172363462615886258385462400653601138999810840814591353068664889867701988210516452730674025999225933022789273741893055520597606400 : Int) = (72109419367062126663914897012121298546389140487414568175721489348279164944951460278594580546754627488786932231532135752177238482888949 : Int) * 262617172363462615886258385462400653601138999810840814591353068664889867701988210516452730674025999225933022789273741893055520597606400 * 1 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G015082P00LogY * q11EdgeS005G015082P00LogH0)) + ((2 : Rat) * ((q11EdgeS005G015082P00LogY * q11EdgeS005G015082P00LogP6) / ((1 : Rat) - (q11EdgeS005G015082P00LogY ^ 2))))) + ((q11EdgeS005G015082P00LogUp - q11EdgeS005G015082P00LogDown) / q11EdgeS005G015082P00LogDown)) + ((q11EdgeS005G015082P00LogK : Rat) * L2.hi)) = N3.frac (72109419367062126663914897012121298546389140487414568175721489348279164944951460278594580546754627488786932231532135752177238482888949) (262617172363462615886258385462400653601138999810840814591353068664889867701988210516452730674025999225933022789273741893055520597606400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (262617172363462615886258385462400653601138999810840814591353068664889867701988210516452730674025999225933022789273741893055520597606400 : Nat) := by decide +kernel
  have hInt113 : (301903886733 : Int) * 262617172363462615886258385462400653601138999810840814591353068664889867701988210516452730674025999225933022789273741893055520597606400 ≤ (72109419360805825630014911764499188190531897332580821948330853839125022665665608934656392985003775028497222123302212840157100457580299 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (72109419360805825630014911764499188190531897332580821948330853839125022665665608934656392985003775028497222123302212840157100457580299 : Int) * 1099511627776 < ((301903886733 : Int)+1) * 262617172363462615886258385462400653601138999810840814591353068664889867701988210516452730674025999225933022789273741893055520597606400 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G015082P00LogY * q11EdgeS005G015082P00LogH0)) - ((2 : Rat) * ((q11EdgeS005G015082P00LogY * q11EdgeS005G015082P00LogP6) / ((1 : Rat) - (q11EdgeS005G015082P00LogY ^ 2))))) + ((q11EdgeS005G015082P00LogK : Rat) * L2.lo))) = N3.frac (301903886733) 1099511627776 := root129_rdn_cert (301903886733 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (262617172363462615886258385462400653601138999810840814591353068664889867701988210516452730674025999225933022789273741893055520597606400 : Nat) := by decide +kernel
  have hInt117 : ((301903886760 : Int)-1) * 262617172363462615886258385462400653601138999810840814591353068664889867701988210516452730674025999225933022789273741893055520597606400 < (72109419367062126663914897012121298546389140487414568175721489348279164944951460278594580546754627488786932231532135752177238482888949 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (72109419367062126663914897012121298546389140487414568175721489348279164944951460278594580546754627488786932231532135752177238482888949 : Int) * 1099511627776 ≤ (301903886760 : Int) * 262617172363462615886258385462400653601138999810840814591353068664889867701988210516452730674025999225933022789273741893055520597606400 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G015082P00LogY * q11EdgeS005G015082P00LogH0)) + ((2 : Rat) * ((q11EdgeS005G015082P00LogY * q11EdgeS005G015082P00LogP6) / ((1 : Rat) - (q11EdgeS005G015082P00LogY ^ 2))))) + ((q11EdgeS005G015082P00LogUp - q11EdgeS005G015082P00LogDown) / q11EdgeS005G015082P00LogDown)) + ((q11EdgeS005G015082P00LogK : Rat) * L2.hi))) = N3.frac (301903886760) 1099511627776 := root129_rup_cert (301903886760 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G015082P00LogPositive.lo = N3.frac (301903886733) (1099511627776) := by simp only [q11EdgeS005G015082P00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G015082P00LogPositive.hi = N3.frac (37737985845) (137438953472) := by simp only [q11EdgeS005G015082P00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (301903886733 : Int) * 1099511627776 = (301903886733 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G015082P00LogY * q11EdgeS005G015082P00LogH0)) - ((2 : Rat) * ((q11EdgeS005G015082P00LogY * q11EdgeS005G015082P00LogP6) / ((1 : Rat) - (q11EdgeS005G015082P00LogY ^ 2))))) + ((q11EdgeS005G015082P00LogK : Rat) * L2.lo))) = q11EdgeS005G015082P00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (301903886760 : Int) * 137438953472 = (37737985845 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G015082P00LogY * q11EdgeS005G015082P00LogH0)) + ((2 : Rat) * ((q11EdgeS005G015082P00LogY * q11EdgeS005G015082P00LogP6) / ((1 : Rat) - (q11EdgeS005G015082P00LogY ^ 2))))) + ((q11EdgeS005G015082P00LogUp - q11EdgeS005G015082P00LogDown) / q11EdgeS005G015082P00LogDown)) + ((q11EdgeS005G015082P00LogK : Rat) * L2.hi))) = q11EdgeS005G015082P00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G015082P00LogValue : QI := ⟨((301903886733 : Rat) / 1099511627776), ((37737985845 : Rat) / 137438953472)⟩
theorem q11EdgeS005G015082P00LogValue_exact : logI q11EdgeS005G015082P00LogArgument = q11EdgeS005G015082P00LogValue := by
  refine q11LogI082_exact q11EdgeS005G015082P00LogArgument q11EdgeS005G015082P00LogK q11EdgeS005G015082P00LogPositive q11EdgeS005G015082P00LogValue q11EdgeS005G015082P00LogK_exact q11EdgeS005G015082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G015082P00LogArgument = N3.frac (200736431869916552169957955797465841) (152537852429968186100652546025000000) := by simp only [q11EdgeS005G015082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (152537852429968186100652546025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 152537852429968186100652546025000000 < (200736431869916552169957955797465841 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G015082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G015082P00LogPositive.lo = N3.frac (301903886733) (1099511627776) := by simp only [q11EdgeS005G015082P00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G015082P00LogPositive.hi = N3.frac (37737985845) (137438953472) := by simp only [q11EdgeS005G015082P00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G015082P00LogValue.lo = N3.frac (301903886733) (1099511627776) := by simp only [q11EdgeS005G015082P00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G015082P00LogValue.hi = N3.frac (37737985845) (137438953472) := by simp only [q11EdgeS005G015082P00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (301903886733 : Int) * 1099511627776 = (301903886733 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G015082P00LogPositive.lo = q11EdgeS005G015082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (37737985845 : Int) * 137438953472 = (37737985845 : Int) * 137438953472 := by decide +kernel
  have hBridge20 : q11EdgeS005G015082P00LogPositive.hi = q11EdgeS005G015082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G015082P00AtanMagnitude : Rat := ((163272509467386279 : Rat) / 417227179750000000)
def q11EdgeS005G015082P00AtanReduced : Rat := ((163272509467386279 : Rat) / 417227179750000000)
def q11EdgeS005G015082P00AtanRatio : Rat := ((-90682160815227442 : Rat) / 997726868967386279)
def q11EdgeS005G015082P00AtanDown : Rat := ((-12491656453 : Rat) / 137438953472)
def q11EdgeS005G015082P00AtanUp : Rat := ((-99933251623 : Rat) / 1099511627776)
def q11EdgeS005G015082P00AtanIndex : Nat := 2
theorem q11EdgeS005G015082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G015082P00AtanArgument = q11EdgeS005G015082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS005G015082P00AtanArgument = N3.frac (163272509467386279) (417227179750000000) := by simp only [q11EdgeS005G015082P00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (417227179750000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 417227179750000000 ≤ (163272509467386279 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G015082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G015082P00AtanMagnitude = N3.frac (163272509467386279) (417227179750000000) := by simp only [q11EdgeS005G015082P00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (417227179750000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (417227179750000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (163272509467386279 : Int) * 417227179750000000 = (163272509467386279 : Int) * 417227179750000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G015082P00AtanArgument = q11EdgeS005G015082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G015082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS005G015082P00AtanMagnitude = q11EdgeS005G015082P00AtanReduced := by
  have hBridge1 : q11EdgeS005G015082P00AtanMagnitude = N3.frac (163272509467386279) (417227179750000000) := by simp only [q11EdgeS005G015082P00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (417227179750000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (163272509467386279 : Int) * 1 ≤ (1 : Int) * 417227179750000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G015082P00AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G015082P00AtanReduced = N3.frac (163272509467386279) (417227179750000000) := by simp only [q11EdgeS005G015082P00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (417227179750000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (417227179750000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (163272509467386279 : Int) * 417227179750000000 = (163272509467386279 : Int) * 417227179750000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G015082P00AtanMagnitude = q11EdgeS005G015082P00AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G015082P00AtanIndex_exact : atIdx q11EdgeS005G015082P00AtanReduced = q11EdgeS005G015082P00AtanIndex := by
  have hBridge1 : q11EdgeS005G015082P00AtanReduced = N3.frac (163272509467386279) (417227179750000000) := by simp only [q11EdgeS005G015082P00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (417227179750000000 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 417227179750000000 ≤ (163272509467386279 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G015082P00AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (417227179750000000 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 417227179750000000 ≤ (163272509467386279 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G015082P00AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (417227179750000000 : Int) := by decide +kernel
  have hInt35 : 0 < (8 : Int) := by decide +kernel
  have hInt36 : (163272509467386279 : Int) * 8 < (5 : Int) * 417227179750000000 := by decide +kernel
  have hBridge37 : q11EdgeS005G015082P00AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS005G015082P00AtanIndex]
theorem q11EdgeS005G015082P00AtanRatio_exact : (q11EdgeS005G015082P00AtanReduced - (q11EdgeS005G015082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS005G015082P00AtanReduced * ((q11EdgeS005G015082P00AtanIndex : Rat) / 4)) = q11EdgeS005G015082P00AtanRatio := by
  have hBridge1 : q11EdgeS005G015082P00AtanReduced = N3.frac (163272509467386279) (417227179750000000) := by simp only [q11EdgeS005G015082P00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS005G015082P00AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS005G015082P00AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G015082P00AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G015082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (417227179750000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (417227179750000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((163272509467386279 : Int) * 2 - (1 : Int) * 417227179750000000) * (417227179750000000 : Int) = (-45341080407613721 : Int) * 417227179750000000 * 2 := by decide +kernel
  have hBridge16 : (q11EdgeS005G015082P00AtanReduced - ((q11EdgeS005G015082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (-45341080407613721) (417227179750000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (417227179750000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (834454359500000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (163272509467386279 : Int) * (1 : Int) * (834454359500000000 : Int) = (163272509467386279 : Int) * 417227179750000000 * 2 := by decide +kernel
  have hBridge22 : (q11EdgeS005G015082P00AtanReduced * ((q11EdgeS005G015082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (163272509467386279) (834454359500000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (834454359500000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (834454359500000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 834454359500000000 + (163272509467386279 : Int) * 1) * (834454359500000000 : Int) = (997726868967386279 : Int) * 1 * 834454359500000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G015082P00AtanReduced * ((q11EdgeS005G015082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (997726868967386279) (834454359500000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (417227179750000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (834454359500000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (997726868967386279 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (997726868967386279 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-45341080407613721 : Int) * 834454359500000000 * (997726868967386279 : Int) = (-90682160815227442 : Int) * 417227179750000000 * (997726868967386279 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G015082P00AtanReduced - ((q11EdgeS005G015082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G015082P00AtanReduced * ((q11EdgeS005G015082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-90682160815227442) (997726868967386279) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G015082P00AtanRatio = N3.frac (-90682160815227442) (997726868967386279) := by simp only [q11EdgeS005G015082P00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (997726868967386279 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (997726868967386279 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-90682160815227442 : Int) * 997726868967386279 = (-90682160815227442 : Int) * 997726868967386279 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G015082P00AtanReduced - ((q11EdgeS005G015082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G015082P00AtanReduced * ((q11EdgeS005G015082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G015082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G015082P00AtanDown_exact : rdn q11EdgeS005G015082P00AtanRatio = q11EdgeS005G015082P00AtanDown := by
  have hBridge1 : q11EdgeS005G015082P00AtanRatio = N3.frac (-90682160815227442) (997726868967386279) := by simp only [q11EdgeS005G015082P00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (997726868967386279 : Nat) := by decide +kernel
  have hInt3 : (-99933251624 : Int) * 997726868967386279 ≤ (-90682160815227442 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-90682160815227442 : Int) * 1099511627776 < ((-99933251624 : Int)+1) * 997726868967386279 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G015082P00AtanRatio) = N3.frac (-99933251624) 1099511627776 := root129_rdn_cert (-99933251624 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G015082P00AtanDown = N3.frac (-12491656453) (137438953472) := by simp only [q11EdgeS005G015082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-99933251624 : Int) * 137438953472 = (-12491656453 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G015082P00AtanRatio) = q11EdgeS005G015082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G015082P00AtanUp_exact : rup q11EdgeS005G015082P00AtanRatio = q11EdgeS005G015082P00AtanUp := by
  have hBridge1 : q11EdgeS005G015082P00AtanRatio = N3.frac (-90682160815227442) (997726868967386279) := by simp only [q11EdgeS005G015082P00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (997726868967386279 : Nat) := by decide +kernel
  have hInt3 : ((-99933251623 : Int)-1) * 997726868967386279 < (-90682160815227442 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-90682160815227442 : Int) * 1099511627776 ≤ (-99933251623 : Int) * 997726868967386279 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G015082P00AtanRatio) = N3.frac (-99933251623) 1099511627776 := root129_rup_cert (-99933251623 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G015082P00AtanUp = N3.frac (-99933251623) (1099511627776) := by simp only [q11EdgeS005G015082P00AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-99933251623 : Int) * 1099511627776 = (-99933251623 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G015082P00AtanRatio) = q11EdgeS005G015082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G015082P00AtanH0 : Rat := ((8310172241920712181401984219452299484735650013067715524773018267091210396305239920496676045806310269042239498307997 : Rat) / (3465 * 2 ^ 370))
def q11EdgeS005G015082P00AtanH1 : Rat := ((146323967425713294074370684620862511117635127828595693410028045773234314061578361379156665307 : Rat) / (3465 * 2 ^ 296))
def q11EdgeS005G015082P00AtanH2 : Rat := ((4643426296447823834393815959499374830785511221058928016388497090159597 : Rat) / (3465 * 2 ^ 222))
def q11EdgeS005G015082P00AtanH3 : Rat := ((35098953779595839666515242906126099880808297935 : Rat) / (693 * 2 ^ 148))
def q11EdgeS005G015082P00AtanH4 : Rat := ((206379751917806400531743 : Rat) / (99 * 2 ^ 74))
def q11EdgeS005G015082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G015082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G015082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G015082P00AtanP1 : Rat := ((156041480939776541209 : Rat) / (1 * 2 ^ 74))
def q11EdgeS005G015082P00AtanP2 : Rat := ((24348943773878645602246646046751275181681 : Rat) / (1 * 2 ^ 148))
def q11EdgeS005G015082P00AtanP3 : Rat := ((3799445245795375362078146940756069952773558829230333258392329 : Rat) / (1 * 2 ^ 222))
def q11EdgeS005G015082P00AtanP4 : Rat := ((592871062903503660260766632234706428762120280169755555456527514965261819557985761 : Rat) / (1 * 2 ^ 296))
def q11EdgeS005G015082P00AtanP5 : Rat := ((92512478661802125210865349996053987153807550365285260446825536373849617887114782536676007687451725049 : Rat) / (1 * 2 ^ 370))
def q11EdgeS005G015082P00AtanP6 : Rat := ((14435784175797080300508559391534836720497955640012630639424964564915764109812477451160107460732918297567109397709686044241 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS005G015082P00AtanH6_exact : hsum (-q11EdgeS005G015082P00AtanDown ^ 2) 6 0 = q11EdgeS005G015082P00AtanH6 := by
  have hBridge1 : q11EdgeS005G015082P00AtanDown = N3.frac (-12491656453) (137438953472) := by simp only [q11EdgeS005G015082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-12491656453 : Int) * (-12491656453 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (156041480939776541209 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G015082P00AtanDown * q11EdgeS005G015082P00AtanDown) = N3.frac (156041480939776541209) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082P00AtanDown ^ 2) = (q11EdgeS005G015082P00AtanDown * q11EdgeS005G015082P00AtanDown) := pow_two q11EdgeS005G015082P00AtanDown
  have hBridge8 : (q11EdgeS005G015082P00AtanDown ^ 2) = N3.frac (156041480939776541209) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G015082P00AtanDown ^ 2)) = N3.frac (-156041480939776541209) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (156041480939776541209) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G015082P00AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G015082P00AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G015082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G015082P00AtanH5_exact : hsum (-q11EdgeS005G015082P00AtanDown ^ 2) 5 1 = q11EdgeS005G015082P00AtanH5 := by
  have hBridge1 : q11EdgeS005G015082P00AtanDown = N3.frac (-12491656453) (137438953472) := by simp only [q11EdgeS005G015082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-12491656453 : Int) * (-12491656453 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (156041480939776541209 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G015082P00AtanDown * q11EdgeS005G015082P00AtanDown) = N3.frac (156041480939776541209) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082P00AtanDown ^ 2) = (q11EdgeS005G015082P00AtanDown * q11EdgeS005G015082P00AtanDown) := pow_two q11EdgeS005G015082P00AtanDown
  have hBridge8 : (q11EdgeS005G015082P00AtanDown ^ 2) = N3.frac (156041480939776541209) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G015082P00AtanDown ^ 2)) = N3.frac (-156041480939776541209) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (156041480939776541209) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G015082P00AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G015082P00AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G015082P00AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G015082P00AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-156041480939776541209 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G015082P00AtanDown ^ 2)) * q11EdgeS005G015082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G015082P00AtanDown ^ 2)) * q11EdgeS005G015082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G015082P00AtanDown ^ 2)) * q11EdgeS005G015082P00AtanH6)) = q11EdgeS005G015082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G015082P00AtanDown ^ 2) 5 0 q11EdgeS005G015082P00AtanH6 q11EdgeS005G015082P00AtanH5 q11EdgeS005G015082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_c10cad89ec8a8a32 : q11EdgeS005G015082P00AtanH4 = N3.frac (206379751917806400531743) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS005G015082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082P00AtanH4_exact : hsum (-q11EdgeS005G015082P00AtanDown ^ 2) 4 2 = q11EdgeS005G015082P00AtanH4 := by
  have hBridge1 : q11EdgeS005G015082P00AtanDown = N3.frac (-12491656453) (137438953472) := by simp only [q11EdgeS005G015082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-12491656453 : Int) * (-12491656453 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (156041480939776541209 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G015082P00AtanDown * q11EdgeS005G015082P00AtanDown) = N3.frac (156041480939776541209) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082P00AtanDown ^ 2) = (q11EdgeS005G015082P00AtanDown * q11EdgeS005G015082P00AtanDown) := pow_two q11EdgeS005G015082P00AtanDown
  have hBridge8 : (q11EdgeS005G015082P00AtanDown ^ 2) = N3.frac (156041480939776541209) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G015082P00AtanDown ^ 2)) = N3.frac (-156041480939776541209) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (156041480939776541209) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G015082P00AtanH4 = N3.frac (206379751917806400531743) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_c10cad89ec8a8a32
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G015082P00AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G015082P00AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-156041480939776541209 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-156041480939776541209 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G015082P00AtanDown ^ 2)) * q11EdgeS005G015082P00AtanH5) = N3.frac (-156041480939776541209) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-156041480939776541209 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (206379751917806400531743 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G015082P00AtanDown ^ 2)) * q11EdgeS005G015082P00AtanH5)) = N3.frac (206379751917806400531743) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (206379751917806400531743 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (206379751917806400531743 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G015082P00AtanDown ^ 2)) * q11EdgeS005G015082P00AtanH5)) = q11EdgeS005G015082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G015082P00AtanDown ^ 2) 4 1 q11EdgeS005G015082P00AtanH5 q11EdgeS005G015082P00AtanH4 q11EdgeS005G015082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_96b9930bf3e850ec : q11EdgeS005G015082P00AtanH3 = N3.frac (35098953779595839666515242906126099880808297935) (((693 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS005G015082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082P00AtanH3_exact : hsum (-q11EdgeS005G015082P00AtanDown ^ 2) 3 3 = q11EdgeS005G015082P00AtanH3 := by
  have hBridge1 : q11EdgeS005G015082P00AtanDown = N3.frac (-12491656453) (137438953472) := by simp only [q11EdgeS005G015082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-12491656453 : Int) * (-12491656453 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (156041480939776541209 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G015082P00AtanDown * q11EdgeS005G015082P00AtanDown) = N3.frac (156041480939776541209) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082P00AtanDown ^ 2) = (q11EdgeS005G015082P00AtanDown * q11EdgeS005G015082P00AtanDown) := pow_two q11EdgeS005G015082P00AtanDown
  have hBridge8 : (q11EdgeS005G015082P00AtanDown ^ 2) = N3.frac (156041480939776541209) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G015082P00AtanDown ^ 2)) = N3.frac (-156041480939776541209) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (156041480939776541209) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G015082P00AtanH3 = N3.frac (35098953779595839666515242906126099880808297935) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_96b9930bf3e850ec
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G015082P00AtanH4 = N3.frac (206379751917806400531743) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_c10cad89ec8a8a32
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-156041480939776541209 : Int) * (206379751917806400531743 : Int) * (((99 * 2 ^ 148 : Nat) : Int) : Int) = (-32203802125238198525333548249843534952097287 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G015082P00AtanDown ^ 2)) * q11EdgeS005G015082P00AtanH4) = N3.frac (-32203802125238198525333548249843534952097287) (((99 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 148 : Nat) : Int) + (-32203802125238198525333548249843534952097287 : Int) * 7) * (((693 * 2 ^ 148 : Nat) : Int) : Int) = (35098953779595839666515242906126099880808297935 : Int) * 7 * ((99 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G015082P00AtanDown ^ 2)) * q11EdgeS005G015082P00AtanH4)) = N3.frac (35098953779595839666515242906126099880808297935) (((693 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (35098953779595839666515242906126099880808297935 : Int) * ((693 * 2 ^ 148 : Nat) : Int) = (35098953779595839666515242906126099880808297935 : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G015082P00AtanDown ^ 2)) * q11EdgeS005G015082P00AtanH4)) = q11EdgeS005G015082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G015082P00AtanDown ^ 2) 3 2 q11EdgeS005G015082P00AtanH4 q11EdgeS005G015082P00AtanH3 q11EdgeS005G015082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_06faec22f6be3a2b : q11EdgeS005G015082P00AtanH2 = N3.frac (4643426296447823834393815959499374830785511221058928016388497090159597) (((3465 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS005G015082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082P00AtanH2_exact : hsum (-q11EdgeS005G015082P00AtanDown ^ 2) 2 4 = q11EdgeS005G015082P00AtanH2 := by
  have hBridge1 : q11EdgeS005G015082P00AtanDown = N3.frac (-12491656453) (137438953472) := by simp only [q11EdgeS005G015082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-12491656453 : Int) * (-12491656453 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (156041480939776541209 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G015082P00AtanDown * q11EdgeS005G015082P00AtanDown) = N3.frac (156041480939776541209) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082P00AtanDown ^ 2) = (q11EdgeS005G015082P00AtanDown * q11EdgeS005G015082P00AtanDown) := pow_two q11EdgeS005G015082P00AtanDown
  have hBridge8 : (q11EdgeS005G015082P00AtanDown ^ 2) = N3.frac (156041480939776541209) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G015082P00AtanDown ^ 2)) = N3.frac (-156041480939776541209) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (156041480939776541209) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G015082P00AtanH2 = N3.frac (4643426296447823834393815959499374830785511221058928016388497090159597) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_06faec22f6be3a2b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G015082P00AtanH3 = N3.frac (35098953779595839666515242906126099880808297935) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_96b9930bf3e850ec
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-156041480939776541209 : Int) * (35098953779595839666515242906126099880808297935 : Int) * (((693 * 2 ^ 222 : Nat) : Int) : Int) = (-5476892727204902006448880865355236684424810029245233192540677103415 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G015082P00AtanDown ^ 2)) * q11EdgeS005G015082P00AtanH3) = N3.frac (-5476892727204902006448880865355236684424810029245233192540677103415) (((693 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 222 : Nat) : Int) + (-5476892727204902006448880865355236684424810029245233192540677103415 : Int) * 5) * (((3465 * 2 ^ 222 : Nat) : Int) : Int) = (4643426296447823834393815959499374830785511221058928016388497090159597 : Int) * 5 * ((693 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G015082P00AtanDown ^ 2)) * q11EdgeS005G015082P00AtanH3)) = N3.frac (4643426296447823834393815959499374830785511221058928016388497090159597) (((3465 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (4643426296447823834393815959499374830785511221058928016388497090159597 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) = (4643426296447823834393815959499374830785511221058928016388497090159597 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G015082P00AtanDown ^ 2)) * q11EdgeS005G015082P00AtanH3)) = q11EdgeS005G015082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G015082P00AtanDown ^ 2) 2 3 q11EdgeS005G015082P00AtanH3 q11EdgeS005G015082P00AtanH2 q11EdgeS005G015082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_96267c37275706cf : q11EdgeS005G015082P00AtanH1 = N3.frac (146323967425713294074370684620862511117635127828595693410028045773234314061578361379156665307) (((3465 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS005G015082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082P00AtanH1_exact : hsum (-q11EdgeS005G015082P00AtanDown ^ 2) 1 5 = q11EdgeS005G015082P00AtanH1 := by
  have hBridge1 : q11EdgeS005G015082P00AtanDown = N3.frac (-12491656453) (137438953472) := by simp only [q11EdgeS005G015082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-12491656453 : Int) * (-12491656453 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (156041480939776541209 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G015082P00AtanDown * q11EdgeS005G015082P00AtanDown) = N3.frac (156041480939776541209) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082P00AtanDown ^ 2) = (q11EdgeS005G015082P00AtanDown * q11EdgeS005G015082P00AtanDown) := pow_two q11EdgeS005G015082P00AtanDown
  have hBridge8 : (q11EdgeS005G015082P00AtanDown ^ 2) = N3.frac (156041480939776541209) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G015082P00AtanDown ^ 2)) = N3.frac (-156041480939776541209) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (156041480939776541209) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G015082P00AtanH1 = N3.frac (146323967425713294074370684620862511117635127828595693410028045773234314061578361379156665307) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_96267c37275706cf
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G015082P00AtanH2 = N3.frac (4643426296447823834393815959499374830785511221058928016388497090159597) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_06faec22f6be3a2b
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-156041480939776541209 : Int) * (4643426296447823834393815959499374830785511221058928016388497090159597 : Int) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (-724567115932420278132738511189474883267746839164079682768342914535086015087507098457332773 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G015082P00AtanDown ^ 2)) * q11EdgeS005G015082P00AtanH2) = N3.frac (-724567115932420278132738511189474883267746839164079682768342914535086015087507098457332773) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) + (-724567115932420278132738511189474883267746839164079682768342914535086015087507098457332773 : Int) * 3) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (146323967425713294074370684620862511117635127828595693410028045773234314061578361379156665307 : Int) * 3 * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G015082P00AtanDown ^ 2)) * q11EdgeS005G015082P00AtanH2)) = N3.frac (146323967425713294074370684620862511117635127828595693410028045773234314061578361379156665307) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (146323967425713294074370684620862511117635127828595693410028045773234314061578361379156665307 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) = (146323967425713294074370684620862511117635127828595693410028045773234314061578361379156665307 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G015082P00AtanDown ^ 2)) * q11EdgeS005G015082P00AtanH2)) = q11EdgeS005G015082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G015082P00AtanDown ^ 2) 1 4 q11EdgeS005G015082P00AtanH2 q11EdgeS005G015082P00AtanH1 q11EdgeS005G015082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_db49ddd01a8eec31 : q11EdgeS005G015082P00AtanH0 = N3.frac (8310172241920712181401984219452299484735650013067715524773018267091210396305239920496676045806310269042239498307997) (((3465 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS005G015082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082P00AtanH0_exact : hsum (-q11EdgeS005G015082P00AtanDown ^ 2) 0 6 = q11EdgeS005G015082P00AtanH0 := by
  have hBridge1 : q11EdgeS005G015082P00AtanDown = N3.frac (-12491656453) (137438953472) := by simp only [q11EdgeS005G015082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-12491656453 : Int) * (-12491656453 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (156041480939776541209 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G015082P00AtanDown * q11EdgeS005G015082P00AtanDown) = N3.frac (156041480939776541209) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082P00AtanDown ^ 2) = (q11EdgeS005G015082P00AtanDown * q11EdgeS005G015082P00AtanDown) := pow_two q11EdgeS005G015082P00AtanDown
  have hBridge8 : (q11EdgeS005G015082P00AtanDown ^ 2) = N3.frac (156041480939776541209) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G015082P00AtanDown ^ 2)) = N3.frac (-156041480939776541209) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (156041480939776541209) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G015082P00AtanH0 = N3.frac (8310172241920712181401984219452299484735650013067715524773018267091210396305239920496676045806310269042239498307997) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_db49ddd01a8eec31
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G015082P00AtanH1 = N3.frac (146323967425713294074370684620862511117635127828595693410028045773234314061578361379156665307) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_96267c37275706cf
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-156041480939776541209 : Int) * (146323967425713294074370684620862511117635127828595693410028045773234314061578361379156665307 : Int) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (-22832608574091924466355254851754582317651779666828707675763266460512378245409174263482192302590652307550906136163 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G015082P00AtanDown ^ 2)) * q11EdgeS005G015082P00AtanH1) = N3.frac (-22832608574091924466355254851754582317651779666828707675763266460512378245409174263482192302590652307550906136163) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) + (-22832608574091924466355254851754582317651779666828707675763266460512378245409174263482192302590652307550906136163 : Int) * 1) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (8310172241920712181401984219452299484735650013067715524773018267091210396305239920496676045806310269042239498307997 : Int) * 1 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G015082P00AtanDown ^ 2)) * q11EdgeS005G015082P00AtanH1)) = N3.frac (8310172241920712181401984219452299484735650013067715524773018267091210396305239920496676045806310269042239498307997) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8310172241920712181401984219452299484735650013067715524773018267091210396305239920496676045806310269042239498307997 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) = (8310172241920712181401984219452299484735650013067715524773018267091210396305239920496676045806310269042239498307997 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G015082P00AtanDown ^ 2)) * q11EdgeS005G015082P00AtanH1)) = q11EdgeS005G015082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G015082P00AtanDown ^ 2) 0 5 q11EdgeS005G015082P00AtanH1 q11EdgeS005G015082P00AtanH0 q11EdgeS005G015082P00AtanH1_exact hBridge33
theorem q11EdgeS005G015082P00AtanP0_exact : (q11EdgeS005G015082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G015082P00AtanP0 := by
  have hBridge1 : q11EdgeS005G015082P00AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G015082P00AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G015082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_0eaad8badaea6a1d : q11EdgeS005G015082P00AtanP1 = N3.frac (156041480939776541209) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS005G015082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082P00AtanP1_exact : (q11EdgeS005G015082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G015082P00AtanP1 := by
  have hBridge1 : q11EdgeS005G015082P00AtanP1 = N3.frac (156041480939776541209) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_0eaad8badaea6a1d
  have hBridge2 : q11EdgeS005G015082P00AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G015082P00AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G015082P00AtanDown = N3.frac (-12491656453) (137438953472) := by simp only [q11EdgeS005G015082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-12491656453 : Int) * (-12491656453 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (156041480939776541209 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G015082P00AtanDown * q11EdgeS005G015082P00AtanDown) = N3.frac (156041480939776541209) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G015082P00AtanDown ^ 2) = (q11EdgeS005G015082P00AtanDown * q11EdgeS005G015082P00AtanDown) := pow_two q11EdgeS005G015082P00AtanDown
  have hBridge10 : (q11EdgeS005G015082P00AtanDown ^ 2) = N3.frac (156041480939776541209) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (156041480939776541209 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (156041480939776541209 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G015082P00AtanP0 * (q11EdgeS005G015082P00AtanDown ^ 2)) = N3.frac (156041480939776541209) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (156041480939776541209 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (156041480939776541209 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G015082P00AtanP0 * (q11EdgeS005G015082P00AtanDown ^ 2)) = q11EdgeS005G015082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G015082P00AtanDown ^ 2) 0 q11EdgeS005G015082P00AtanP0 q11EdgeS005G015082P00AtanP1 q11EdgeS005G015082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_d5cc2efdc055e87d : q11EdgeS005G015082P00AtanP2 = N3.frac (24348943773878645602246646046751275181681) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS005G015082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082P00AtanP2_exact : (q11EdgeS005G015082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G015082P00AtanP2 := by
  have hBridge1 : q11EdgeS005G015082P00AtanP2 = N3.frac (24348943773878645602246646046751275181681) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_d5cc2efdc055e87d
  have hBridge2 : q11EdgeS005G015082P00AtanP1 = N3.frac (156041480939776541209) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_0eaad8badaea6a1d
  have hBridge3 : q11EdgeS005G015082P00AtanDown = N3.frac (-12491656453) (137438953472) := by simp only [q11EdgeS005G015082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-12491656453 : Int) * (-12491656453 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (156041480939776541209 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G015082P00AtanDown * q11EdgeS005G015082P00AtanDown) = N3.frac (156041480939776541209) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G015082P00AtanDown ^ 2) = (q11EdgeS005G015082P00AtanDown * q11EdgeS005G015082P00AtanDown) := pow_two q11EdgeS005G015082P00AtanDown
  have hBridge10 : (q11EdgeS005G015082P00AtanDown ^ 2) = N3.frac (156041480939776541209) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (156041480939776541209 : Int) * (156041480939776541209 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (24348943773878645602246646046751275181681 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G015082P00AtanP1 * (q11EdgeS005G015082P00AtanDown ^ 2)) = N3.frac (24348943773878645602246646046751275181681) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (24348943773878645602246646046751275181681 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (24348943773878645602246646046751275181681 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G015082P00AtanP1 * (q11EdgeS005G015082P00AtanDown ^ 2)) = q11EdgeS005G015082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G015082P00AtanDown ^ 2) 1 q11EdgeS005G015082P00AtanP1 q11EdgeS005G015082P00AtanP2 q11EdgeS005G015082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_feb501439fe09586 : q11EdgeS005G015082P00AtanP3 = N3.frac (3799445245795375362078146940756069952773558829230333258392329) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS005G015082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082P00AtanP3_exact : (q11EdgeS005G015082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G015082P00AtanP3 := by
  have hBridge1 : q11EdgeS005G015082P00AtanP3 = N3.frac (3799445245795375362078146940756069952773558829230333258392329) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_feb501439fe09586
  have hBridge2 : q11EdgeS005G015082P00AtanP2 = N3.frac (24348943773878645602246646046751275181681) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_d5cc2efdc055e87d
  have hBridge3 : q11EdgeS005G015082P00AtanDown = N3.frac (-12491656453) (137438953472) := by simp only [q11EdgeS005G015082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-12491656453 : Int) * (-12491656453 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (156041480939776541209 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G015082P00AtanDown * q11EdgeS005G015082P00AtanDown) = N3.frac (156041480939776541209) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G015082P00AtanDown ^ 2) = (q11EdgeS005G015082P00AtanDown * q11EdgeS005G015082P00AtanDown) := pow_two q11EdgeS005G015082P00AtanDown
  have hBridge10 : (q11EdgeS005G015082P00AtanDown ^ 2) = N3.frac (156041480939776541209) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (24348943773878645602246646046751275181681 : Int) * (156041480939776541209 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (3799445245795375362078146940756069952773558829230333258392329 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G015082P00AtanP2 * (q11EdgeS005G015082P00AtanDown ^ 2)) = N3.frac (3799445245795375362078146940756069952773558829230333258392329) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3799445245795375362078146940756069952773558829230333258392329 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (3799445245795375362078146940756069952773558829230333258392329 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G015082P00AtanP2 * (q11EdgeS005G015082P00AtanDown ^ 2)) = q11EdgeS005G015082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G015082P00AtanDown ^ 2) 2 q11EdgeS005G015082P00AtanP2 q11EdgeS005G015082P00AtanP3 q11EdgeS005G015082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_f2fc708b12a9f5ce : q11EdgeS005G015082P00AtanP4 = N3.frac (592871062903503660260766632234706428762120280169755555456527514965261819557985761) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS005G015082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082P00AtanP4_exact : (q11EdgeS005G015082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G015082P00AtanP4 := by
  have hBridge1 : q11EdgeS005G015082P00AtanP4 = N3.frac (592871062903503660260766632234706428762120280169755555456527514965261819557985761) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_f2fc708b12a9f5ce
  have hBridge2 : q11EdgeS005G015082P00AtanP3 = N3.frac (3799445245795375362078146940756069952773558829230333258392329) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_feb501439fe09586
  have hBridge3 : q11EdgeS005G015082P00AtanDown = N3.frac (-12491656453) (137438953472) := by simp only [q11EdgeS005G015082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-12491656453 : Int) * (-12491656453 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (156041480939776541209 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G015082P00AtanDown * q11EdgeS005G015082P00AtanDown) = N3.frac (156041480939776541209) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G015082P00AtanDown ^ 2) = (q11EdgeS005G015082P00AtanDown * q11EdgeS005G015082P00AtanDown) := pow_two q11EdgeS005G015082P00AtanDown
  have hBridge10 : (q11EdgeS005G015082P00AtanDown ^ 2) = N3.frac (156041480939776541209) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3799445245795375362078146940756069952773558829230333258392329 : Int) * (156041480939776541209 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (592871062903503660260766632234706428762120280169755555456527514965261819557985761 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G015082P00AtanP3 * (q11EdgeS005G015082P00AtanDown ^ 2)) = N3.frac (592871062903503660260766632234706428762120280169755555456527514965261819557985761) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (592871062903503660260766632234706428762120280169755555456527514965261819557985761 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (592871062903503660260766632234706428762120280169755555456527514965261819557985761 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G015082P00AtanP3 * (q11EdgeS005G015082P00AtanDown ^ 2)) = q11EdgeS005G015082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G015082P00AtanDown ^ 2) 3 q11EdgeS005G015082P00AtanP3 q11EdgeS005G015082P00AtanP4 q11EdgeS005G015082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_925b04c3453c6876 : q11EdgeS005G015082P00AtanP5 = N3.frac (92512478661802125210865349996053987153807550365285260446825536373849617887114782536676007687451725049) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS005G015082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082P00AtanP5_exact : (q11EdgeS005G015082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G015082P00AtanP5 := by
  have hBridge1 : q11EdgeS005G015082P00AtanP5 = N3.frac (92512478661802125210865349996053987153807550365285260446825536373849617887114782536676007687451725049) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_925b04c3453c6876
  have hBridge2 : q11EdgeS005G015082P00AtanP4 = N3.frac (592871062903503660260766632234706428762120280169755555456527514965261819557985761) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_f2fc708b12a9f5ce
  have hBridge3 : q11EdgeS005G015082P00AtanDown = N3.frac (-12491656453) (137438953472) := by simp only [q11EdgeS005G015082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-12491656453 : Int) * (-12491656453 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (156041480939776541209 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G015082P00AtanDown * q11EdgeS005G015082P00AtanDown) = N3.frac (156041480939776541209) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G015082P00AtanDown ^ 2) = (q11EdgeS005G015082P00AtanDown * q11EdgeS005G015082P00AtanDown) := pow_two q11EdgeS005G015082P00AtanDown
  have hBridge10 : (q11EdgeS005G015082P00AtanDown ^ 2) = N3.frac (156041480939776541209) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (592871062903503660260766632234706428762120280169755555456527514965261819557985761 : Int) * (156041480939776541209 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (92512478661802125210865349996053987153807550365285260446825536373849617887114782536676007687451725049 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G015082P00AtanP4 * (q11EdgeS005G015082P00AtanDown ^ 2)) = N3.frac (92512478661802125210865349996053987153807550365285260446825536373849617887114782536676007687451725049) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (92512478661802125210865349996053987153807550365285260446825536373849617887114782536676007687451725049 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (92512478661802125210865349996053987153807550365285260446825536373849617887114782536676007687451725049 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G015082P00AtanP4 * (q11EdgeS005G015082P00AtanDown ^ 2)) = q11EdgeS005G015082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G015082P00AtanDown ^ 2) 4 q11EdgeS005G015082P00AtanP4 q11EdgeS005G015082P00AtanP5 q11EdgeS005G015082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_8cd1bcd11ad70b94 : q11EdgeS005G015082P00AtanP6 = N3.frac (14435784175797080300508559391534836720497955640012630639424964564915764109812477451160107460732918297567109397709686044241) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS005G015082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082P00AtanP6_exact : (q11EdgeS005G015082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G015082P00AtanP6 := by
  have hBridge1 : q11EdgeS005G015082P00AtanP6 = N3.frac (14435784175797080300508559391534836720497955640012630639424964564915764109812477451160107460732918297567109397709686044241) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_8cd1bcd11ad70b94
  have hBridge2 : q11EdgeS005G015082P00AtanP5 = N3.frac (92512478661802125210865349996053987153807550365285260446825536373849617887114782536676007687451725049) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_925b04c3453c6876
  have hBridge3 : q11EdgeS005G015082P00AtanDown = N3.frac (-12491656453) (137438953472) := by simp only [q11EdgeS005G015082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-12491656453 : Int) * (-12491656453 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (156041480939776541209 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G015082P00AtanDown * q11EdgeS005G015082P00AtanDown) = N3.frac (156041480939776541209) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G015082P00AtanDown ^ 2) = (q11EdgeS005G015082P00AtanDown * q11EdgeS005G015082P00AtanDown) := pow_two q11EdgeS005G015082P00AtanDown
  have hBridge10 : (q11EdgeS005G015082P00AtanDown ^ 2) = N3.frac (156041480939776541209) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (92512478661802125210865349996053987153807550365285260446825536373849617887114782536676007687451725049 : Int) * (156041480939776541209 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (14435784175797080300508559391534836720497955640012630639424964564915764109812477451160107460732918297567109397709686044241 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G015082P00AtanP5 * (q11EdgeS005G015082P00AtanDown ^ 2)) = N3.frac (14435784175797080300508559391534836720497955640012630639424964564915764109812477451160107460732918297567109397709686044241) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14435784175797080300508559391534836720497955640012630639424964564915764109812477451160107460732918297567109397709686044241 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (14435784175797080300508559391534836720497955640012630639424964564915764109812477451160107460732918297567109397709686044241 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G015082P00AtanP5 * (q11EdgeS005G015082P00AtanDown ^ 2)) = q11EdgeS005G015082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G015082P00AtanDown ^ 2) 5 q11EdgeS005G015082P00AtanP5 q11EdgeS005G015082P00AtanP6 q11EdgeS005G015082P00AtanP5_exact hBridge19
def q11EdgeS005G015082P00AtanSeries : QI := ⟨((-25491364823468640771012666173678394905031668055108814980113726498826789508200352518024087280950592900592818668467092291615447126978295481486559587517 : Rat) / (45045 * 2 ^ 481)), ((-25491364823211606337647564485492227467178853185121915443366763578352388043515280354245937166770220676324517205471597273162024362843708095224334078787 : Rat) / (45045 * 2 ^ 481))⟩
def q11EdgeS005G015082P00AtanShifted : QI := ⟨((10004435825554008452650600972347185015138294253546656087273503672665493636874542226033490850111810720704242456490495047709251764910913586868169881907380843911901651 : Rat) / (4295825958251953125 * 2 ^ 481)), ((2000887165115704233286131013238589361616411272363440521677415237385483079404059858442759263431531244119961876304440657836970812965232394438889645343171784200304137 : Rat) / (859165191650390625 * 2 ^ 481))⟩
def q11EdgeS005G015082P00AtanPositive : QI := ⟨((10004435825554008452650600972347185015138294253546656087273503672665493636874542226033490850111810720704242456490495047709251764910913586868169881907380843911901651 : Rat) / (4295825958251953125 * 2 ^ 481)), ((2000887165115704233286131013238589361616411272363440521677415237385483079404059858442759263431531244119961876304440657836970812965232394438889645343171784200304137 : Rat) / (859165191650390625 * 2 ^ 481))⟩
def q11EdgeS005G015082P00AtanValue : QI := ⟨((205063252437 : Rat) / 549755813888), ((102531626219 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_18790e881d8f6b8f : q11EdgeS005G015082P00AtanSeries.lo = N3.frac (-25491364823468640771012666173678394905031668055108814980113726498826789508200352518024087280950592900592818668467092291615447126978295481486559587517) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G015082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1488aa8a197ffef0 : q11EdgeS005G015082P00AtanSeries.hi = N3.frac (-25491364823211606337647564485492227467178853185121915443366763578352388043515280354245937166770220676324517205471597273162024362843708095224334078787) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G015082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082P00AtanSeries_exact : atser q11EdgeS005G015082P00AtanRatio = q11EdgeS005G015082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G015082P00AtanRatio q11EdgeS005G015082P00AtanDown q11EdgeS005G015082P00AtanUp q11EdgeS005G015082P00AtanH0 q11EdgeS005G015082P00AtanP6 q11EdgeS005G015082P00AtanSeries
    q11EdgeS005G015082P00AtanDown_exact q11EdgeS005G015082P00AtanUp_exact q11EdgeS005G015082P00AtanH0_exact q11EdgeS005G015082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G015082P00AtanDown = N3.frac (-12491656453) (137438953472) := by simp only [q11EdgeS005G015082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G015082P00AtanUp = N3.frac (-99933251623) (1099511627776) := by simp only [q11EdgeS005G015082P00AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G015082P00AtanH0 = N3.frac (8310172241920712181401984219452299484735650013067715524773018267091210396305239920496676045806310269042239498307997) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_db49ddd01a8eec31
  have hBridge7 : q11EdgeS005G015082P00AtanP6 = N3.frac (14435784175797080300508559391534836720497955640012630639424964564915764109812477451160107460732918297567109397709686044241) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_8cd1bcd11ad70b94
  have hInt8 : 0 < (137438953472 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-12491656453 : Int) * 1 < (0 : Int) * 137438953472 := by decide +kernel
  have hBridge11 : q11EdgeS005G015082P00AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-12491656453 : Int) * (8310172241920712181401984219452299484735650013067715524773018267091210396305239920496676045806310269042239498307997 : Int) * (((3465 * 2 ^ 407 : Nat) : Int) : Int) = (-103807816711330341435165802761925484984186657484886862960999154996396795886587037610585510292646919260401657158610573306554641 : Int) * 137438953472 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G015082P00AtanDown * q11EdgeS005G015082P00AtanH0) = N3.frac (-103807816711330341435165802761925484984186657484886862960999154996396795886587037610585510292646919260401657158610573306554641) (((3465 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G015082P00AtanDown) = N3.frac (12491656453) (137438953472) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-12491656453) (137438953472))
  have hInt18 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (12491656453 : Int) * (14435784175797080300508559391534836720497955640012630639424964564915764109812477451160107460732918297567109397709686044241 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (180326856553710884554406925104999896693909644943871522528478374816626342143764834572701148698037802961325956308457143095147131137173 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G015082P00AtanDown) * q11EdgeS005G015082P00AtanP6) = N3.frac (180326856553710884554406925104999896693909644943871522528478374816626342143764834572701148698037802961325956308457143095147131137173) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (180326856553710884554406925104999896693909644943871522528478374816626342143764834572701148698037802961325956308457143095147131137173 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (180326856553710884554406925104999896693909644943871522528478374816626342143764834572701148698037802961325956308457143095147131137173 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G015082P00AtanDown) * q11EdgeS005G015082P00AtanP6) / (13 : Rat)) = N3.frac (180326856553710884554406925104999896693909644943871522528478374816626342143764834572701148698037802961325956308457143095147131137173) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-103807816711330341435165802761925484984186657484886862960999154996396795886587037610585510292646919260401657158610573306554641 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (180326856553710884554406925104999896693909644943871522528478374816626342143764834572701148698037802961325956308457143095147131137173 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (-25491364823468640771012666173678394905031668055108814980113726498826789508200352518024087280950592900592818668467092291615447126978295481486559587517 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G015082P00AtanDown * q11EdgeS005G015082P00AtanH0) - (((-q11EdgeS005G015082P00AtanDown) * q11EdgeS005G015082P00AtanP6) / (13 : Rat))) = N3.frac (-25491364823468640771012666173678394905031668055108814980113726498826789508200352518024087280950592900592818668467092291615447126978295481486559587517) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-103807816711330341435165802761925484984186657484886862960999154996396795886587037610585510292646919260401657158610573306554641 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (180326856553710884554406925104999896693909644943871522528478374816626342143764834572701148698037802961325956308457143095147131137173 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (-25491364823467391105896748957248432865040690405824726186274265469175667153062873297473030990647004081632341266492570302738229518976646111867778978627 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G015082P00AtanDown * q11EdgeS005G015082P00AtanH0) + (((-q11EdgeS005G015082P00AtanDown) * q11EdgeS005G015082P00AtanP6) / (13 : Rat))) = N3.frac (-25491364823467391105896748957248432865040690405824726186274265469175667153062873297473030990647004081632341266492570302738229518976646111867778978627) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-99933251623 : Int) * 137438953472 - (-12491656453 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := by decide +kernel
  have hBridge44 : (q11EdgeS005G015082P00AtanUp - q11EdgeS005G015082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-25491364823467391105896748957248432865040690405824726186274265469175667153062873297473030990647004081632341266492570302738229518976646111867778978627 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 481 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (-25491364823211606337647564485492227467178853185121915443366763578352388043515280354245937166770220676324517205471597273162024362843708095224334078787 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G015082P00AtanDown * q11EdgeS005G015082P00AtanH0) + (((-q11EdgeS005G015082P00AtanDown) * q11EdgeS005G015082P00AtanP6) / (13 : Rat))) + (q11EdgeS005G015082P00AtanUp - q11EdgeS005G015082P00AtanDown)) = N3.frac (-25491364823211606337647564485492227467178853185121915443366763578352388043515280354245937166770220676324517205471597273162024362843708095224334078787) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G015082P00AtanSeries.lo = N3.frac (-25491364823468640771012666173678394905031668055108814980113726498826789508200352518024087280950592900592818668467092291615447126978295481486559587517) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_18790e881d8f6b8f
  have hBridge53 : q11EdgeS005G015082P00AtanSeries.hi = N3.frac (-25491364823211606337647564485492227467178853185121915443366763578352388043515280354245937166770220676324517205471597273162024362843708095224334078787) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_1488aa8a197ffef0
  have hInt54 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-25491364823468640771012666173678394905031668055108814980113726498826789508200352518024087280950592900592818668467092291615447126978295481486559587517 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (-25491364823468640771012666173678394905031668055108814980113726498826789508200352518024087280950592900592818668467092291615447126978295481486559587517 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G015082P00AtanDown * q11EdgeS005G015082P00AtanH0) - (((-q11EdgeS005G015082P00AtanDown) * q11EdgeS005G015082P00AtanP6) / (13 : Rat))) = q11EdgeS005G015082P00AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-25491364823211606337647564485492227467178853185121915443366763578352388043515280354245937166770220676324517205471597273162024362843708095224334078787 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (-25491364823211606337647564485492227467178853185121915443366763578352388043515280354245937166770220676324517205471597273162024362843708095224334078787 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G015082P00AtanDown * q11EdgeS005G015082P00AtanH0) + (((-q11EdgeS005G015082P00AtanDown) * q11EdgeS005G015082P00AtanP6) / (13 : Rat))) + (q11EdgeS005G015082P00AtanUp - q11EdgeS005G015082P00AtanDown)) = q11EdgeS005G015082P00AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_c93a1a6f016dc907 : q11EdgeS005G015082P00AtanShifted.lo = N3.frac (10004435825554008452650600972347185015138294253546656087273503672665493636874542226033490850111810720704242456490495047709251764910913586868169881907380843911901651) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G015082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d0a912b2907a36bb : q11EdgeS005G015082P00AtanShifted.hi = N3.frac (2000887165115704233286131013238589361616411272363440521677415237385483079404059858442759263431531244119961876304440657836970812965232394438889645343171784200304137) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G015082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082P00AtanShifted_exact : atanS q11EdgeS005G015082P00AtanReduced = q11EdgeS005G015082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G015082P00AtanReduced q11EdgeS005G015082P00AtanRatio q11EdgeS005G015082P00AtanIndex q11EdgeS005G015082P00AtanSeries q11EdgeS005G015082P00AtanShifted
    q11EdgeS005G015082P00AtanIndex_exact q11EdgeS005G015082P00AtanRatio_exact q11EdgeS005G015082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G015082P00AtanSeries.lo = N3.frac (-25491364823468640771012666173678394905031668055108814980113726498826789508200352518024087280950592900592818668467092291615447126978295481486559587517) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_18790e881d8f6b8f
  have hBridge9 : q11EdgeS005G015082P00AtanSeries.hi = N3.frac (-25491364823211606337647564485492227467178853185121915443366763578352388043515280354245937166770220676324517205471597273162024362843708095224334078787) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_1488aa8a197ffef0
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((463647609000806116214 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (-25491364823468640771012666173678394905031668055108814980113726498826789508200352518024087280950592900592818668467092291615447126978295481486559587517 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) = (10004435825554008452650600972347185015138294253546656087273503672665493636874542226033490850111810720704242456490495047709251764910913586868169881907380843911901651 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS005G015082P00AtanSeries.lo) = N3.frac (10004435825554008452650600972347185015138294253546656087273503672665493636874542226033490850111810720704242456490495047709251764910913586868169881907380843911901651) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((463647609000806116215 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (-25491364823211606337647564485492227467178853185121915443366763578352388043515280354245937166770220676324517205471597273162024362843708095224334078787 : Int) * 1000000000000000000000) * (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) = (2000887165115704233286131013238589361616411272363440521677415237385483079404059858442759263431531244119961876304440657836970812965232394438889645343171784200304137 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS005G015082P00AtanSeries.hi) = N3.frac (2000887165115704233286131013238589361616411272363440521677415237385483079404059858442759263431531244119961876304440657836970812965232394438889645343171784200304137) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G015082P00AtanShifted.lo = N3.frac (10004435825554008452650600972347185015138294253546656087273503672665493636874542226033490850111810720704242456490495047709251764910913586868169881907380843911901651) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_c93a1a6f016dc907
  have hBridge21 : q11EdgeS005G015082P00AtanShifted.hi = N3.frac (2000887165115704233286131013238589361616411272363440521677415237385483079404059858442759263431531244119961876304440657836970812965232394438889645343171784200304137) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_d0a912b2907a36bb
  have hInt22 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (10004435825554008452650600972347185015138294253546656087273503672665493636874542226033490850111810720704242456490495047709251764910913586868169881907380843911901651 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (10004435825554008452650600972347185015138294253546656087273503672665493636874542226033490850111810720704242456490495047709251764910913586868169881907380843911901651 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS005G015082P00AtanSeries.lo) = q11EdgeS005G015082P00AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt27 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt28 : (2000887165115704233286131013238589361616411272363440521677415237385483079404059858442759263431531244119961876304440657836970812965232394438889645343171784200304137 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) = (2000887165115704233286131013238589361616411272363440521677415237385483079404059858442759263431531244119961876304440657836970812965232394438889645343171784200304137 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS005G015082P00AtanSeries.hi) = q11EdgeS005G015082P00AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G015082P00AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_52512d570104eb35 : q11EdgeS005G015082P00AtanPositive.lo = N3.frac (10004435825554008452650600972347185015138294253546656087273503672665493636874542226033490850111810720704242456490495047709251764910913586868169881907380843911901651) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G015082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0c8d8b02707942be : q11EdgeS005G015082P00AtanPositive.hi = N3.frac (2000887165115704233286131013238589361616411272363440521677415237385483079404059858442759263431531244119961876304440657836970812965232394438889645343171784200304137) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G015082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082P00AtanPositive_exact : atanP q11EdgeS005G015082P00AtanMagnitude = q11EdgeS005G015082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G015082P00AtanMagnitude q11EdgeS005G015082P00AtanReduced q11EdgeS005G015082P00AtanShifted q11EdgeS005G015082P00AtanPositive
    q11EdgeS005G015082P00AtanReduced_exact q11EdgeS005G015082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G015082P00AtanMagnitude = N3.frac (163272509467386279) (417227179750000000) := by simp only [q11EdgeS005G015082P00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (417227179750000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (163272509467386279 : Int) * 1 ≤ (1 : Int) * 417227179750000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G015082P00AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G015082P00AtanShifted.lo = N3.frac (10004435825554008452650600972347185015138294253546656087273503672665493636874542226033490850111810720704242456490495047709251764910913586868169881907380843911901651) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_c93a1a6f016dc907
  have hBridge10 : q11EdgeS005G015082P00AtanShifted.hi = N3.frac (2000887165115704233286131013238589361616411272363440521677415237385483079404059858442759263431531244119961876304440657836970812965232394438889645343171784200304137) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_d0a912b2907a36bb
  have hBridge11 : q11EdgeS005G015082P00AtanPositive.lo = N3.frac (10004435825554008452650600972347185015138294253546656087273503672665493636874542226033490850111810720704242456490495047709251764910913586868169881907380843911901651) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_52512d570104eb35
  have hBridge12 : q11EdgeS005G015082P00AtanPositive.hi = N3.frac (2000887165115704233286131013238589361616411272363440521677415237385483079404059858442759263431531244119961876304440657836970812965232394438889645343171784200304137) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_0c8d8b02707942be
  have hInt13 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt14 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt15 : (10004435825554008452650600972347185015138294253546656087273503672665493636874542226033490850111810720704242456490495047709251764910913586868169881907380843911901651 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (10004435825554008452650600972347185015138294253546656087273503672665493636874542226033490850111810720704242456490495047709251764910913586868169881907380843911901651 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G015082P00AtanShifted.lo = q11EdgeS005G015082P00AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt19 : (2000887165115704233286131013238589361616411272363440521677415237385483079404059858442759263431531244119961876304440657836970812965232394438889645343171784200304137 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) = (2000887165115704233286131013238589361616411272363440521677415237385483079404059858442759263431531244119961876304440657836970812965232394438889645343171784200304137 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G015082P00AtanShifted.hi = q11EdgeS005G015082P00AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G015082P00AtanValue_exact : atanI q11EdgeS005G015082P00AtanArgument = q11EdgeS005G015082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G015082P00AtanArgument q11EdgeS005G015082P00AtanMagnitude q11EdgeS005G015082P00AtanPositive q11EdgeS005G015082P00AtanValue
    q11EdgeS005G015082P00AtanMagnitude_exact q11EdgeS005G015082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G015082P00AtanArgument = N3.frac (163272509467386279) (417227179750000000) := by simp only [q11EdgeS005G015082P00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (417227179750000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 417227179750000000 ≤ (163272509467386279 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G015082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G015082P00AtanPositive.lo = N3.frac (10004435825554008452650600972347185015138294253546656087273503672665493636874542226033490850111810720704242456490495047709251764910913586868169881907380843911901651) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_52512d570104eb35
  have hBridge10 : q11EdgeS005G015082P00AtanPositive.hi = N3.frac (2000887165115704233286131013238589361616411272363440521677415237385483079404059858442759263431531244119961876304440657836970812965232394438889645343171784200304137) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_0c8d8b02707942be
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (410126504874 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) ≤ (10004435825554008452650600972347185015138294253546656087273503672665493636874542226033490850111810720704242456490495047709251764910913586868169881907380843911901651 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 12277144115643910022373223345222739088244670546965249513820718880406838443615732529553541701739347953500629792292005381360941086390794400472787358335563830631858176 rfl
  have hInt13 : (10004435825554008452650600972347185015138294253546656087273503672665493636874542226033490850111810720704242456490495047709251764910913586868169881907380843911901651 : Int) * 1099511627776 < ((410126504874 : Int)+1) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 14543832799521775643250259781614643465322377208532420753370352676890843360113580816988661898666344307412151753797884398364220287600893528989996641664436169368141823 rfl
  have hBridge14 : (rdn q11EdgeS005G015082P00AtanPositive.lo) = N3.frac (410126504874) 1099511627776 := root129_rdn_cert (410126504874 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((410126504876 : Int)-1) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) < (2000887165115704233286131013238589361616411272363440521677415237385483079404059858442759263431531244119961876304440657836970812965232394438889645343171784200304137 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2481636205998537424487190611345900604907156083637129313873643406985110299129648393500169941942576688109667448991215314291975741170216447887746572870600107136909311 rfl
  have hInt17 : (2000887165115704233286131013238589361616411272363440521677415237385483079404059858442759263431531244119961876304440657836970812965232394438889645343171784200304137 : Int) * 1099511627776 ≤ (410126504876 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2882559177034599708637506014021575905806253467462404739564570904474426061616214275808270778138561764072888860226762641653056533628121138004810227129399892863090688 rfl
  have hBridge18 : (rup q11EdgeS005G015082P00AtanPositive.hi) = N3.frac (410126504876) 1099511627776 := root129_rup_cert (410126504876 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G015082P00AtanValue.lo = N3.frac (205063252437) (549755813888) := by simp only [q11EdgeS005G015082P00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G015082P00AtanValue.hi = N3.frac (102531626219) (274877906944) := by simp only [q11EdgeS005G015082P00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (410126504874 : Int) * 549755813888 = (205063252437 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G015082P00AtanPositive.lo) = q11EdgeS005G015082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (410126504876 : Int) * 274877906944 = (102531626219 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G015082P00AtanPositive.hi) = q11EdgeS005G015082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G015082P00 : EV := ⟨⟨((41586863941 : Rat) / 1099511627776), ((41586863949 : Rat) / 1099511627776)⟩, ⟨((301903886733 : Rat) / 2199023255552), ((37737985845 : Rat) / 274877906944)⟩, ⟨((205063252437 : Rat) / 549755813888), ((102531626219 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS005G015082P00AtU_exact : edge q11EdgeS005G015082P00U q11EdgeS005G015082Y = q11EdgeS005G015082P00 := by
  refine q11Edge082_exact q11EdgeS005G015082P00U q11EdgeS005G015082Y q11EdgeS005G015082P00LogArgument q11EdgeS005G015082P00AtanArgument q11EdgeS005G015082P00LogValue q11EdgeS005G015082P00AtanValue q11EdgeS005G015082P00
    q11EdgeS005G015082P00LogArgument_exact q11EdgeS005G015082P00AtanArgument_exact q11EdgeS005G015082P00LogValue_exact q11EdgeS005G015082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G015082P00U = N3.frac (163272509467386279) (390560945858605000) := by simp only [q11EdgeS005G015082P00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G015082Y = N3.frac (83445435950000) (78112189171721) := by simp only [q11EdgeS005G015082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt17 : 0 < (390560945858605000 : Int) := by decide +kernel
  have hInt18 : (0 : Int) * 390560945858605000 ≤ (163272509467386279 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G015082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (78112189171721 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 78112189171721 ≤ (83445435950000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G015082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G015082P00LogValue.lo = N3.frac (301903886733) (1099511627776) := by simp only [q11EdgeS005G015082P00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G015082P00LogValue.hi = N3.frac (37737985845) (137438953472) := by simp only [q11EdgeS005G015082P00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (301903886733 : Int) * (2199023255552 : Int) = (301903886733 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082P00LogValue.lo) = N3.frac (301903886733) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (37737985845 : Int) * (274877906944 : Int) = (37737985845 : Int) * 2 * 137438953472 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082P00LogValue.hi) = N3.frac (37737985845) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G015082P00AtanValue.lo = N3.frac (205063252437) (549755813888) := by simp only [q11EdgeS005G015082P00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G015082P00AtanValue.hi = N3.frac (102531626219) (274877906944) := by simp only [q11EdgeS005G015082P00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((301903886733 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1897119368819 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082P00LogValue.lo) - (1 : Rat)) = N3.frac (-1897119368819) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (390560945858605000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (858852602653457978973224960000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (163272509467386279 : Int) * (-1897119368819 : Int) * (858852602653457978973224960000 : Int) = (-309747440106262059482141034501 : Int) * 390560945858605000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G015082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082P00LogValue.lo) - (1 : Rat))) = N3.frac (-309747440106262059482141034501) (858852602653457978973224960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (78112189171721 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (2683914383292056184291328 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (83445435950000 : Int) * (205063252437 : Int) * (2683914383292056184291328 : Int) = (1069474531058147806884375 : Int) * 78112189171721 * 549755813888 := by decide +kernel
  have hBridge52 : (q11EdgeS005G015082Y * q11EdgeS005G015082P00AtanValue.lo) = N3.frac (1069474531058147806884375) (2683914383292056184291328) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (858852602653457978973224960000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2683914383292056184291328 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (858852602653457978973224960000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-309747440106262059482141034501 : Int) * 2683914383292056184291328 + (1069474531058147806884375 : Int) * 858852602653457978973224960000) * (858852602653457978973224960000 : Int) = (32484409832345238720858965499 : Int) * 858852602653457978973224960000 * 2683914383292056184291328 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G015082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G015082Y * q11EdgeS005G015082P00AtanValue.lo)) = N3.frac (32484409832345238720858965499) (858852602653457978973224960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((37737985845 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-237139921099 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082P00LogValue.hi) - (1 : Rat)) = N3.frac (-237139921099) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (390560945858605000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (107356575331682247371653120000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (163272509467386279 : Int) * (-237139921099 : Int) * (107356575331682247371653120000 : Int) = (-38718430012731712715815200621 : Int) * 390560945858605000 * 274877906944 := by decide +kernel
  have hBridge67 : (q11EdgeS005G015082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082P00LogValue.hi) - (1 : Rat))) = N3.frac (-38718430012731712715815200621) (107356575331682247371653120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (78112189171721 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (1341957191646028092145664 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (83445435950000 : Int) * (102531626219 : Int) * (1341957191646028092145664 : Int) = (534737265531681573315625 : Int) * 78112189171721 * 274877906944 := by decide +kernel
  have hBridge72 : (q11EdgeS005G015082Y * q11EdgeS005G015082P00AtanValue.hi) = N3.frac (534737265531681573315625) (1341957191646028092145664) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (107356575331682247371653120000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1341957191646028092145664 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (107356575331682247371653120000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-38718430012731712715815200621 : Int) * 1341957191646028092145664 + (534737265531681573315625 : Int) * 107356575331682247371653120000) * (107356575331682247371653120000 : Int) = (4060551229802813149434799379 : Int) * 107356575331682247371653120000 * 1341957191646028092145664 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G015082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G015082Y * q11EdgeS005G015082P00AtanValue.hi)) = N3.frac (4060551229802813149434799379) (107356575331682247371653120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (858852602653457978973224960000 : Nat) := by decide +kernel
  have hInt79 : (41586863941 : Int) * 858852602653457978973224960000 ≤ (32484409832345238720858965499 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (32484409832345238720858965499 : Int) * 1099511627776 < ((41586863941 : Int)+1) * 858852602653457978973224960000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G015082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G015082Y * q11EdgeS005G015082P00AtanValue.lo))) = N3.frac (41586863941) 1099511627776 := root129_rdn_cert (41586863941 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (107356575331682247371653120000 : Nat) := by decide +kernel
  have hInt83 : ((41586863949 : Int)-1) * 107356575331682247371653120000 < (4060551229802813149434799379 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (4060551229802813149434799379 : Int) * 1099511627776 ≤ (41586863949 : Int) * 107356575331682247371653120000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G015082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G015082Y * q11EdgeS005G015082P00AtanValue.hi))) = N3.frac (41586863949) 1099511627776 := root129_rup_cert (41586863949 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G015082P00.g.lo = N3.frac (41586863941) (1099511627776) := by simp only [q11EdgeS005G015082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (41586863941 : Int) * 1099511627776 = (41586863941 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G015082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G015082Y * q11EdgeS005G015082P00AtanValue.lo))) = q11EdgeS005G015082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G015082P00.g.hi = N3.frac (41586863949) (1099511627776) := by simp only [q11EdgeS005G015082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (41586863949 : Int) * 1099511627776 = (41586863949 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G015082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G015082Y * q11EdgeS005G015082P00AtanValue.hi))) = q11EdgeS005G015082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G015082P00.l.lo = N3.frac (301903886733) (2199023255552) := by simp only [q11EdgeS005G015082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (301903886733 : Int) * 2199023255552 = (301903886733 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082P00LogValue.lo) = q11EdgeS005G015082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G015082P00.l.hi = N3.frac (37737985845) (274877906944) := by simp only [q11EdgeS005G015082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (37737985845 : Int) * 274877906944 = (37737985845 : Int) * 274877906944 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082P00LogValue.hi) = q11EdgeS005G015082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G015082P00.a.lo = N3.frac (205063252437) (549755813888) := by simp only [q11EdgeS005G015082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (205063252437 : Int) * 549755813888 = (205063252437 : Int) * 549755813888 := by decide +kernel
  have hBridge110 : q11EdgeS005G015082P00AtanValue.lo = q11EdgeS005G015082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G015082P00.a.hi = N3.frac (102531626219) (274877906944) := by simp only [q11EdgeS005G015082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (102531626219 : Int) * 274877906944 = (102531626219 : Int) * 274877906944 := by decide +kernel
  have hBridge115 : q11EdgeS005G015082P00AtanValue.hi = q11EdgeS005G015082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G015082P00_exact : edge (q11EdgeS005G015082X - pinnedEdge 0) q11EdgeS005G015082Y = q11EdgeS005G015082P00 := by
  rw [q11EdgeS005G015082P00U_exact]
  exact q11EdgeS005G015082P00AtU_exact

end Li2Lean.P0.Q11Data
end
