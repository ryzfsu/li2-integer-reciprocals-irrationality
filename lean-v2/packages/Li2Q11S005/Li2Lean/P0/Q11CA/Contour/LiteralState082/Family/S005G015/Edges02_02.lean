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

def q11EdgeS005G015082P02U : Rat := ((65632273002735029 : Rat) / 390560945858605000)
def q11EdgeS005G015082P02LogArgument : Rat := ((178386114781644351402489314383630841 : Rat) / 152537852429968186100652546025000000)
def q11EdgeS005G015082P02AtanArgument : Rat := ((65632273002735029 : Rat) / 417227179750000000)
theorem q11EdgeS005G015082P02U_exact : q11EdgeS005G015082X - pinnedEdge 2 = q11EdgeS005G015082P02U := by
  have hBridge1 : q11EdgeS005G015082X = N3.frac (260912745932037529) (390560945858605000) := by simp only [q11EdgeS005G015082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (390560945858605000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (390560945858605000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((260912745932037529 : Int) * 32 - (16 : Int) * 390560945858605000) * (390560945858605000 : Int) = (65632273002735029 : Int) * 390560945858605000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G015082X - pinnedEdge 2) = N3.frac (65632273002735029) (390560945858605000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G015082P02U = N3.frac (65632273002735029) (390560945858605000) := by simp only [q11EdgeS005G015082P02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (390560945858605000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (390560945858605000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (65632273002735029 : Int) * 390560945858605000 = (65632273002735029 : Int) * 390560945858605000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G015082X - pinnedEdge 2) = q11EdgeS005G015082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G015082P02LogArgument_exact : q11EdgeS005G015082P02U ^ 2 + q11EdgeS005G015082Y ^ 2 = q11EdgeS005G015082P02LogArgument := by
  have hBridge1 : q11EdgeS005G015082P02U = N3.frac (65632273002735029) (390560945858605000) := by simp only [q11EdgeS005G015082P02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (390560945858605000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (390560945858605000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (152537852429968186100652546025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (65632273002735029 : Int) * (65632273002735029 : Int) * (152537852429968186100652546025000000 : Int) = (4307595259505541339989314383630841 : Int) * 390560945858605000 * 390560945858605000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G015082P02U * q11EdgeS005G015082P02U) = N3.frac (4307595259505541339989314383630841) (152537852429968186100652546025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082P02U ^ 2) = (q11EdgeS005G015082P02U * q11EdgeS005G015082P02U) := pow_two q11EdgeS005G015082P02U
  have hBridge8 : (q11EdgeS005G015082P02U ^ 2) = N3.frac (4307595259505541339989314383630841) (152537852429968186100652546025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((4307595259505541339989314383630841 : Int) * 6101514097198727444026101841 + (6963140780885552402500000000 : Int) * 152537852429968186100652546025000000) * (152537852429968186100652546025000000 : Int) = (178386114781644351402489314383630841 : Int) * 152537852429968186100652546025000000 * 6101514097198727444026101841 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G015082P02U ^ 2) + (q11EdgeS005G015082Y ^ 2)) = N3.frac (178386114781644351402489314383630841) (152537852429968186100652546025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G015082P02LogArgument = N3.frac (178386114781644351402489314383630841) (152537852429968186100652546025000000) := by simp only [q11EdgeS005G015082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (152537852429968186100652546025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (152537852429968186100652546025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (178386114781644351402489314383630841 : Int) * 152537852429968186100652546025000000 = (178386114781644351402489314383630841 : Int) * 152537852429968186100652546025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G015082P02U ^ 2) + (q11EdgeS005G015082Y ^ 2)) = q11EdgeS005G015082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G015082P02AtanArgument_exact : q11EdgeS005G015082P02U / q11EdgeS005G015082Y = q11EdgeS005G015082P02AtanArgument := by
  have hBridge1 : q11EdgeS005G015082P02U = N3.frac (65632273002735029) (390560945858605000) := by simp only [q11EdgeS005G015082P02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G015082Y = N3.frac (83445435950000) (78112189171721) := by simp only [q11EdgeS005G015082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (390560945858605000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (78112189171721 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (417227179750000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (83445435950000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (65632273002735029 : Int) * 78112189171721 * (417227179750000000 : Int) = (65632273002735029 : Int) * 390560945858605000 * (83445435950000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G015082P02U / q11EdgeS005G015082Y) = N3.frac (65632273002735029) (417227179750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G015082P02AtanArgument = N3.frac (65632273002735029) (417227179750000000) := by simp only [q11EdgeS005G015082P02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (417227179750000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (417227179750000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (65632273002735029 : Int) * 417227179750000000 = (65632273002735029 : Int) * 417227179750000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G015082P02U / q11EdgeS005G015082Y) = q11EdgeS005G015082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G015082P02LogK : Int := 0
def q11EdgeS005G015082P02LogDown : Rat := ((1285829086431 : Rat) / 1099511627776)
def q11EdgeS005G015082P02LogUp : Rat := ((40182158951 : Rat) / 34359738368)
def q11EdgeS005G015082P02LogY : Rat := ((186317458655 : Rat) / 2385340714207)
theorem q11EdgeS005G015082P02LogK_exact : logRed q11EdgeS005G015082P02LogArgument = q11EdgeS005G015082P02LogK := by
  have hBridge1 : q11EdgeS005G015082P02LogArgument = N3.frac (178386114781644351402489314383630841) (152537852429968186100652546025000000) := by simp only [q11EdgeS005G015082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (152537852429968186100652546025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-13827896307425326965422876351269239 : Int) * 178386114781644351402489314383630841 + (16171098901615530819443172883193503 : Int) * 152537852429968186100652546025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G015082P02LogArgument.num = (178386114781644351402489314383630841 : Int) ∧ q11EdgeS005G015082P02LogArgument.den = (152537852429968186100652546025000000 : Nat) := N3.canonical hInt2 (-13827896307425326965422876351269239) (16171098901615530819443172883193503) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 117 ≤ 178386114781644351402489314383630841 := by decide +kernel
  have hInt6 : (178386114781644351402489314383630841 : Nat) < 2 ^ (117 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 178386114781644351402489314383630841 = 117 := N3.log2 hInt5 hInt6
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
  have hInt21 : (178386114781644351402489314383630841 : Int) * 1 * (305075704859936372201305092050000000 : Int) = (178386114781644351402489314383630841 : Int) * 152537852429968186100652546025000000 * (2 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G015082P02LogArgument / pow2z (1 : Int)) = N3.frac (178386114781644351402489314383630841) (305075704859936372201305092050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (178386114781644351402489314383630841 : Int) * 3 ≤ (4 : Int) * 305075704859936372201305092050000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G015082P02LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (305075704859936372201305092050000000 : Int) := by decide +kernel
  have hInt44 : 0 < (3 : Int) := by decide +kernel
  have hInt45 : (178386114781644351402489314383630841 : Int) * 3 < (2 : Int) * 305075704859936372201305092050000000 := by decide +kernel
  have hBridge46 : (q11EdgeS005G015082P02LogArgument / pow2z (1 : Int)) < ((2 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge38] using N3.lt hInt43 hInt44 hInt45
  have hInt47 : (117 : Int) - 116 = 1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G015082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G015082P02LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 178386114781644351402489314383630841 : Int) - (Nat.log2 152537852429968186100652546025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_lower q11EdgeS005G015082P02LogArgument 1 he hBridge42 hBridge46
theorem q11EdgeS005G015082P02LogDown_exact : rdn (q11EdgeS005G015082P02LogArgument / pow2z q11EdgeS005G015082P02LogK) = q11EdgeS005G015082P02LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G015082P02LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G015082P02LogK]
  have hBridge8 : pow2z q11EdgeS005G015082P02LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G015082P02LogArgument = N3.frac (178386114781644351402489314383630841) (152537852429968186100652546025000000) := by simp only [q11EdgeS005G015082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (152537852429968186100652546025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (152537852429968186100652546025000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (178386114781644351402489314383630841 : Int) * 1 * (152537852429968186100652546025000000 : Int) = (178386114781644351402489314383630841 : Int) * 152537852429968186100652546025000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G015082P02LogArgument / pow2z q11EdgeS005G015082P02LogK) = N3.frac (178386114781644351402489314383630841) (152537852429968186100652546025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (152537852429968186100652546025000000 : Nat) := by decide +kernel
  have hInt17 : (1285829086431 : Int) * 152537852429968186100652546025000000 ≤ (178386114781644351402489314383630841 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (178386114781644351402489314383630841 : Int) * 1099511627776 < ((1285829086431 : Int)+1) * 152537852429968186100652546025000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G015082P02LogArgument / pow2z q11EdgeS005G015082P02LogK)) = N3.frac (1285829086431) 1099511627776 := root129_rdn_cert (1285829086431 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G015082P02LogDown = N3.frac (1285829086431) (1099511627776) := by simp only [q11EdgeS005G015082P02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1285829086431 : Int) * 1099511627776 = (1285829086431 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G015082P02LogArgument / pow2z q11EdgeS005G015082P02LogK)) = q11EdgeS005G015082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G015082P02LogUp_exact : rup (q11EdgeS005G015082P02LogArgument / pow2z q11EdgeS005G015082P02LogK) = q11EdgeS005G015082P02LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G015082P02LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G015082P02LogK]
  have hBridge8 : pow2z q11EdgeS005G015082P02LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G015082P02LogArgument = N3.frac (178386114781644351402489314383630841) (152537852429968186100652546025000000) := by simp only [q11EdgeS005G015082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (152537852429968186100652546025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (152537852429968186100652546025000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (178386114781644351402489314383630841 : Int) * 1 * (152537852429968186100652546025000000 : Int) = (178386114781644351402489314383630841 : Int) * 152537852429968186100652546025000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G015082P02LogArgument / pow2z q11EdgeS005G015082P02LogK) = N3.frac (178386114781644351402489314383630841) (152537852429968186100652546025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (152537852429968186100652546025000000 : Nat) := by decide +kernel
  have hInt17 : ((1285829086432 : Int)-1) * 152537852429968186100652546025000000 < (178386114781644351402489314383630841 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (178386114781644351402489314383630841 : Int) * 1099511627776 ≤ (1285829086432 : Int) * 152537852429968186100652546025000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G015082P02LogArgument / pow2z q11EdgeS005G015082P02LogK)) = N3.frac (1285829086432) 1099511627776 := root129_rup_cert (1285829086432 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G015082P02LogUp = N3.frac (40182158951) (34359738368) := by simp only [q11EdgeS005G015082P02LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1285829086432 : Int) * 34359738368 = (40182158951 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G015082P02LogArgument / pow2z q11EdgeS005G015082P02LogK)) = q11EdgeS005G015082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G015082P02LogY_exact : logCoordinate q11EdgeS005G015082P02LogDown = q11EdgeS005G015082P02LogY := by
  have hBridge1 : q11EdgeS005G015082P02LogDown = N3.frac (1285829086431) (1099511627776) := by simp only [q11EdgeS005G015082P02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1285829086431 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (186317458655 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G015082P02LogDown - (1 : Rat)) = N3.frac (186317458655) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((1285829086431 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2385340714207 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G015082P02LogDown + (1 : Rat)) = N3.frac (2385340714207) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2385340714207 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2385340714207 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (186317458655 : Int) * 1099511627776 * (2385340714207 : Int) = (186317458655 : Int) * 1099511627776 * (2385340714207 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G015082P02LogDown - (1 : Rat)) / (q11EdgeS005G015082P02LogDown + (1 : Rat))) = N3.frac (186317458655) (2385340714207) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G015082P02LogDown = ((q11EdgeS005G015082P02LogDown - (1 : Rat)) / (q11EdgeS005G015082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G015082P02LogDown = N3.frac (186317458655) (2385340714207) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G015082P02LogY = N3.frac (186317458655) (2385340714207) := by simp only [q11EdgeS005G015082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2385340714207 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2385340714207 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (186317458655 : Int) * 2385340714207 = (186317458655 : Int) * 2385340714207 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G015082P02LogDown = q11EdgeS005G015082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G015082P02LogH0 : Rat := ((4141169524353135595331636018542084849372616635029622891778113346128549485187894153837158742425601707349885521455050798810398332 : Rat) / 4132733918447892056964130530518412136996234390049601220566549855223609738966451949960143061944384631828728358916211757466189557)
def q11EdgeS005G015082P02LogH1 : Rat := ((243001625361788847987540060075744430720308851672485967988209952304336705254452035381626772201100699591 : Rat) / 726334382092366306575541090588417813451690749111220062365034245230200663676048703279225150532376813493)
def q11EdgeS005G015082P02LogH2 : Rat := ((128213351063610080143360048646392644256323552204499944086965386656417848020832 : Rat) / 638271958732384309670228126214793007455478729396241971113381966797102646579785)
def q11EdgeS005G015082P02LogH3 : Rat := ((3220350123043502224911336510241399693707639728165999 : Rat) / 22435456910658402065866740631881250883171124349047093)
def q11EdgeS005G015082P02LogH4 : Rat := ((62900781309986088077708564 : Rat) / 563295181962502524312246051)
def q11EdgeS005G015082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G015082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G015082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G015082P02LogP1 : Rat := ((34714195399657634409025 : Rat) / 5689850322853560851638849)
def q11EdgeS005G015082P02LogP2 : Rat := ((1205075362245611267953431961167883661001450625 : Rat) / 32374396696476770657816364548169193193609126044801)
def q11EdgeS005G015082P02LogP3 : Rat := ((41833221596307356009612564295734129800307020938913316796439591890625 : Rat) / 184205471495637607408435245660834922786573947877703310566632602250246074049)
def q11EdgeS005G015082P02LogP4 : Rat := ((1452206628691391219340846934439207244980926704844768870973513260108101243471478354312890625 : Rat) / 1048101561460846041234547028266115170925960676928167478160222576089755647440185719017640909859129601)
def q11EdgeS005G015082P02LogP5 : Rat := ((50412184669071015505392679137909074812697262636421036680904588845735521297982964943881872847746871761111337890625 : Rat) / 5963541007861316099515339870877939591625157849999424560702092143179812033140623304415790854176601200330055351971445537469249)
def q11EdgeS005G015082P02LogP6 : Rat := ((1750018429125756171334063884295132017588702382281774438255206271165343291001282636075531731686144530945852440742879655905303261962890625 : Rat) / 33931655728930159081624445477467791124705032492244716574150487171802784909057595248516721981468817941295272146933763753510376599962188572937591254401)
theorem q11EdgeS005G015082P02LogH6_exact : hsum (q11EdgeS005G015082P02LogY ^ 2) 6 0 = q11EdgeS005G015082P02LogH6 := by
  have hBridge1 : q11EdgeS005G015082P02LogY = N3.frac (186317458655) (2385340714207) := by simp only [q11EdgeS005G015082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2385340714207 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2385340714207 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5689850322853560851638849 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (186317458655 : Int) * (186317458655 : Int) * (5689850322853560851638849 : Int) = (34714195399657634409025 : Int) * 2385340714207 * 2385340714207 := by decide +kernel
  have hBridge6 : (q11EdgeS005G015082P02LogY * q11EdgeS005G015082P02LogY) = N3.frac (34714195399657634409025) (5689850322853560851638849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082P02LogY ^ 2) = (q11EdgeS005G015082P02LogY * q11EdgeS005G015082P02LogY) := pow_two q11EdgeS005G015082P02LogY
  have hBridge8 : (q11EdgeS005G015082P02LogY ^ 2) = N3.frac (34714195399657634409025) (5689850322853560851638849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G015082P02LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G015082P02LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G015082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G015082P02LogH5_exact : hsum (q11EdgeS005G015082P02LogY ^ 2) 5 1 = q11EdgeS005G015082P02LogH5 := by
  have hBridge1 : q11EdgeS005G015082P02LogY = N3.frac (186317458655) (2385340714207) := by simp only [q11EdgeS005G015082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2385340714207 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2385340714207 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5689850322853560851638849 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (186317458655 : Int) * (186317458655 : Int) * (5689850322853560851638849 : Int) = (34714195399657634409025 : Int) * 2385340714207 * 2385340714207 := by decide +kernel
  have hBridge6 : (q11EdgeS005G015082P02LogY * q11EdgeS005G015082P02LogY) = N3.frac (34714195399657634409025) (5689850322853560851638849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082P02LogY ^ 2) = (q11EdgeS005G015082P02LogY * q11EdgeS005G015082P02LogY) := pow_two q11EdgeS005G015082P02LogY
  have hBridge8 : (q11EdgeS005G015082P02LogY ^ 2) = N3.frac (34714195399657634409025) (5689850322853560851638849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G015082P02LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G015082P02LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G015082P02LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G015082P02LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5689850322853560851638849 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (34714195399657634409025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5689850322853560851638849 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G015082P02LogY ^ 2) * q11EdgeS005G015082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G015082P02LogY ^ 2) * q11EdgeS005G015082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G015082P02LogY ^ 2) * q11EdgeS005G015082P02LogH6)) = q11EdgeS005G015082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G015082P02LogY ^ 2) 5 0 q11EdgeS005G015082P02LogH6 q11EdgeS005G015082P02LogH5 q11EdgeS005G015082P02LogH6_exact hBridge32
theorem q11EdgeS005G015082P02LogH4_exact : hsum (q11EdgeS005G015082P02LogY ^ 2) 4 2 = q11EdgeS005G015082P02LogH4 := by
  have hBridge1 : q11EdgeS005G015082P02LogY = N3.frac (186317458655) (2385340714207) := by simp only [q11EdgeS005G015082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2385340714207 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2385340714207 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5689850322853560851638849 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (186317458655 : Int) * (186317458655 : Int) * (5689850322853560851638849 : Int) = (34714195399657634409025 : Int) * 2385340714207 * 2385340714207 := by decide +kernel
  have hBridge6 : (q11EdgeS005G015082P02LogY * q11EdgeS005G015082P02LogY) = N3.frac (34714195399657634409025) (5689850322853560851638849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082P02LogY ^ 2) = (q11EdgeS005G015082P02LogY * q11EdgeS005G015082P02LogY) := pow_two q11EdgeS005G015082P02LogY
  have hBridge8 : (q11EdgeS005G015082P02LogY ^ 2) = N3.frac (34714195399657634409025) (5689850322853560851638849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G015082P02LogH4 = N3.frac (62900781309986088077708564) (563295181962502524312246051) := by simp only [q11EdgeS005G015082P02LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G015082P02LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G015082P02LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5689850322853560851638849 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (62588353551389169368027339 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (34714195399657634409025 : Int) * (1 : Int) * (62588353551389169368027339 : Int) = (34714195399657634409025 : Int) * 5689850322853560851638849 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G015082P02LogY ^ 2) * q11EdgeS005G015082P02LogH5) = N3.frac (34714195399657634409025) (62588353551389169368027339) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (62588353551389169368027339 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (563295181962502524312246051 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 62588353551389169368027339 + (34714195399657634409025 : Int) * 9) * (563295181962502524312246051 : Int) = (62900781309986088077708564 : Int) * 9 * 62588353551389169368027339 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G015082P02LogY ^ 2) * q11EdgeS005G015082P02LogH5)) = N3.frac (62900781309986088077708564) (563295181962502524312246051) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (563295181962502524312246051 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (563295181962502524312246051 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (62900781309986088077708564 : Int) * 563295181962502524312246051 = (62900781309986088077708564 : Int) * 563295181962502524312246051 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G015082P02LogY ^ 2) * q11EdgeS005G015082P02LogH5)) = q11EdgeS005G015082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G015082P02LogY ^ 2) 4 1 q11EdgeS005G015082P02LogH5 q11EdgeS005G015082P02LogH4 q11EdgeS005G015082P02LogH5_exact hBridge32
theorem q11EdgeS005G015082P02LogH3_exact : hsum (q11EdgeS005G015082P02LogY ^ 2) 3 3 = q11EdgeS005G015082P02LogH3 := by
  have hBridge1 : q11EdgeS005G015082P02LogY = N3.frac (186317458655) (2385340714207) := by simp only [q11EdgeS005G015082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2385340714207 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2385340714207 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5689850322853560851638849 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (186317458655 : Int) * (186317458655 : Int) * (5689850322853560851638849 : Int) = (34714195399657634409025 : Int) * 2385340714207 * 2385340714207 := by decide +kernel
  have hBridge6 : (q11EdgeS005G015082P02LogY * q11EdgeS005G015082P02LogY) = N3.frac (34714195399657634409025) (5689850322853560851638849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082P02LogY ^ 2) = (q11EdgeS005G015082P02LogY * q11EdgeS005G015082P02LogY) := pow_two q11EdgeS005G015082P02LogY
  have hBridge8 : (q11EdgeS005G015082P02LogY ^ 2) = N3.frac (34714195399657634409025) (5689850322853560851638849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G015082P02LogH3 = N3.frac (3220350123043502224911336510241399693707639728165999) (22435456910658402065866740631881250883171124349047093) := by simp only [q11EdgeS005G015082P02LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G015082P02LogH4 = N3.frac (62900781309986088077708564) (563295181962502524312246051) := by simp only [q11EdgeS005G015082P02LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5689850322853560851638849 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (563295181962502524312246051 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3205065272951200295123820090268750126167303478435299 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (34714195399657634409025 : Int) * (62900781309986088077708564 : Int) * (3205065272951200295123820090268750126167303478435299 : Int) = (2183550013185989969645202853235652505762321390100 : Int) * 5689850322853560851638849 * 563295181962502524312246051 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G015082P02LogY ^ 2) * q11EdgeS005G015082P02LogH4) = N3.frac (2183550013185989969645202853235652505762321390100) (3205065272951200295123820090268750126167303478435299) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (3205065272951200295123820090268750126167303478435299 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (22435456910658402065866740631881250883171124349047093 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 3205065272951200295123820090268750126167303478435299 + (2183550013185989969645202853235652505762321390100 : Int) * 7) * (22435456910658402065866740631881250883171124349047093 : Int) = (3220350123043502224911336510241399693707639728165999 : Int) * 7 * 3205065272951200295123820090268750126167303478435299 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G015082P02LogY ^ 2) * q11EdgeS005G015082P02LogH4)) = N3.frac (3220350123043502224911336510241399693707639728165999) (22435456910658402065866740631881250883171124349047093) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (22435456910658402065866740631881250883171124349047093 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (22435456910658402065866740631881250883171124349047093 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (3220350123043502224911336510241399693707639728165999 : Int) * 22435456910658402065866740631881250883171124349047093 = (3220350123043502224911336510241399693707639728165999 : Int) * 22435456910658402065866740631881250883171124349047093 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G015082P02LogY ^ 2) * q11EdgeS005G015082P02LogH4)) = q11EdgeS005G015082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G015082P02LogY ^ 2) 3 2 q11EdgeS005G015082P02LogH4 q11EdgeS005G015082P02LogH3 q11EdgeS005G015082P02LogH4_exact hBridge32
theorem q11EdgeS005G015082P02LogH2_exact : hsum (q11EdgeS005G015082P02LogY ^ 2) 2 4 = q11EdgeS005G015082P02LogH2 := by
  have hBridge1 : q11EdgeS005G015082P02LogY = N3.frac (186317458655) (2385340714207) := by simp only [q11EdgeS005G015082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2385340714207 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2385340714207 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5689850322853560851638849 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (186317458655 : Int) * (186317458655 : Int) * (5689850322853560851638849 : Int) = (34714195399657634409025 : Int) * 2385340714207 * 2385340714207 := by decide +kernel
  have hBridge6 : (q11EdgeS005G015082P02LogY * q11EdgeS005G015082P02LogY) = N3.frac (34714195399657634409025) (5689850322853560851638849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082P02LogY ^ 2) = (q11EdgeS005G015082P02LogY * q11EdgeS005G015082P02LogY) := pow_two q11EdgeS005G015082P02LogY
  have hBridge8 : (q11EdgeS005G015082P02LogY ^ 2) = N3.frac (34714195399657634409025) (5689850322853560851638849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G015082P02LogH2 = N3.frac (128213351063610080143360048646392644256323552204499944086965386656417848020832) (638271958732384309670228126214793007455478729396241971113381966797102646579785) := by simp only [q11EdgeS005G015082P02LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G015082P02LogH3 = N3.frac (3220350123043502224911336510241399693707639728165999) (22435456910658402065866740631881250883171124349047093) := by simp only [q11EdgeS005G015082P02LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5689850322853560851638849 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (22435456910658402065866740631881250883171124349047093 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (127654391746476861934045625242958601491095745879248394222676393359420529315957 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (34714195399657634409025 : Int) * (3220350123043502224911336510241399693707639728165999 : Int) * (127654391746476861934045625242958601491095745879248394222676393359420529315957 : Int) = (111791863426643641862884680686808553045561265050309972857798659399463740975 : Int) * 5689850322853560851638849 * 22435456910658402065866740631881250883171124349047093 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G015082P02LogY ^ 2) * q11EdgeS005G015082P02LogH3) = N3.frac (111791863426643641862884680686808553045561265050309972857798659399463740975) (127654391746476861934045625242958601491095745879248394222676393359420529315957) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (127654391746476861934045625242958601491095745879248394222676393359420529315957 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (638271958732384309670228126214793007455478729396241971113381966797102646579785 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 127654391746476861934045625242958601491095745879248394222676393359420529315957 + (111791863426643641862884680686808553045561265050309972857798659399463740975 : Int) * 5) * (638271958732384309670228126214793007455478729396241971113381966797102646579785 : Int) = (128213351063610080143360048646392644256323552204499944086965386656417848020832 : Int) * 5 * 127654391746476861934045625242958601491095745879248394222676393359420529315957 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G015082P02LogY ^ 2) * q11EdgeS005G015082P02LogH3)) = N3.frac (128213351063610080143360048646392644256323552204499944086965386656417848020832) (638271958732384309670228126214793007455478729396241971113381966797102646579785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (638271958732384309670228126214793007455478729396241971113381966797102646579785 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (638271958732384309670228126214793007455478729396241971113381966797102646579785 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (128213351063610080143360048646392644256323552204499944086965386656417848020832 : Int) * 638271958732384309670228126214793007455478729396241971113381966797102646579785 = (128213351063610080143360048646392644256323552204499944086965386656417848020832 : Int) * 638271958732384309670228126214793007455478729396241971113381966797102646579785 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G015082P02LogY ^ 2) * q11EdgeS005G015082P02LogH3)) = q11EdgeS005G015082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G015082P02LogY ^ 2) 2 3 q11EdgeS005G015082P02LogH3 q11EdgeS005G015082P02LogH2 q11EdgeS005G015082P02LogH3_exact hBridge32
theorem q11EdgeS005G015082P02LogH1_exact : hsum (q11EdgeS005G015082P02LogY ^ 2) 1 5 = q11EdgeS005G015082P02LogH1 := by
  have hBridge1 : q11EdgeS005G015082P02LogY = N3.frac (186317458655) (2385340714207) := by simp only [q11EdgeS005G015082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2385340714207 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2385340714207 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5689850322853560851638849 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (186317458655 : Int) * (186317458655 : Int) * (5689850322853560851638849 : Int) = (34714195399657634409025 : Int) * 2385340714207 * 2385340714207 := by decide +kernel
  have hBridge6 : (q11EdgeS005G015082P02LogY * q11EdgeS005G015082P02LogY) = N3.frac (34714195399657634409025) (5689850322853560851638849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082P02LogY ^ 2) = (q11EdgeS005G015082P02LogY * q11EdgeS005G015082P02LogY) := pow_two q11EdgeS005G015082P02LogY
  have hBridge8 : (q11EdgeS005G015082P02LogY ^ 2) = N3.frac (34714195399657634409025) (5689850322853560851638849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G015082P02LogH1 = N3.frac (243001625361788847987540060075744430720308851672485967988209952304336705254452035381626772201100699591) (726334382092366306575541090588417813451690749111220062365034245230200663676048703279225150532376813493) := by simp only [q11EdgeS005G015082P02LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G015082P02LogH2 = N3.frac (128213351063610080143360048646392644256323552204499944086965386656417848020832) (638271958732384309670228126214793007455478729396241971113381966797102646579785) := by simp only [q11EdgeS005G015082P02LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5689850322853560851638849 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (638271958732384309670228126214793007455478729396241971113381966797102646579785 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (726334382092366306575541090588417813451690749111220062365034245230200663676048703279225150532376813493 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (34714195399657634409025 : Int) * (128213351063610080143360048646392644256323552204499944086965386656417848020832 : Int) * (726334382092366306575541090588417813451690749111220062365034245230200663676048703279225150532376813493 : Int) = (890164664333412462359696546271826236411935302079280533198537227603150695769134288551722023641761760 : Int) * 5689850322853560851638849 * 638271958732384309670228126214793007455478729396241971113381966797102646579785 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G015082P02LogY ^ 2) * q11EdgeS005G015082P02LogH2) = N3.frac (890164664333412462359696546271826236411935302079280533198537227603150695769134288551722023641761760) (726334382092366306575541090588417813451690749111220062365034245230200663676048703279225150532376813493) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (726334382092366306575541090588417813451690749111220062365034245230200663676048703279225150532376813493 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (726334382092366306575541090588417813451690749111220062365034245230200663676048703279225150532376813493 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 726334382092366306575541090588417813451690749111220062365034245230200663676048703279225150532376813493 + (890164664333412462359696546271826236411935302079280533198537227603150695769134288551722023641761760 : Int) * 3) * (726334382092366306575541090588417813451690749111220062365034245230200663676048703279225150532376813493 : Int) = (243001625361788847987540060075744430720308851672485967988209952304336705254452035381626772201100699591 : Int) * 3 * 726334382092366306575541090588417813451690749111220062365034245230200663676048703279225150532376813493 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G015082P02LogY ^ 2) * q11EdgeS005G015082P02LogH2)) = N3.frac (243001625361788847987540060075744430720308851672485967988209952304336705254452035381626772201100699591) (726334382092366306575541090588417813451690749111220062365034245230200663676048703279225150532376813493) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (726334382092366306575541090588417813451690749111220062365034245230200663676048703279225150532376813493 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (726334382092366306575541090588417813451690749111220062365034245230200663676048703279225150532376813493 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (243001625361788847987540060075744430720308851672485967988209952304336705254452035381626772201100699591 : Int) * 726334382092366306575541090588417813451690749111220062365034245230200663676048703279225150532376813493 = (243001625361788847987540060075744430720308851672485967988209952304336705254452035381626772201100699591 : Int) * 726334382092366306575541090588417813451690749111220062365034245230200663676048703279225150532376813493 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G015082P02LogY ^ 2) * q11EdgeS005G015082P02LogH2)) = q11EdgeS005G015082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G015082P02LogY ^ 2) 1 4 q11EdgeS005G015082P02LogH2 q11EdgeS005G015082P02LogH1 q11EdgeS005G015082P02LogH2_exact hBridge32
theorem q11EdgeS005G015082P02LogH0_exact : hsum (q11EdgeS005G015082P02LogY ^ 2) 0 6 = q11EdgeS005G015082P02LogH0 := by
  have hBridge1 : q11EdgeS005G015082P02LogY = N3.frac (186317458655) (2385340714207) := by simp only [q11EdgeS005G015082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2385340714207 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2385340714207 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5689850322853560851638849 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (186317458655 : Int) * (186317458655 : Int) * (5689850322853560851638849 : Int) = (34714195399657634409025 : Int) * 2385340714207 * 2385340714207 := by decide +kernel
  have hBridge6 : (q11EdgeS005G015082P02LogY * q11EdgeS005G015082P02LogY) = N3.frac (34714195399657634409025) (5689850322853560851638849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082P02LogY ^ 2) = (q11EdgeS005G015082P02LogY * q11EdgeS005G015082P02LogY) := pow_two q11EdgeS005G015082P02LogY
  have hBridge8 : (q11EdgeS005G015082P02LogY ^ 2) = N3.frac (34714195399657634409025) (5689850322853560851638849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G015082P02LogH0 = N3.frac (4141169524353135595331636018542084849372616635029622891778113346128549485187894153837158742425601707349885521455050798810398332) (4132733918447892056964130530518412136996234390049601220566549855223609738966451949960143061944384631828728358916211757466189557) := by simp only [q11EdgeS005G015082P02LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G015082P02LogH1 = N3.frac (243001625361788847987540060075744430720308851672485967988209952304336705254452035381626772201100699591) (726334382092366306575541090588417813451690749111220062365034245230200663676048703279225150532376813493) := by simp only [q11EdgeS005G015082P02LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5689850322853560851638849 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (726334382092366306575541090588417813451690749111220062365034245230200663676048703279225150532376813493 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (4132733918447892056964130530518412136996234390049601220566549855223609738966451949960143061944384631828728358916211757466189557 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (34714195399657634409025 : Int) * (243001625361788847987540060075744430720308851672485967988209952304336705254452035381626772201100699591 : Int) * (4132733918447892056964130530518412136996234390049601220566549855223609738966451949960143061944384631828728358916211757466189557 : Int) = (8435605905243538367505488023672712376382244980021671211563490904939746221442203877015680481217075521157162538839041344208775 : Int) * 5689850322853560851638849 * 726334382092366306575541090588417813451690749111220062365034245230200663676048703279225150532376813493 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G015082P02LogY ^ 2) * q11EdgeS005G015082P02LogH1) = N3.frac (8435605905243538367505488023672712376382244980021671211563490904939746221442203877015680481217075521157162538839041344208775) (4132733918447892056964130530518412136996234390049601220566549855223609738966451949960143061944384631828728358916211757466189557) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (4132733918447892056964130530518412136996234390049601220566549855223609738966451949960143061944384631828728358916211757466189557 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (4132733918447892056964130530518412136996234390049601220566549855223609738966451949960143061944384631828728358916211757466189557 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 4132733918447892056964130530518412136996234390049601220566549855223609738966451949960143061944384631828728358916211757466189557 + (8435605905243538367505488023672712376382244980021671211563490904939746221442203877015680481217075521157162538839041344208775 : Int) * 1) * (4132733918447892056964130530518412136996234390049601220566549855223609738966451949960143061944384631828728358916211757466189557 : Int) = (4141169524353135595331636018542084849372616635029622891778113346128549485187894153837158742425601707349885521455050798810398332 : Int) * 1 * 4132733918447892056964130530518412136996234390049601220566549855223609738966451949960143061944384631828728358916211757466189557 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G015082P02LogY ^ 2) * q11EdgeS005G015082P02LogH1)) = N3.frac (4141169524353135595331636018542084849372616635029622891778113346128549485187894153837158742425601707349885521455050798810398332) (4132733918447892056964130530518412136996234390049601220566549855223609738966451949960143061944384631828728358916211757466189557) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4132733918447892056964130530518412136996234390049601220566549855223609738966451949960143061944384631828728358916211757466189557 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (4132733918447892056964130530518412136996234390049601220566549855223609738966451949960143061944384631828728358916211757466189557 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (4141169524353135595331636018542084849372616635029622891778113346128549485187894153837158742425601707349885521455050798810398332 : Int) * 4132733918447892056964130530518412136996234390049601220566549855223609738966451949960143061944384631828728358916211757466189557 = (4141169524353135595331636018542084849372616635029622891778113346128549485187894153837158742425601707349885521455050798810398332 : Int) * 4132733918447892056964130530518412136996234390049601220566549855223609738966451949960143061944384631828728358916211757466189557 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G015082P02LogY ^ 2) * q11EdgeS005G015082P02LogH1)) = q11EdgeS005G015082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G015082P02LogY ^ 2) 0 5 q11EdgeS005G015082P02LogH1 q11EdgeS005G015082P02LogH0 q11EdgeS005G015082P02LogH1_exact hBridge32
theorem q11EdgeS005G015082P02LogP0_exact : (q11EdgeS005G015082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G015082P02LogP0 := by
  have hBridge1 : q11EdgeS005G015082P02LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G015082P02LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G015082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G015082P02LogP1_exact : (q11EdgeS005G015082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G015082P02LogP1 := by
  have hBridge1 : q11EdgeS005G015082P02LogP1 = N3.frac (34714195399657634409025) (5689850322853560851638849) := by simp only [q11EdgeS005G015082P02LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G015082P02LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G015082P02LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G015082P02LogY = N3.frac (186317458655) (2385340714207) := by simp only [q11EdgeS005G015082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2385340714207 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2385340714207 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5689850322853560851638849 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (186317458655 : Int) * (186317458655 : Int) * (5689850322853560851638849 : Int) = (34714195399657634409025 : Int) * 2385340714207 * 2385340714207 := by decide +kernel
  have hBridge8 : (q11EdgeS005G015082P02LogY * q11EdgeS005G015082P02LogY) = N3.frac (34714195399657634409025) (5689850322853560851638849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G015082P02LogY ^ 2) = (q11EdgeS005G015082P02LogY * q11EdgeS005G015082P02LogY) := pow_two q11EdgeS005G015082P02LogY
  have hBridge10 : (q11EdgeS005G015082P02LogY ^ 2) = N3.frac (34714195399657634409025) (5689850322853560851638849) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5689850322853560851638849 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (5689850322853560851638849 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (34714195399657634409025 : Int) * (5689850322853560851638849 : Int) = (34714195399657634409025 : Int) * 1 * 5689850322853560851638849 := by decide +kernel
  have hBridge15 : (q11EdgeS005G015082P02LogP0 * (q11EdgeS005G015082P02LogY ^ 2)) = N3.frac (34714195399657634409025) (5689850322853560851638849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5689850322853560851638849 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (5689850322853560851638849 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (34714195399657634409025 : Int) * 5689850322853560851638849 = (34714195399657634409025 : Int) * 5689850322853560851638849 := by decide +kernel
  have hBridge19 : (q11EdgeS005G015082P02LogP0 * (q11EdgeS005G015082P02LogY ^ 2)) = q11EdgeS005G015082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G015082P02LogY ^ 2) 0 q11EdgeS005G015082P02LogP0 q11EdgeS005G015082P02LogP1 q11EdgeS005G015082P02LogP0_exact hBridge19
theorem q11EdgeS005G015082P02LogP2_exact : (q11EdgeS005G015082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G015082P02LogP2 := by
  have hBridge1 : q11EdgeS005G015082P02LogP2 = N3.frac (1205075362245611267953431961167883661001450625) (32374396696476770657816364548169193193609126044801) := by simp only [q11EdgeS005G015082P02LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G015082P02LogP1 = N3.frac (34714195399657634409025) (5689850322853560851638849) := by simp only [q11EdgeS005G015082P02LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G015082P02LogY = N3.frac (186317458655) (2385340714207) := by simp only [q11EdgeS005G015082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2385340714207 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2385340714207 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5689850322853560851638849 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (186317458655 : Int) * (186317458655 : Int) * (5689850322853560851638849 : Int) = (34714195399657634409025 : Int) * 2385340714207 * 2385340714207 := by decide +kernel
  have hBridge8 : (q11EdgeS005G015082P02LogY * q11EdgeS005G015082P02LogY) = N3.frac (34714195399657634409025) (5689850322853560851638849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G015082P02LogY ^ 2) = (q11EdgeS005G015082P02LogY * q11EdgeS005G015082P02LogY) := pow_two q11EdgeS005G015082P02LogY
  have hBridge10 : (q11EdgeS005G015082P02LogY ^ 2) = N3.frac (34714195399657634409025) (5689850322853560851638849) := hBridge9.trans hBridge8
  have hInt11 : (5689850322853560851638849 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5689850322853560851638849 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (32374396696476770657816364548169193193609126044801 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (34714195399657634409025 : Int) * (34714195399657634409025 : Int) * (32374396696476770657816364548169193193609126044801 : Int) = (1205075362245611267953431961167883661001450625 : Int) * 5689850322853560851638849 * 5689850322853560851638849 := by decide +kernel
  have hBridge15 : (q11EdgeS005G015082P02LogP1 * (q11EdgeS005G015082P02LogY ^ 2)) = N3.frac (1205075362245611267953431961167883661001450625) (32374396696476770657816364548169193193609126044801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (32374396696476770657816364548169193193609126044801 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (32374396696476770657816364548169193193609126044801 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1205075362245611267953431961167883661001450625 : Int) * 32374396696476770657816364548169193193609126044801 = (1205075362245611267953431961167883661001450625 : Int) * 32374396696476770657816364548169193193609126044801 := by decide +kernel
  have hBridge19 : (q11EdgeS005G015082P02LogP1 * (q11EdgeS005G015082P02LogY ^ 2)) = q11EdgeS005G015082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G015082P02LogY ^ 2) 1 q11EdgeS005G015082P02LogP1 q11EdgeS005G015082P02LogP2 q11EdgeS005G015082P02LogP1_exact hBridge19
theorem q11EdgeS005G015082P02LogP3_exact : (q11EdgeS005G015082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G015082P02LogP3 := by
  have hBridge1 : q11EdgeS005G015082P02LogP3 = N3.frac (41833221596307356009612564295734129800307020938913316796439591890625) (184205471495637607408435245660834922786573947877703310566632602250246074049) := by simp only [q11EdgeS005G015082P02LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G015082P02LogP2 = N3.frac (1205075362245611267953431961167883661001450625) (32374396696476770657816364548169193193609126044801) := by simp only [q11EdgeS005G015082P02LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G015082P02LogY = N3.frac (186317458655) (2385340714207) := by simp only [q11EdgeS005G015082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2385340714207 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2385340714207 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5689850322853560851638849 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (186317458655 : Int) * (186317458655 : Int) * (5689850322853560851638849 : Int) = (34714195399657634409025 : Int) * 2385340714207 * 2385340714207 := by decide +kernel
  have hBridge8 : (q11EdgeS005G015082P02LogY * q11EdgeS005G015082P02LogY) = N3.frac (34714195399657634409025) (5689850322853560851638849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G015082P02LogY ^ 2) = (q11EdgeS005G015082P02LogY * q11EdgeS005G015082P02LogY) := pow_two q11EdgeS005G015082P02LogY
  have hBridge10 : (q11EdgeS005G015082P02LogY ^ 2) = N3.frac (34714195399657634409025) (5689850322853560851638849) := hBridge9.trans hBridge8
  have hInt11 : (32374396696476770657816364548169193193609126044801 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5689850322853560851638849 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (184205471495637607408435245660834922786573947877703310566632602250246074049 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1205075362245611267953431961167883661001450625 : Int) * (34714195399657634409025 : Int) * (184205471495637607408435245660834922786573947877703310566632602250246074049 : Int) = (41833221596307356009612564295734129800307020938913316796439591890625 : Int) * 32374396696476770657816364548169193193609126044801 * 5689850322853560851638849 := by decide +kernel
  have hBridge15 : (q11EdgeS005G015082P02LogP2 * (q11EdgeS005G015082P02LogY ^ 2)) = N3.frac (41833221596307356009612564295734129800307020938913316796439591890625) (184205471495637607408435245660834922786573947877703310566632602250246074049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (184205471495637607408435245660834922786573947877703310566632602250246074049 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (184205471495637607408435245660834922786573947877703310566632602250246074049 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (41833221596307356009612564295734129800307020938913316796439591890625 : Int) * 184205471495637607408435245660834922786573947877703310566632602250246074049 = (41833221596307356009612564295734129800307020938913316796439591890625 : Int) * 184205471495637607408435245660834922786573947877703310566632602250246074049 := by decide +kernel
  have hBridge19 : (q11EdgeS005G015082P02LogP2 * (q11EdgeS005G015082P02LogY ^ 2)) = q11EdgeS005G015082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G015082P02LogY ^ 2) 2 q11EdgeS005G015082P02LogP2 q11EdgeS005G015082P02LogP3 q11EdgeS005G015082P02LogP2_exact hBridge19
theorem q11EdgeS005G015082P02LogP4_exact : (q11EdgeS005G015082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G015082P02LogP4 := by
  have hBridge1 : q11EdgeS005G015082P02LogP4 = N3.frac (1452206628691391219340846934439207244980926704844768870973513260108101243471478354312890625) (1048101561460846041234547028266115170925960676928167478160222576089755647440185719017640909859129601) := by simp only [q11EdgeS005G015082P02LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G015082P02LogP3 = N3.frac (41833221596307356009612564295734129800307020938913316796439591890625) (184205471495637607408435245660834922786573947877703310566632602250246074049) := by simp only [q11EdgeS005G015082P02LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G015082P02LogY = N3.frac (186317458655) (2385340714207) := by simp only [q11EdgeS005G015082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2385340714207 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2385340714207 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5689850322853560851638849 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (186317458655 : Int) * (186317458655 : Int) * (5689850322853560851638849 : Int) = (34714195399657634409025 : Int) * 2385340714207 * 2385340714207 := by decide +kernel
  have hBridge8 : (q11EdgeS005G015082P02LogY * q11EdgeS005G015082P02LogY) = N3.frac (34714195399657634409025) (5689850322853560851638849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G015082P02LogY ^ 2) = (q11EdgeS005G015082P02LogY * q11EdgeS005G015082P02LogY) := pow_two q11EdgeS005G015082P02LogY
  have hBridge10 : (q11EdgeS005G015082P02LogY ^ 2) = N3.frac (34714195399657634409025) (5689850322853560851638849) := hBridge9.trans hBridge8
  have hInt11 : (184205471495637607408435245660834922786573947877703310566632602250246074049 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5689850322853560851638849 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1048101561460846041234547028266115170925960676928167478160222576089755647440185719017640909859129601 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (41833221596307356009612564295734129800307020938913316796439591890625 : Int) * (34714195399657634409025 : Int) * (1048101561460846041234547028266115170925960676928167478160222576089755647440185719017640909859129601 : Int) = (1452206628691391219340846934439207244980926704844768870973513260108101243471478354312890625 : Int) * 184205471495637607408435245660834922786573947877703310566632602250246074049 * 5689850322853560851638849 := by decide +kernel
  have hBridge15 : (q11EdgeS005G015082P02LogP3 * (q11EdgeS005G015082P02LogY ^ 2)) = N3.frac (1452206628691391219340846934439207244980926704844768870973513260108101243471478354312890625) (1048101561460846041234547028266115170925960676928167478160222576089755647440185719017640909859129601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1048101561460846041234547028266115170925960676928167478160222576089755647440185719017640909859129601 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1048101561460846041234547028266115170925960676928167478160222576089755647440185719017640909859129601 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1452206628691391219340846934439207244980926704844768870973513260108101243471478354312890625 : Int) * 1048101561460846041234547028266115170925960676928167478160222576089755647440185719017640909859129601 = (1452206628691391219340846934439207244980926704844768870973513260108101243471478354312890625 : Int) * 1048101561460846041234547028266115170925960676928167478160222576089755647440185719017640909859129601 := by decide +kernel
  have hBridge19 : (q11EdgeS005G015082P02LogP3 * (q11EdgeS005G015082P02LogY ^ 2)) = q11EdgeS005G015082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G015082P02LogY ^ 2) 3 q11EdgeS005G015082P02LogP3 q11EdgeS005G015082P02LogP4 q11EdgeS005G015082P02LogP3_exact hBridge19
theorem q11EdgeS005G015082P02LogP5_exact : (q11EdgeS005G015082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G015082P02LogP5 := by
  have hBridge1 : q11EdgeS005G015082P02LogP5 = N3.frac (50412184669071015505392679137909074812697262636421036680904588845735521297982964943881872847746871761111337890625) (5963541007861316099515339870877939591625157849999424560702092143179812033140623304415790854176601200330055351971445537469249) := by simp only [q11EdgeS005G015082P02LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G015082P02LogP4 = N3.frac (1452206628691391219340846934439207244980926704844768870973513260108101243471478354312890625) (1048101561460846041234547028266115170925960676928167478160222576089755647440185719017640909859129601) := by simp only [q11EdgeS005G015082P02LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G015082P02LogY = N3.frac (186317458655) (2385340714207) := by simp only [q11EdgeS005G015082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2385340714207 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2385340714207 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5689850322853560851638849 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (186317458655 : Int) * (186317458655 : Int) * (5689850322853560851638849 : Int) = (34714195399657634409025 : Int) * 2385340714207 * 2385340714207 := by decide +kernel
  have hBridge8 : (q11EdgeS005G015082P02LogY * q11EdgeS005G015082P02LogY) = N3.frac (34714195399657634409025) (5689850322853560851638849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G015082P02LogY ^ 2) = (q11EdgeS005G015082P02LogY * q11EdgeS005G015082P02LogY) := pow_two q11EdgeS005G015082P02LogY
  have hBridge10 : (q11EdgeS005G015082P02LogY ^ 2) = N3.frac (34714195399657634409025) (5689850322853560851638849) := hBridge9.trans hBridge8
  have hInt11 : (1048101561460846041234547028266115170925960676928167478160222576089755647440185719017640909859129601 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5689850322853560851638849 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (5963541007861316099515339870877939591625157849999424560702092143179812033140623304415790854176601200330055351971445537469249 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1452206628691391219340846934439207244980926704844768870973513260108101243471478354312890625 : Int) * (34714195399657634409025 : Int) * (5963541007861316099515339870877939591625157849999424560702092143179812033140623304415790854176601200330055351971445537469249 : Int) = (50412184669071015505392679137909074812697262636421036680904588845735521297982964943881872847746871761111337890625 : Int) * 1048101561460846041234547028266115170925960676928167478160222576089755647440185719017640909859129601 * 5689850322853560851638849 := by decide +kernel
  have hBridge15 : (q11EdgeS005G015082P02LogP4 * (q11EdgeS005G015082P02LogY ^ 2)) = N3.frac (50412184669071015505392679137909074812697262636421036680904588845735521297982964943881872847746871761111337890625) (5963541007861316099515339870877939591625157849999424560702092143179812033140623304415790854176601200330055351971445537469249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5963541007861316099515339870877939591625157849999424560702092143179812033140623304415790854176601200330055351971445537469249 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (5963541007861316099515339870877939591625157849999424560702092143179812033140623304415790854176601200330055351971445537469249 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (50412184669071015505392679137909074812697262636421036680904588845735521297982964943881872847746871761111337890625 : Int) * 5963541007861316099515339870877939591625157849999424560702092143179812033140623304415790854176601200330055351971445537469249 = (50412184669071015505392679137909074812697262636421036680904588845735521297982964943881872847746871761111337890625 : Int) * 5963541007861316099515339870877939591625157849999424560702092143179812033140623304415790854176601200330055351971445537469249 := by decide +kernel
  have hBridge19 : (q11EdgeS005G015082P02LogP4 * (q11EdgeS005G015082P02LogY ^ 2)) = q11EdgeS005G015082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G015082P02LogY ^ 2) 4 q11EdgeS005G015082P02LogP4 q11EdgeS005G015082P02LogP5 q11EdgeS005G015082P02LogP4_exact hBridge19
theorem q11EdgeS005G015082P02LogP6_exact : (q11EdgeS005G015082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G015082P02LogP6 := by
  have hBridge1 : q11EdgeS005G015082P02LogP6 = N3.frac (1750018429125756171334063884295132017588702382281774438255206271165343291001282636075531731686144530945852440742879655905303261962890625) (33931655728930159081624445477467791124705032492244716574150487171802784909057595248516721981468817941295272146933763753510376599962188572937591254401) := by simp only [q11EdgeS005G015082P02LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G015082P02LogP5 = N3.frac (50412184669071015505392679137909074812697262636421036680904588845735521297982964943881872847746871761111337890625) (5963541007861316099515339870877939591625157849999424560702092143179812033140623304415790854176601200330055351971445537469249) := by simp only [q11EdgeS005G015082P02LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G015082P02LogY = N3.frac (186317458655) (2385340714207) := by simp only [q11EdgeS005G015082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2385340714207 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2385340714207 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5689850322853560851638849 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (186317458655 : Int) * (186317458655 : Int) * (5689850322853560851638849 : Int) = (34714195399657634409025 : Int) * 2385340714207 * 2385340714207 := by decide +kernel
  have hBridge8 : (q11EdgeS005G015082P02LogY * q11EdgeS005G015082P02LogY) = N3.frac (34714195399657634409025) (5689850322853560851638849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G015082P02LogY ^ 2) = (q11EdgeS005G015082P02LogY * q11EdgeS005G015082P02LogY) := pow_two q11EdgeS005G015082P02LogY
  have hBridge10 : (q11EdgeS005G015082P02LogY ^ 2) = N3.frac (34714195399657634409025) (5689850322853560851638849) := hBridge9.trans hBridge8
  have hInt11 : (5963541007861316099515339870877939591625157849999424560702092143179812033140623304415790854176601200330055351971445537469249 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5689850322853560851638849 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (33931655728930159081624445477467791124705032492244716574150487171802784909057595248516721981468817941295272146933763753510376599962188572937591254401 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (50412184669071015505392679137909074812697262636421036680904588845735521297982964943881872847746871761111337890625 : Int) * (34714195399657634409025 : Int) * (33931655728930159081624445477467791124705032492244716574150487171802784909057595248516721981468817941295272146933763753510376599962188572937591254401 : Int) = (1750018429125756171334063884295132017588702382281774438255206271165343291001282636075531731686144530945852440742879655905303261962890625 : Int) * 5963541007861316099515339870877939591625157849999424560702092143179812033140623304415790854176601200330055351971445537469249 * 5689850322853560851638849 := by decide +kernel
  have hBridge15 : (q11EdgeS005G015082P02LogP5 * (q11EdgeS005G015082P02LogY ^ 2)) = N3.frac (1750018429125756171334063884295132017588702382281774438255206271165343291001282636075531731686144530945852440742879655905303261962890625) (33931655728930159081624445477467791124705032492244716574150487171802784909057595248516721981468817941295272146933763753510376599962188572937591254401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (33931655728930159081624445477467791124705032492244716574150487171802784909057595248516721981468817941295272146933763753510376599962188572937591254401 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (33931655728930159081624445477467791124705032492244716574150487171802784909057595248516721981468817941295272146933763753510376599962188572937591254401 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1750018429125756171334063884295132017588702382281774438255206271165343291001282636075531731686144530945852440742879655905303261962890625 : Int) * 33931655728930159081624445477467791124705032492244716574150487171802784909057595248516721981468817941295272146933763753510376599962188572937591254401 = (1750018429125756171334063884295132017588702382281774438255206271165343291001282636075531731686144530945852440742879655905303261962890625 : Int) * 33931655728930159081624445477467791124705032492244716574150487171802784909057595248516721981468817941295272146933763753510376599962188572937591254401 := by decide +kernel
  have hBridge19 : (q11EdgeS005G015082P02LogP5 * (q11EdgeS005G015082P02LogY ^ 2)) = q11EdgeS005G015082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G015082P02LogY ^ 2) 5 q11EdgeS005G015082P02LogP5 q11EdgeS005G015082P02LogP6 q11EdgeS005G015082P02LogP5_exact hBridge19
def q11EdgeS005G015082P02LogPositive : QI := ⟨((172114919379 : Rat) / 1099511627776), ((172114919381 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G015082P02LogPositive_exact : logPos q11EdgeS005G015082P02LogArgument q11EdgeS005G015082P02LogK = q11EdgeS005G015082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G015082P02LogArgument q11EdgeS005G015082P02LogK q11EdgeS005G015082P02LogDown q11EdgeS005G015082P02LogUp q11EdgeS005G015082P02LogY q11EdgeS005G015082P02LogH0 q11EdgeS005G015082P02LogP6 q11EdgeS005G015082P02LogPositive
    q11EdgeS005G015082P02LogDown_exact q11EdgeS005G015082P02LogUp_exact q11EdgeS005G015082P02LogY_exact q11EdgeS005G015082P02LogH0_exact q11EdgeS005G015082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G015082P02LogDown = N3.frac (1285829086431) (1099511627776) := by simp only [q11EdgeS005G015082P02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G015082P02LogUp = N3.frac (40182158951) (34359738368) := by simp only [q11EdgeS005G015082P02LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G015082P02LogY = N3.frac (186317458655) (2385340714207) := by simp only [q11EdgeS005G015082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G015082P02LogH0 = N3.frac (4141169524353135595331636018542084849372616635029622891778113346128549485187894153837158742425601707349885521455050798810398332) (4132733918447892056964130530518412136996234390049601220566549855223609738966451949960143061944384631828728358916211757466189557) := by simp only [q11EdgeS005G015082P02LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G015082P02LogP6 = N3.frac (1750018429125756171334063884295132017588702382281774438255206271165343291001282636075531731686144530945852440742879655905303261962890625) (33931655728930159081624445477467791124705032492244716574150487171802784909057595248516721981468817941295272146933763753510376599962188572937591254401) := by simp only [q11EdgeS005G015082P02LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (1285829086431 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G015082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (2385340714207 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 2385340714207 ≤ (186317458655 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G015082P02LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2385340714207 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (4132733918447892056964130530518412136996234390049601220566549855223609738966451949960143061944384631828728358916211757466189557 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (9857978476657988532072461447847563016826174867630490789621752968832957704434877332330675476562314279799453648157791590025251262549224936299 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (186317458655 : Int) * (4141169524353135595331636018542084849372616635029622891778113346128549485187894153837158742425601707349885521455050798810398332 : Int) * (9857978476657988532072461447847563016826174867630490789621752968832957704434877332330675476562314279799453648157791590025251262549224936299 : Int) = (771572181637011356902810904898223707300484402586296987839110172801209723021617003914071033594553840522659705262684542648281114406490963460 : Int) * 2385340714207 * 4132733918447892056964130530518412136996234390049601220566549855223609738966451949960143061944384631828728358916211757466189557 := by decide +kernel
  have hBridge21 : (q11EdgeS005G015082P02LogY * q11EdgeS005G015082P02LogH0) = N3.frac (771572181637011356902810904898223707300484402586296987839110172801209723021617003914071033594553840522659705262684542648281114406490963460) (9857978476657988532072461447847563016826174867630490789621752968832957704434877332330675476562314279799453648157791590025251262549224936299) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (9857978476657988532072461447847563016826174867630490789621752968832957704434877332330675476562314279799453648157791590025251262549224936299 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (9857978476657988532072461447847563016826174867630490789621752968832957704434877332330675476562314279799453648157791590025251262549224936299 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (771572181637011356902810904898223707300484402586296987839110172801209723021617003914071033594553840522659705262684542648281114406490963460 : Int) * (9857978476657988532072461447847563016826174867630490789621752968832957704434877332330675476562314279799453648157791590025251262549224936299 : Int) = (1543144363274022713805621809796447414600968805172593975678220345602419446043234007828142067189107681045319410525369085296562228812981926920 : Int) * 1 * 9857978476657988532072461447847563016826174867630490789621752968832957704434877332330675476562314279799453648157791590025251262549224936299 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G015082P02LogY * q11EdgeS005G015082P02LogH0)) = N3.frac (1543144363274022713805621809796447414600968805172593975678220345602419446043234007828142067189107681045319410525369085296562228812981926920) (9857978476657988532072461447847563016826174867630490789621752968832957704434877332330675476562314279799453648157791590025251262549224936299) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2385340714207 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (33931655728930159081624445477467791124705032492244716574150487171802784909057595248516721981468817941295272146933763753510376599962188572937591254401 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (80938559910672308855784181984973352007242598007258153421606413344685046466723045793394807268659286406989319861639418276921050822339347219765768034811118371975007 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (186317458655 : Int) * (1750018429125756171334063884295132017588702382281774438255206271165343291001282636075531731686144530945852440742879655905303261962890625 : Int) * (80938559910672308855784181984973352007242598007258153421606413344685046466723045793394807268659286406989319861639418276921050822339347219765768034811118371975007 : Int) = (326058986314126123248145543955286963504849788905884513459650244766345567290013111098972294875573787080858230171842317774776967106007508167724609375 : Int) * 2385340714207 * 33931655728930159081624445477467791124705032492244716574150487171802784909057595248516721981468817941295272146933763753510376599962188572937591254401 := by decide +kernel
  have hBridge31 : (q11EdgeS005G015082P02LogY * q11EdgeS005G015082P02LogP6) = N3.frac (326058986314126123248145543955286963504849788905884513459650244766345567290013111098972294875573787080858230171842317774776967106007508167724609375) (80938559910672308855784181984973352007242598007258153421606413344685046466723045793394807268659286406989319861639418276921050822339347219765768034811118371975007) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2385340714207 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2385340714207 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (5689850322853560851638849 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (186317458655 : Int) * (186317458655 : Int) * (5689850322853560851638849 : Int) = (34714195399657634409025 : Int) * 2385340714207 * 2385340714207 := by decide +kernel
  have hBridge36 : (q11EdgeS005G015082P02LogY * q11EdgeS005G015082P02LogY) = N3.frac (34714195399657634409025) (5689850322853560851638849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G015082P02LogY ^ 2) = (q11EdgeS005G015082P02LogY * q11EdgeS005G015082P02LogY) := pow_two q11EdgeS005G015082P02LogY
  have hBridge38 : (q11EdgeS005G015082P02LogY ^ 2) = N3.frac (34714195399657634409025) (5689850322853560851638849) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (5689850322853560851638849 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (5689850322853560851638849 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 5689850322853560851638849 - (34714195399657634409025 : Int) * 1) * (5689850322853560851638849 : Int) = (5655136127453903217229824 : Int) * 1 * 5689850322853560851638849 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G015082P02LogY ^ 2)) = N3.frac (5655136127453903217229824) (5689850322853560851638849) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (80938559910672308855784181984973352007242598007258153421606413344685046466723045793394807268659286406989319861639418276921050822339347219765768034811118371975007 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (5689850322853560851638849 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (80444747802325519937679791290640293636427587780511364467722683446743517956102846916094631540302739112614840337446669062150661787383415594233934689148411609874432 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (5655136127453903217229824 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (326058986314126123248145543955286963504849788905884513459650244766345567290013111098972294875573787080858230171842317774776967106007508167724609375 : Int) * 5689850322853560851638849 * (80444747802325519937679791290640293636427587780511364467722683446743517956102846916094631540302739112614840337446669062150661787383415594233934689148411609874432 : Int) = (326058986314126123248145543955286963504849788905884513459650244766345567290013111098972294875573787080858230171842317774776967106007508167724609375 : Int) * 80938559910672308855784181984973352007242598007258153421606413344685046466723045793394807268659286406989319861639418276921050822339347219765768034811118371975007 * (5655136127453903217229824 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G015082P02LogY * q11EdgeS005G015082P02LogP6) / ((1 : Rat) - (q11EdgeS005G015082P02LogY ^ 2))) = N3.frac (326058986314126123248145543955286963504849788905884513459650244766345567290013111098972294875573787080858230171842317774776967106007508167724609375) (80444747802325519937679791290640293636427587780511364467722683446743517956102846916094631540302739112614840337446669062150661787383415594233934689148411609874432) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (80444747802325519937679791290640293636427587780511364467722683446743517956102846916094631540302739112614840337446669062150661787383415594233934689148411609874432 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (40222373901162759968839895645320146818213793890255682233861341723371758978051423458047315770151369556307420168723334531075330893691707797116967344574205804937216 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (326058986314126123248145543955286963504849788905884513459650244766345567290013111098972294875573787080858230171842317774776967106007508167724609375 : Int) * (40222373901162759968839895645320146818213793890255682233861341723371758978051423458047315770151369556307420168723334531075330893691707797116967344574205804937216 : Int) = (326058986314126123248145543955286963504849788905884513459650244766345567290013111098972294875573787080858230171842317774776967106007508167724609375 : Int) * 1 * 80444747802325519937679791290640293636427587780511364467722683446743517956102846916094631540302739112614840337446669062150661787383415594233934689148411609874432 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G015082P02LogY * q11EdgeS005G015082P02LogP6) / ((1 : Rat) - (q11EdgeS005G015082P02LogY ^ 2)))) = N3.frac (326058986314126123248145543955286963504849788905884513459650244766345567290013111098972294875573787080858230171842317774776967106007508167724609375) (40222373901162759968839895645320146818213793890255682233861341723371758978051423458047315770151369556307420168723334531075330893691707797116967344574205804937216) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS005G015082P02LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS005G015082P02LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS005G015082P02LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G015082P02LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((40182158951 : Int) * 1099511627776 - (1285829086431 : Int) * 34359738368) * (1099511627776 : Int) = (1 : Int) * 34359738368 * 1099511627776 := by decide +kernel
  have hBridge70 : (q11EdgeS005G015082P02LogUp - q11EdgeS005G015082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1285829086431 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1285829086431 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 1099511627776 * (1285829086431 : Int) = (1 : Int) * 1099511627776 * (1285829086431 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G015082P02LogUp - q11EdgeS005G015082P02LogDown) / q11EdgeS005G015082P02LogDown) = N3.frac (1) (1285829086431) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (9857978476657988532072461447847563016826174867630490789621752968832957704434877332330675476562314279799453648157791590025251262549224936299 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (40222373901162759968839895645320146818213793890255682233861341723371758978051423458047315770151369556307420168723334531075330893691707797116967344574205804937216 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (9291368371168597552802015894068953915007386388649062596021969938098876323929878818808929942904966367507014058975090276678401436442784501134019456596641540940496896 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((1543144363274022713805621809796447414600968805172593975678220345602419446043234007828142067189107681045319410525369085296562228812981926920 : Int) * 40222373901162759968839895645320146818213793890255682233861341723371758978051423458047315770151369556307420168723334531075330893691707797116967344574205804937216 - (326058986314126123248145543955286963504849788905884513459650244766345567290013111098972294875573787080858230171842317774776967106007508167724609375 : Int) * 9857978476657988532072461447847563016826174867630490789621752968832957704434877332330675476562314279799453648157791590025251262549224936299) * (9291368371168597552802015894068953915007386388649062596021969938098876323929878818808929942904966367507014058975090276678401436442784501134019456596641540940496896 : Int) = (1454448573104554020474311557657453568195232795845585697158463224670360487042872498146295889547006348736190403947169096946847261957423000000842769683373532283978055 : Int) * 9857978476657988532072461447847563016826174867630490789621752968832957704434877332330675476562314279799453648157791590025251262549224936299 * 40222373901162759968839895645320146818213793890255682233861341723371758978051423458047315770151369556307420168723334531075330893691707797116967344574205804937216 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G015082P02LogY * q11EdgeS005G015082P02LogH0)) - ((2 : Rat) * ((q11EdgeS005G015082P02LogY * q11EdgeS005G015082P02LogP6) / ((1 : Rat) - (q11EdgeS005G015082P02LogY ^ 2))))) = N3.frac (1454448573104554020474311557657453568195232795845585697158463224670360487042872498146295889547006348736190403947169096946847261957423000000842769683373532283978055) (9291368371168597552802015894068953915007386388649062596021969938098876323929878818808929942904966367507014058975090276678401436442784501134019456596641540940496896) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G015082P02LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (9291368371168597552802015894068953915007386388649062596021969938098876323929878818808929942904966367507014058975090276678401436442784501134019456596641540940496896 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (9291368371168597552802015894068953915007386388649062596021969938098876323929878818808929942904966367507014058975090276678401436442784501134019456596641540940496896 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((1454448573104554020474311557657453568195232795845585697158463224670360487042872498146295889547006348736190403947169096946847261957423000000842769683373532283978055 : Int) * 1 + (0 : Int) * 9291368371168597552802015894068953915007386388649062596021969938098876323929878818808929942904966367507014058975090276678401436442784501134019456596641540940496896) * (9291368371168597552802015894068953915007386388649062596021969938098876323929878818808929942904966367507014058975090276678401436442784501134019456596641540940496896 : Int) = (1454448573104554020474311557657453568195232795845585697158463224670360487042872498146295889547006348736190403947169096946847261957423000000842769683373532283978055 : Int) * 9291368371168597552802015894068953915007386388649062596021969938098876323929878818808929942904966367507014058975090276678401436442784501134019456596641540940496896 * 1 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G015082P02LogY * q11EdgeS005G015082P02LogH0)) - ((2 : Rat) * ((q11EdgeS005G015082P02LogY * q11EdgeS005G015082P02LogP6) / ((1 : Rat) - (q11EdgeS005G015082P02LogY ^ 2))))) + ((q11EdgeS005G015082P02LogK : Rat) * L2.lo)) = N3.frac (1454448573104554020474311557657453568195232795845585697158463224670360487042872498146295889547006348736190403947169096946847261957423000000842769683373532283978055) (9291368371168597552802015894068953915007386388649062596021969938098876323929878818808929942904966367507014058975090276678401436442784501134019456596641540940496896) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (9857978476657988532072461447847563016826174867630490789621752968832957704434877332330675476562314279799453648157791590025251262549224936299 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (40222373901162759968839895645320146818213793890255682233861341723371758978051423458047315770151369556307420168723334531075330893691707797116967344574205804937216 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (9291368371168597552802015894068953915007386388649062596021969938098876323929878818808929942904966367507014058975090276678401436442784501134019456596641540940496896 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((1543144363274022713805621809796447414600968805172593975678220345602419446043234007828142067189107681045319410525369085296562228812981926920 : Int) * 40222373901162759968839895645320146818213793890255682233861341723371758978051423458047315770151369556307420168723334531075330893691707797116967344574205804937216 + (326058986314126123248145543955286963504849788905884513459650244766345567290013111098972294875573787080858230171842317774776967106007508167724609375 : Int) * 9857978476657988532072461447847563016826174867630490789621752968832957704434877332330675476562314279799453648157791590025251262549224936299) * (9291368371168597552802015894068953915007386388649062596021969938098876323929878818808929942904966367507014058975090276678401436442784501134019456596641540940496896 : Int) = (1454448573104704659725988683926394211436540138422724937760937743315578845455954549798383875604334073936422919036800453449186653108234946959645745152147021053509305 : Int) * 9857978476657988532072461447847563016826174867630490789621752968832957704434877332330675476562314279799453648157791590025251262549224936299 * 40222373901162759968839895645320146818213793890255682233861341723371758978051423458047315770151369556307420168723334531075330893691707797116967344574205804937216 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G015082P02LogY * q11EdgeS005G015082P02LogH0)) + ((2 : Rat) * ((q11EdgeS005G015082P02LogY * q11EdgeS005G015082P02LogP6) / ((1 : Rat) - (q11EdgeS005G015082P02LogY ^ 2))))) = N3.frac (1454448573104704659725988683926394211436540138422724937760937743315578845455954549798383875604334073936422919036800453449186653108234946959645745152147021053509305) (9291368371168597552802015894068953915007386388649062596021969938098876323929878818808929942904966367507014058975090276678401436442784501134019456596641540940496896) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (9291368371168597552802015894068953915007386388649062596021969938098876323929878818808929942904966367507014058975090276678401436442784501134019456596641540940496896 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1285829086431 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (9291368371168597552802015894068953915007386388649062596021969938098876323929878818808929942904966367507014058975090276678401436442784501134019456596641540940496896 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((1454448573104704659725988683926394211436540138422724937760937743315578845455954549798383875604334073936422919036800453449186653108234946959645745152147021053509305 : Int) * 1285829086431 + (1 : Int) * 9291368371168597552802015894068953915007386388649062596021969938098876323929878818808929942904966367507014058975090276678401436442784501134019456596641540940496896) * (9291368371168597552802015894068953915007386388649062596021969938098876323929878818808929942904966367507014058975090276678401436442784501134019456596641540940496896 : Int) = (1454448573111930634366956015787282833349410724918821794298239091489036704905354607078810377117572597606511342177120444379534276451465631800065010123505209986203321 : Int) * 9291368371168597552802015894068953915007386388649062596021969938098876323929878818808929942904966367507014058975090276678401436442784501134019456596641540940496896 * 1285829086431 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G015082P02LogY * q11EdgeS005G015082P02LogH0)) + ((2 : Rat) * ((q11EdgeS005G015082P02LogY * q11EdgeS005G015082P02LogP6) / ((1 : Rat) - (q11EdgeS005G015082P02LogY ^ 2))))) + ((q11EdgeS005G015082P02LogUp - q11EdgeS005G015082P02LogDown) / q11EdgeS005G015082P02LogDown)) = N3.frac (1454448573111930634366956015787282833349410724918821794298239091489036704905354607078810377117572597606511342177120444379534276451465631800065010123505209986203321) (9291368371168597552802015894068953915007386388649062596021969938098876323929878818808929942904966367507014058975090276678401436442784501134019456596641540940496896) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G015082P02LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (9291368371168597552802015894068953915007386388649062596021969938098876323929878818808929942904966367507014058975090276678401436442784501134019456596641540940496896 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (9291368371168597552802015894068953915007386388649062596021969938098876323929878818808929942904966367507014058975090276678401436442784501134019456596641540940496896 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((1454448573111930634366956015787282833349410724918821794298239091489036704905354607078810377117572597606511342177120444379534276451465631800065010123505209986203321 : Int) * 1 + (0 : Int) * 9291368371168597552802015894068953915007386388649062596021969938098876323929878818808929942904966367507014058975090276678401436442784501134019456596641540940496896) * (9291368371168597552802015894068953915007386388649062596021969938098876323929878818808929942904966367507014058975090276678401436442784501134019456596641540940496896 : Int) = (1454448573111930634366956015787282833349410724918821794298239091489036704905354607078810377117572597606511342177120444379534276451465631800065010123505209986203321 : Int) * 9291368371168597552802015894068953915007386388649062596021969938098876323929878818808929942904966367507014058975090276678401436442784501134019456596641540940496896 * 1 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G015082P02LogY * q11EdgeS005G015082P02LogH0)) + ((2 : Rat) * ((q11EdgeS005G015082P02LogY * q11EdgeS005G015082P02LogP6) / ((1 : Rat) - (q11EdgeS005G015082P02LogY ^ 2))))) + ((q11EdgeS005G015082P02LogUp - q11EdgeS005G015082P02LogDown) / q11EdgeS005G015082P02LogDown)) + ((q11EdgeS005G015082P02LogK : Rat) * L2.hi)) = N3.frac (1454448573111930634366956015787282833349410724918821794298239091489036704905354607078810377117572597606511342177120444379534276451465631800065010123505209986203321) (9291368371168597552802015894068953915007386388649062596021969938098876323929878818808929942904966367507014058975090276678401436442784501134019456596641540940496896) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (9291368371168597552802015894068953915007386388649062596021969938098876323929878818808929942904966367507014058975090276678401436442784501134019456596641540940496896 : Nat) := by decide +kernel
  have hInt113 : (172114919379 : Int) * 9291368371168597552802015894068953915007386388649062596021969938098876323929878818808929942904966367507014058975090276678401436442784501134019456596641540940496896 ≤ (1454448573104554020474311557657453568195232795845585697158463224670360487042872498146295889547006348736190403947169096946847261957423000000842769683373532283978055 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (1454448573104554020474311557657453568195232795845585697158463224670360487042872498146295889547006348736190403947169096946847261957423000000842769683373532283978055 : Int) * 1099511627776 < ((172114919379 : Int)+1) * 9291368371168597552802015894068953915007386388649062596021969938098876323929878818808929942904966367507014058975090276678401436442784501134019456596641540940496896 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G015082P02LogY * q11EdgeS005G015082P02LogH0)) - ((2 : Rat) * ((q11EdgeS005G015082P02LogY * q11EdgeS005G015082P02LogP6) / ((1 : Rat) - (q11EdgeS005G015082P02LogY ^ 2))))) + ((q11EdgeS005G015082P02LogK : Rat) * L2.lo))) = N3.frac (172114919379) 1099511627776 := root129_rdn_cert (172114919379 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (9291368371168597552802015894068953915007386388649062596021969938098876323929878818808929942904966367507014058975090276678401436442784501134019456596641540940496896 : Nat) := by decide +kernel
  have hInt117 : ((172114919381 : Int)-1) * 9291368371168597552802015894068953915007386388649062596021969938098876323929878818808929942904966367507014058975090276678401436442784501134019456596641540940496896 < (1454448573111930634366956015787282833349410724918821794298239091489036704905354607078810377117572597606511342177120444379534276451465631800065010123505209986203321 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (1454448573111930634366956015787282833349410724918821794298239091489036704905354607078810377117572597606511342177120444379534276451465631800065010123505209986203321 : Int) * 1099511627776 ≤ (172114919381 : Int) * 9291368371168597552802015894068953915007386388649062596021969938098876323929878818808929942904966367507014058975090276678401436442784501134019456596641540940496896 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G015082P02LogY * q11EdgeS005G015082P02LogH0)) + ((2 : Rat) * ((q11EdgeS005G015082P02LogY * q11EdgeS005G015082P02LogP6) / ((1 : Rat) - (q11EdgeS005G015082P02LogY ^ 2))))) + ((q11EdgeS005G015082P02LogUp - q11EdgeS005G015082P02LogDown) / q11EdgeS005G015082P02LogDown)) + ((q11EdgeS005G015082P02LogK : Rat) * L2.hi))) = N3.frac (172114919381) 1099511627776 := root129_rup_cert (172114919381 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G015082P02LogPositive.lo = N3.frac (172114919379) (1099511627776) := by simp only [q11EdgeS005G015082P02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G015082P02LogPositive.hi = N3.frac (172114919381) (1099511627776) := by simp only [q11EdgeS005G015082P02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (172114919379 : Int) * 1099511627776 = (172114919379 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G015082P02LogY * q11EdgeS005G015082P02LogH0)) - ((2 : Rat) * ((q11EdgeS005G015082P02LogY * q11EdgeS005G015082P02LogP6) / ((1 : Rat) - (q11EdgeS005G015082P02LogY ^ 2))))) + ((q11EdgeS005G015082P02LogK : Rat) * L2.lo))) = q11EdgeS005G015082P02LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (172114919381 : Int) * 1099511627776 = (172114919381 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G015082P02LogY * q11EdgeS005G015082P02LogH0)) + ((2 : Rat) * ((q11EdgeS005G015082P02LogY * q11EdgeS005G015082P02LogP6) / ((1 : Rat) - (q11EdgeS005G015082P02LogY ^ 2))))) + ((q11EdgeS005G015082P02LogUp - q11EdgeS005G015082P02LogDown) / q11EdgeS005G015082P02LogDown)) + ((q11EdgeS005G015082P02LogK : Rat) * L2.hi))) = q11EdgeS005G015082P02LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G015082P02LogValue : QI := ⟨((172114919379 : Rat) / 1099511627776), ((172114919381 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G015082P02LogValue_exact : logI q11EdgeS005G015082P02LogArgument = q11EdgeS005G015082P02LogValue := by
  refine q11LogI082_exact q11EdgeS005G015082P02LogArgument q11EdgeS005G015082P02LogK q11EdgeS005G015082P02LogPositive q11EdgeS005G015082P02LogValue q11EdgeS005G015082P02LogK_exact q11EdgeS005G015082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G015082P02LogArgument = N3.frac (178386114781644351402489314383630841) (152537852429968186100652546025000000) := by simp only [q11EdgeS005G015082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (152537852429968186100652546025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 152537852429968186100652546025000000 < (178386114781644351402489314383630841 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G015082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G015082P02LogPositive.lo = N3.frac (172114919379) (1099511627776) := by simp only [q11EdgeS005G015082P02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G015082P02LogPositive.hi = N3.frac (172114919381) (1099511627776) := by simp only [q11EdgeS005G015082P02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G015082P02LogValue.lo = N3.frac (172114919379) (1099511627776) := by simp only [q11EdgeS005G015082P02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G015082P02LogValue.hi = N3.frac (172114919381) (1099511627776) := by simp only [q11EdgeS005G015082P02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (172114919379 : Int) * 1099511627776 = (172114919379 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G015082P02LogPositive.lo = q11EdgeS005G015082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (172114919381 : Int) * 1099511627776 = (172114919381 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G015082P02LogPositive.hi = q11EdgeS005G015082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G015082P02AtanMagnitude : Rat := ((65632273002735029 : Rat) / 417227179750000000)
def q11EdgeS005G015082P02AtanReduced : Rat := ((65632273002735029 : Rat) / 417227179750000000)
def q11EdgeS005G015082P02AtanRatio : Rat := ((-154698087739059884 : Rat) / 1734540992002735029)
def q11EdgeS005G015082P02AtanDown : Rat := ((-98061877493 : Rat) / 1099511627776)
def q11EdgeS005G015082P02AtanUp : Rat := ((-24515469373 : Rat) / 274877906944)
def q11EdgeS005G015082P02AtanIndex : Nat := 1
theorem q11EdgeS005G015082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G015082P02AtanArgument = q11EdgeS005G015082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS005G015082P02AtanArgument = N3.frac (65632273002735029) (417227179750000000) := by simp only [q11EdgeS005G015082P02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (417227179750000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 417227179750000000 ≤ (65632273002735029 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G015082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G015082P02AtanMagnitude = N3.frac (65632273002735029) (417227179750000000) := by simp only [q11EdgeS005G015082P02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (417227179750000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (417227179750000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (65632273002735029 : Int) * 417227179750000000 = (65632273002735029 : Int) * 417227179750000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G015082P02AtanArgument = q11EdgeS005G015082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G015082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS005G015082P02AtanMagnitude = q11EdgeS005G015082P02AtanReduced := by
  have hBridge1 : q11EdgeS005G015082P02AtanMagnitude = N3.frac (65632273002735029) (417227179750000000) := by simp only [q11EdgeS005G015082P02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (417227179750000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (65632273002735029 : Int) * 1 ≤ (1 : Int) * 417227179750000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G015082P02AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G015082P02AtanReduced = N3.frac (65632273002735029) (417227179750000000) := by simp only [q11EdgeS005G015082P02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (417227179750000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (417227179750000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (65632273002735029 : Int) * 417227179750000000 = (65632273002735029 : Int) * 417227179750000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G015082P02AtanMagnitude = q11EdgeS005G015082P02AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G015082P02AtanIndex_exact : atIdx q11EdgeS005G015082P02AtanReduced = q11EdgeS005G015082P02AtanIndex := by
  have hBridge1 : q11EdgeS005G015082P02AtanReduced = N3.frac (65632273002735029) (417227179750000000) := by simp only [q11EdgeS005G015082P02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt12 : (1 : Int) * 417227179750000000 ≤ (65632273002735029 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G015082P02AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (417227179750000000 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (65632273002735029 : Int) * 8 < (3 : Int) * 417227179750000000 := by decide +kernel
  have hBridge25 : q11EdgeS005G015082P02AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G015082P02AtanIndex]
theorem q11EdgeS005G015082P02AtanRatio_exact : (q11EdgeS005G015082P02AtanReduced - (q11EdgeS005G015082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS005G015082P02AtanReduced * ((q11EdgeS005G015082P02AtanIndex : Rat) / 4)) = q11EdgeS005G015082P02AtanRatio := by
  have hBridge1 : q11EdgeS005G015082P02AtanReduced = N3.frac (65632273002735029) (417227179750000000) := by simp only [q11EdgeS005G015082P02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G015082P02AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G015082P02AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G015082P02AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G015082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (417227179750000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (417227179750000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((65632273002735029 : Int) * 4 - (1 : Int) * 417227179750000000) * (417227179750000000 : Int) = (-38674521934764971 : Int) * 417227179750000000 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G015082P02AtanReduced - ((q11EdgeS005G015082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (-38674521934764971) (417227179750000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (417227179750000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1668908719000000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (65632273002735029 : Int) * (1 : Int) * (1668908719000000000 : Int) = (65632273002735029 : Int) * 417227179750000000 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G015082P02AtanReduced * ((q11EdgeS005G015082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (65632273002735029) (1668908719000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1668908719000000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1668908719000000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 1668908719000000000 + (65632273002735029 : Int) * 1) * (1668908719000000000 : Int) = (1734540992002735029 : Int) * 1 * 1668908719000000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G015082P02AtanReduced * ((q11EdgeS005G015082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1734540992002735029) (1668908719000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (417227179750000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1668908719000000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1734540992002735029 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1734540992002735029 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-38674521934764971 : Int) * 1668908719000000000 * (1734540992002735029 : Int) = (-154698087739059884 : Int) * 417227179750000000 * (1734540992002735029 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G015082P02AtanReduced - ((q11EdgeS005G015082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G015082P02AtanReduced * ((q11EdgeS005G015082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-154698087739059884) (1734540992002735029) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G015082P02AtanRatio = N3.frac (-154698087739059884) (1734540992002735029) := by simp only [q11EdgeS005G015082P02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (1734540992002735029 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (1734540992002735029 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-154698087739059884 : Int) * 1734540992002735029 = (-154698087739059884 : Int) * 1734540992002735029 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G015082P02AtanReduced - ((q11EdgeS005G015082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G015082P02AtanReduced * ((q11EdgeS005G015082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G015082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G015082P02AtanDown_exact : rdn q11EdgeS005G015082P02AtanRatio = q11EdgeS005G015082P02AtanDown := by
  have hBridge1 : q11EdgeS005G015082P02AtanRatio = N3.frac (-154698087739059884) (1734540992002735029) := by simp only [q11EdgeS005G015082P02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1734540992002735029 : Nat) := by decide +kernel
  have hInt3 : (-98061877493 : Int) * 1734540992002735029 ≤ (-154698087739059884 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-154698087739059884 : Int) * 1099511627776 < ((-98061877493 : Int)+1) * 1734540992002735029 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G015082P02AtanRatio) = N3.frac (-98061877493) 1099511627776 := root129_rdn_cert (-98061877493 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G015082P02AtanDown = N3.frac (-98061877493) (1099511627776) := by simp only [q11EdgeS005G015082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-98061877493 : Int) * 1099511627776 = (-98061877493 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G015082P02AtanRatio) = q11EdgeS005G015082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G015082P02AtanUp_exact : rup q11EdgeS005G015082P02AtanRatio = q11EdgeS005G015082P02AtanUp := by
  have hBridge1 : q11EdgeS005G015082P02AtanRatio = N3.frac (-154698087739059884) (1734540992002735029) := by simp only [q11EdgeS005G015082P02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1734540992002735029 : Nat) := by decide +kernel
  have hInt3 : ((-98061877492 : Int)-1) * 1734540992002735029 < (-154698087739059884 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-154698087739059884 : Int) * 1099511627776 ≤ (-98061877492 : Int) * 1734540992002735029 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G015082P02AtanRatio) = N3.frac (-98061877492) 1099511627776 := root129_rup_cert (-98061877492 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G015082P02AtanUp = N3.frac (-24515469373) (274877906944) := by simp only [q11EdgeS005G015082P02AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-98061877492 : Int) * 274877906944 = (-24515469373 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G015082P02AtanRatio) = q11EdgeS005G015082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G015082P02AtanH0 : Rat := ((8923884788310049841469660500237517861483313176479071994303158960348758038029739601449873239645270724034857492764574569889533 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS005G015082P02AtanH1 : Rat := ((2455357279757457440170517395344319698751709452598615260251768784440940186154852709739550236504778843 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS005G015082P02AtanH2 : Rat := ((1217511048459790429351109454691070015499650973369998777512916711373917539213 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS005G015082P02AtanH3 : Rat := ((143799348072202573240964133069026315322002338733839 : Rat) / (693 * 2 ^ 160))
def q11EdgeS005G015082P02AtanH4 : Rat := ((13211638829403851662082495 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G015082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G015082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G015082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G015082P02AtanP1 : Rat := ((9616131817452139965049 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G015082P02AtanP2 : Rat := ((92469991130615396496494344276060510941572401 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G015082P02AtanP3 : Rat := ((889203623870627895597887378319363540554535165889714244469243012649 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G015082P02AtanP4 : Rat := ((8550699259696090094044908895452860949707790703943706683262620827321903330527606324904801 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G015082P02AtanP5 : Rat := ((82224651212628030568267271005914003033188368785797842649481344150650886611838247413904405010625505062392300249 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G015082P02AtanP6 : Rat := ((790683084704657087859007348488305307254381748439165761481481091178116928509609932277641524434494294620296524892763949631909573997201 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G015082P02AtanH6_exact : hsum (-q11EdgeS005G015082P02AtanDown ^ 2) 6 0 = q11EdgeS005G015082P02AtanH6 := by
  have hBridge1 : q11EdgeS005G015082P02AtanDown = N3.frac (-98061877493) (1099511627776) := by simp only [q11EdgeS005G015082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-98061877493 : Int) * (-98061877493 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9616131817452139965049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G015082P02AtanDown * q11EdgeS005G015082P02AtanDown) = N3.frac (9616131817452139965049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082P02AtanDown ^ 2) = (q11EdgeS005G015082P02AtanDown * q11EdgeS005G015082P02AtanDown) := pow_two q11EdgeS005G015082P02AtanDown
  have hBridge8 : (q11EdgeS005G015082P02AtanDown ^ 2) = N3.frac (9616131817452139965049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G015082P02AtanDown ^ 2)) = N3.frac (-9616131817452139965049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9616131817452139965049) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G015082P02AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G015082P02AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G015082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G015082P02AtanH5_exact : hsum (-q11EdgeS005G015082P02AtanDown ^ 2) 5 1 = q11EdgeS005G015082P02AtanH5 := by
  have hBridge1 : q11EdgeS005G015082P02AtanDown = N3.frac (-98061877493) (1099511627776) := by simp only [q11EdgeS005G015082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-98061877493 : Int) * (-98061877493 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9616131817452139965049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G015082P02AtanDown * q11EdgeS005G015082P02AtanDown) = N3.frac (9616131817452139965049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082P02AtanDown ^ 2) = (q11EdgeS005G015082P02AtanDown * q11EdgeS005G015082P02AtanDown) := pow_two q11EdgeS005G015082P02AtanDown
  have hBridge8 : (q11EdgeS005G015082P02AtanDown ^ 2) = N3.frac (9616131817452139965049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G015082P02AtanDown ^ 2)) = N3.frac (-9616131817452139965049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9616131817452139965049) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G015082P02AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G015082P02AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G015082P02AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G015082P02AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-9616131817452139965049 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G015082P02AtanDown ^ 2)) * q11EdgeS005G015082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G015082P02AtanDown ^ 2)) * q11EdgeS005G015082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G015082P02AtanDown ^ 2)) * q11EdgeS005G015082P02AtanH6)) = q11EdgeS005G015082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G015082P02AtanDown ^ 2) 5 0 q11EdgeS005G015082P02AtanH6 q11EdgeS005G015082P02AtanH5 q11EdgeS005G015082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_fc1eb009ea05ad68 : q11EdgeS005G015082P02AtanH4 = N3.frac (13211638829403851662082495) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G015082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082P02AtanH4_exact : hsum (-q11EdgeS005G015082P02AtanDown ^ 2) 4 2 = q11EdgeS005G015082P02AtanH4 := by
  have hBridge1 : q11EdgeS005G015082P02AtanDown = N3.frac (-98061877493) (1099511627776) := by simp only [q11EdgeS005G015082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-98061877493 : Int) * (-98061877493 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9616131817452139965049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G015082P02AtanDown * q11EdgeS005G015082P02AtanDown) = N3.frac (9616131817452139965049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082P02AtanDown ^ 2) = (q11EdgeS005G015082P02AtanDown * q11EdgeS005G015082P02AtanDown) := pow_two q11EdgeS005G015082P02AtanDown
  have hBridge8 : (q11EdgeS005G015082P02AtanDown ^ 2) = N3.frac (9616131817452139965049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G015082P02AtanDown ^ 2)) = N3.frac (-9616131817452139965049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9616131817452139965049) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G015082P02AtanH4 = N3.frac (13211638829403851662082495) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_fc1eb009ea05ad68
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G015082P02AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G015082P02AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-9616131817452139965049 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-9616131817452139965049 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G015082P02AtanDown ^ 2)) * q11EdgeS005G015082P02AtanH5) = N3.frac (-9616131817452139965049) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-9616131817452139965049 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13211638829403851662082495 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G015082P02AtanDown ^ 2)) * q11EdgeS005G015082P02AtanH5)) = N3.frac (13211638829403851662082495) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13211638829403851662082495 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13211638829403851662082495 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G015082P02AtanDown ^ 2)) * q11EdgeS005G015082P02AtanH5)) = q11EdgeS005G015082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G015082P02AtanDown ^ 2) 4 1 q11EdgeS005G015082P02AtanH5 q11EdgeS005G015082P02AtanH4 q11EdgeS005G015082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_661a1b90ac7ddae5 : q11EdgeS005G015082P02AtanH3 = N3.frac (143799348072202573240964133069026315322002338733839) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G015082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082P02AtanH3_exact : hsum (-q11EdgeS005G015082P02AtanDown ^ 2) 3 3 = q11EdgeS005G015082P02AtanH3 := by
  have hBridge1 : q11EdgeS005G015082P02AtanDown = N3.frac (-98061877493) (1099511627776) := by simp only [q11EdgeS005G015082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-98061877493 : Int) * (-98061877493 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9616131817452139965049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G015082P02AtanDown * q11EdgeS005G015082P02AtanDown) = N3.frac (9616131817452139965049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082P02AtanDown ^ 2) = (q11EdgeS005G015082P02AtanDown * q11EdgeS005G015082P02AtanDown) := pow_two q11EdgeS005G015082P02AtanDown
  have hBridge8 : (q11EdgeS005G015082P02AtanDown ^ 2) = N3.frac (9616131817452139965049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G015082P02AtanDown ^ 2)) = N3.frac (-9616131817452139965049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9616131817452139965049) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G015082P02AtanH3 = N3.frac (143799348072202573240964133069026315322002338733839) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_661a1b90ac7ddae5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G015082P02AtanH4 = N3.frac (13211638829403851662082495) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_fc1eb009ea05ad68
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-9616131817452139965049 : Int) * (13211638829403851662082495 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-127044860508116523028666481412243374847854717255 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G015082P02AtanDown ^ 2)) * q11EdgeS005G015082P02AtanH4) = N3.frac (-127044860508116523028666481412243374847854717255) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-127044860508116523028666481412243374847854717255 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143799348072202573240964133069026315322002338733839 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G015082P02AtanDown ^ 2)) * q11EdgeS005G015082P02AtanH4)) = N3.frac (143799348072202573240964133069026315322002338733839) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143799348072202573240964133069026315322002338733839 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143799348072202573240964133069026315322002338733839 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G015082P02AtanDown ^ 2)) * q11EdgeS005G015082P02AtanH4)) = q11EdgeS005G015082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G015082P02AtanDown ^ 2) 3 2 q11EdgeS005G015082P02AtanH4 q11EdgeS005G015082P02AtanH3 q11EdgeS005G015082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_1e9489eb8c058e20 : q11EdgeS005G015082P02AtanH2 = N3.frac (1217511048459790429351109454691070015499650973369998777512916711373917539213) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G015082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082P02AtanH2_exact : hsum (-q11EdgeS005G015082P02AtanDown ^ 2) 2 4 = q11EdgeS005G015082P02AtanH2 := by
  have hBridge1 : q11EdgeS005G015082P02AtanDown = N3.frac (-98061877493) (1099511627776) := by simp only [q11EdgeS005G015082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-98061877493 : Int) * (-98061877493 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9616131817452139965049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G015082P02AtanDown * q11EdgeS005G015082P02AtanDown) = N3.frac (9616131817452139965049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082P02AtanDown ^ 2) = (q11EdgeS005G015082P02AtanDown * q11EdgeS005G015082P02AtanDown) := pow_two q11EdgeS005G015082P02AtanDown
  have hBridge8 : (q11EdgeS005G015082P02AtanDown ^ 2) = N3.frac (9616131817452139965049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G015082P02AtanDown ^ 2)) = N3.frac (-9616131817452139965049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9616131817452139965049) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G015082P02AtanH2 = N3.frac (1217511048459790429351109454691070015499650973369998777512916711373917539213) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1e9489eb8c058e20
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G015082P02AtanH3 = N3.frac (143799348072202573240964133069026315322002338733839) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_661a1b90ac7ddae5
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-9616131817452139965049 : Int) * (143799348072202573240964133069026315322002338733839 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1382793486325982210023142664754503193759073432961032093071277224373593111 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G015082P02AtanDown ^ 2)) * q11EdgeS005G015082P02AtanH3) = N3.frac (-1382793486325982210023142664754503193759073432961032093071277224373593111) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1382793486325982210023142664754503193759073432961032093071277224373593111 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1217511048459790429351109454691070015499650973369998777512916711373917539213 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G015082P02AtanDown ^ 2)) * q11EdgeS005G015082P02AtanH3)) = N3.frac (1217511048459790429351109454691070015499650973369998777512916711373917539213) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1217511048459790429351109454691070015499650973369998777512916711373917539213 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1217511048459790429351109454691070015499650973369998777512916711373917539213 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G015082P02AtanDown ^ 2)) * q11EdgeS005G015082P02AtanH3)) = q11EdgeS005G015082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G015082P02AtanDown ^ 2) 2 3 q11EdgeS005G015082P02AtanH3 q11EdgeS005G015082P02AtanH2 q11EdgeS005G015082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_131ee52496c87b8a : q11EdgeS005G015082P02AtanH1 = N3.frac (2455357279757457440170517395344319698751709452598615260251768784440940186154852709739550236504778843) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G015082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082P02AtanH1_exact : hsum (-q11EdgeS005G015082P02AtanDown ^ 2) 1 5 = q11EdgeS005G015082P02AtanH1 := by
  have hBridge1 : q11EdgeS005G015082P02AtanDown = N3.frac (-98061877493) (1099511627776) := by simp only [q11EdgeS005G015082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-98061877493 : Int) * (-98061877493 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9616131817452139965049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G015082P02AtanDown * q11EdgeS005G015082P02AtanDown) = N3.frac (9616131817452139965049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082P02AtanDown ^ 2) = (q11EdgeS005G015082P02AtanDown * q11EdgeS005G015082P02AtanDown) := pow_two q11EdgeS005G015082P02AtanDown
  have hBridge8 : (q11EdgeS005G015082P02AtanDown ^ 2) = N3.frac (9616131817452139965049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G015082P02AtanDown ^ 2)) = N3.frac (-9616131817452139965049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9616131817452139965049) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G015082P02AtanH1 = N3.frac (2455357279757457440170517395344319698751709452598615260251768784440940186154852709739550236504778843) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_131ee52496c87b8a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G015082P02AtanH2 = N3.frac (1217511048459790429351109454691070015499650973369998777512916711373917539213) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1e9489eb8c058e20
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-9616131817452139965049 : Int) * (1217511048459790429351109454691070015499650973369998777512916711373917539213 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-11707746731193704995732675281512993614414270723318689037064272593723597121787125536970973906966437 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G015082P02AtanDown ^ 2)) * q11EdgeS005G015082P02AtanH2) = N3.frac (-11707746731193704995732675281512993614414270723318689037064272593723597121787125536970973906966437) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-11707746731193704995732675281512993614414270723318689037064272593723597121787125536970973906966437 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2455357279757457440170517395344319698751709452598615260251768784440940186154852709739550236504778843 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G015082P02AtanDown ^ 2)) * q11EdgeS005G015082P02AtanH2)) = N3.frac (2455357279757457440170517395344319698751709452598615260251768784440940186154852709739550236504778843) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2455357279757457440170517395344319698751709452598615260251768784440940186154852709739550236504778843 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2455357279757457440170517395344319698751709452598615260251768784440940186154852709739550236504778843 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G015082P02AtanDown ^ 2)) * q11EdgeS005G015082P02AtanH2)) = q11EdgeS005G015082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G015082P02AtanDown ^ 2) 1 4 q11EdgeS005G015082P02AtanH2 q11EdgeS005G015082P02AtanH1 q11EdgeS005G015082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_6e309e0c82b502ef : q11EdgeS005G015082P02AtanH0 = N3.frac (8923884788310049841469660500237517861483313176479071994303158960348758038029739601449873239645270724034857492764574569889533) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G015082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082P02AtanH0_exact : hsum (-q11EdgeS005G015082P02AtanDown ^ 2) 0 6 = q11EdgeS005G015082P02AtanH0 := by
  have hBridge1 : q11EdgeS005G015082P02AtanDown = N3.frac (-98061877493) (1099511627776) := by simp only [q11EdgeS005G015082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-98061877493 : Int) * (-98061877493 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9616131817452139965049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G015082P02AtanDown * q11EdgeS005G015082P02AtanDown) = N3.frac (9616131817452139965049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082P02AtanDown ^ 2) = (q11EdgeS005G015082P02AtanDown * q11EdgeS005G015082P02AtanDown) := pow_two q11EdgeS005G015082P02AtanDown
  have hBridge8 : (q11EdgeS005G015082P02AtanDown ^ 2) = N3.frac (9616131817452139965049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G015082P02AtanDown ^ 2)) = N3.frac (-9616131817452139965049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9616131817452139965049) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G015082P02AtanH0 = N3.frac (8923884788310049841469660500237517861483313176479071994303158960348758038029739601449873239645270724034857492764574569889533) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6e309e0c82b502ef
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G015082P02AtanH1 = N3.frac (2455357279757457440170517395344319698751709452598615260251768784440940186154852709739550236504778843) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_131ee52496c87b8a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-9616131817452139965049 : Int) * (2455357279757457440170517395344319698751709452598615260251768784440940186154852709739550236504778843 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-23611039261088421688099430752918283069117395674187477655075710064585972258615137941847909470406861890546998120995494658307 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G015082P02AtanDown ^ 2)) * q11EdgeS005G015082P02AtanH1) = N3.frac (-23611039261088421688099430752918283069117395674187477655075710064585972258615137941847909470406861890546998120995494658307) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-23611039261088421688099430752918283069117395674187477655075710064585972258615137941847909470406861890546998120995494658307 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8923884788310049841469660500237517861483313176479071994303158960348758038029739601449873239645270724034857492764574569889533 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G015082P02AtanDown ^ 2)) * q11EdgeS005G015082P02AtanH1)) = N3.frac (8923884788310049841469660500237517861483313176479071994303158960348758038029739601449873239645270724034857492764574569889533) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8923884788310049841469660500237517861483313176479071994303158960348758038029739601449873239645270724034857492764574569889533 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8923884788310049841469660500237517861483313176479071994303158960348758038029739601449873239645270724034857492764574569889533 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G015082P02AtanDown ^ 2)) * q11EdgeS005G015082P02AtanH1)) = q11EdgeS005G015082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G015082P02AtanDown ^ 2) 0 5 q11EdgeS005G015082P02AtanH1 q11EdgeS005G015082P02AtanH0 q11EdgeS005G015082P02AtanH1_exact hBridge33
theorem q11EdgeS005G015082P02AtanP0_exact : (q11EdgeS005G015082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G015082P02AtanP0 := by
  have hBridge1 : q11EdgeS005G015082P02AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G015082P02AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G015082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_5dd834d26656d1d5 : q11EdgeS005G015082P02AtanP1 = N3.frac (9616131817452139965049) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G015082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082P02AtanP1_exact : (q11EdgeS005G015082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G015082P02AtanP1 := by
  have hBridge1 : q11EdgeS005G015082P02AtanP1 = N3.frac (9616131817452139965049) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5dd834d26656d1d5
  have hBridge2 : q11EdgeS005G015082P02AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G015082P02AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G015082P02AtanDown = N3.frac (-98061877493) (1099511627776) := by simp only [q11EdgeS005G015082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-98061877493 : Int) * (-98061877493 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9616131817452139965049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G015082P02AtanDown * q11EdgeS005G015082P02AtanDown) = N3.frac (9616131817452139965049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G015082P02AtanDown ^ 2) = (q11EdgeS005G015082P02AtanDown * q11EdgeS005G015082P02AtanDown) := pow_two q11EdgeS005G015082P02AtanDown
  have hBridge10 : (q11EdgeS005G015082P02AtanDown ^ 2) = N3.frac (9616131817452139965049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (9616131817452139965049 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9616131817452139965049 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G015082P02AtanP0 * (q11EdgeS005G015082P02AtanDown ^ 2)) = N3.frac (9616131817452139965049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9616131817452139965049 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (9616131817452139965049 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G015082P02AtanP0 * (q11EdgeS005G015082P02AtanDown ^ 2)) = q11EdgeS005G015082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G015082P02AtanDown ^ 2) 0 q11EdgeS005G015082P02AtanP0 q11EdgeS005G015082P02AtanP1 q11EdgeS005G015082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_4e0db6e1ff7e384a : q11EdgeS005G015082P02AtanP2 = N3.frac (92469991130615396496494344276060510941572401) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G015082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082P02AtanP2_exact : (q11EdgeS005G015082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G015082P02AtanP2 := by
  have hBridge1 : q11EdgeS005G015082P02AtanP2 = N3.frac (92469991130615396496494344276060510941572401) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4e0db6e1ff7e384a
  have hBridge2 : q11EdgeS005G015082P02AtanP1 = N3.frac (9616131817452139965049) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5dd834d26656d1d5
  have hBridge3 : q11EdgeS005G015082P02AtanDown = N3.frac (-98061877493) (1099511627776) := by simp only [q11EdgeS005G015082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-98061877493 : Int) * (-98061877493 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9616131817452139965049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G015082P02AtanDown * q11EdgeS005G015082P02AtanDown) = N3.frac (9616131817452139965049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G015082P02AtanDown ^ 2) = (q11EdgeS005G015082P02AtanDown * q11EdgeS005G015082P02AtanDown) := pow_two q11EdgeS005G015082P02AtanDown
  have hBridge10 : (q11EdgeS005G015082P02AtanDown ^ 2) = N3.frac (9616131817452139965049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9616131817452139965049 : Int) * (9616131817452139965049 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (92469991130615396496494344276060510941572401 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G015082P02AtanP1 * (q11EdgeS005G015082P02AtanDown ^ 2)) = N3.frac (92469991130615396496494344276060510941572401) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (92469991130615396496494344276060510941572401 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (92469991130615396496494344276060510941572401 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G015082P02AtanP1 * (q11EdgeS005G015082P02AtanDown ^ 2)) = q11EdgeS005G015082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G015082P02AtanDown ^ 2) 1 q11EdgeS005G015082P02AtanP1 q11EdgeS005G015082P02AtanP2 q11EdgeS005G015082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_41914ef0d77e04dd : q11EdgeS005G015082P02AtanP3 = N3.frac (889203623870627895597887378319363540554535165889714244469243012649) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G015082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082P02AtanP3_exact : (q11EdgeS005G015082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G015082P02AtanP3 := by
  have hBridge1 : q11EdgeS005G015082P02AtanP3 = N3.frac (889203623870627895597887378319363540554535165889714244469243012649) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_41914ef0d77e04dd
  have hBridge2 : q11EdgeS005G015082P02AtanP2 = N3.frac (92469991130615396496494344276060510941572401) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4e0db6e1ff7e384a
  have hBridge3 : q11EdgeS005G015082P02AtanDown = N3.frac (-98061877493) (1099511627776) := by simp only [q11EdgeS005G015082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-98061877493 : Int) * (-98061877493 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9616131817452139965049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G015082P02AtanDown * q11EdgeS005G015082P02AtanDown) = N3.frac (9616131817452139965049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G015082P02AtanDown ^ 2) = (q11EdgeS005G015082P02AtanDown * q11EdgeS005G015082P02AtanDown) := pow_two q11EdgeS005G015082P02AtanDown
  have hBridge10 : (q11EdgeS005G015082P02AtanDown ^ 2) = N3.frac (9616131817452139965049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (92469991130615396496494344276060510941572401 : Int) * (9616131817452139965049 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (889203623870627895597887378319363540554535165889714244469243012649 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G015082P02AtanP2 * (q11EdgeS005G015082P02AtanDown ^ 2)) = N3.frac (889203623870627895597887378319363540554535165889714244469243012649) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (889203623870627895597887378319363540554535165889714244469243012649 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (889203623870627895597887378319363540554535165889714244469243012649 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G015082P02AtanP2 * (q11EdgeS005G015082P02AtanDown ^ 2)) = q11EdgeS005G015082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G015082P02AtanDown ^ 2) 2 q11EdgeS005G015082P02AtanP2 q11EdgeS005G015082P02AtanP3 q11EdgeS005G015082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_5a76b8d6588ba6ff : q11EdgeS005G015082P02AtanP4 = N3.frac (8550699259696090094044908895452860949707790703943706683262620827321903330527606324904801) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G015082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082P02AtanP4_exact : (q11EdgeS005G015082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G015082P02AtanP4 := by
  have hBridge1 : q11EdgeS005G015082P02AtanP4 = N3.frac (8550699259696090094044908895452860949707790703943706683262620827321903330527606324904801) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5a76b8d6588ba6ff
  have hBridge2 : q11EdgeS005G015082P02AtanP3 = N3.frac (889203623870627895597887378319363540554535165889714244469243012649) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_41914ef0d77e04dd
  have hBridge3 : q11EdgeS005G015082P02AtanDown = N3.frac (-98061877493) (1099511627776) := by simp only [q11EdgeS005G015082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-98061877493 : Int) * (-98061877493 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9616131817452139965049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G015082P02AtanDown * q11EdgeS005G015082P02AtanDown) = N3.frac (9616131817452139965049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G015082P02AtanDown ^ 2) = (q11EdgeS005G015082P02AtanDown * q11EdgeS005G015082P02AtanDown) := pow_two q11EdgeS005G015082P02AtanDown
  have hBridge10 : (q11EdgeS005G015082P02AtanDown ^ 2) = N3.frac (9616131817452139965049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (889203623870627895597887378319363540554535165889714244469243012649 : Int) * (9616131817452139965049 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (8550699259696090094044908895452860949707790703943706683262620827321903330527606324904801 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G015082P02AtanP3 * (q11EdgeS005G015082P02AtanDown ^ 2)) = N3.frac (8550699259696090094044908895452860949707790703943706683262620827321903330527606324904801) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8550699259696090094044908895452860949707790703943706683262620827321903330527606324904801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (8550699259696090094044908895452860949707790703943706683262620827321903330527606324904801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G015082P02AtanP3 * (q11EdgeS005G015082P02AtanDown ^ 2)) = q11EdgeS005G015082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G015082P02AtanDown ^ 2) 3 q11EdgeS005G015082P02AtanP3 q11EdgeS005G015082P02AtanP4 q11EdgeS005G015082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_e2a9780dfaeda9d0 : q11EdgeS005G015082P02AtanP5 = N3.frac (82224651212628030568267271005914003033188368785797842649481344150650886611838247413904405010625505062392300249) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G015082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082P02AtanP5_exact : (q11EdgeS005G015082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G015082P02AtanP5 := by
  have hBridge1 : q11EdgeS005G015082P02AtanP5 = N3.frac (82224651212628030568267271005914003033188368785797842649481344150650886611838247413904405010625505062392300249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e2a9780dfaeda9d0
  have hBridge2 : q11EdgeS005G015082P02AtanP4 = N3.frac (8550699259696090094044908895452860949707790703943706683262620827321903330527606324904801) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5a76b8d6588ba6ff
  have hBridge3 : q11EdgeS005G015082P02AtanDown = N3.frac (-98061877493) (1099511627776) := by simp only [q11EdgeS005G015082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-98061877493 : Int) * (-98061877493 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9616131817452139965049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G015082P02AtanDown * q11EdgeS005G015082P02AtanDown) = N3.frac (9616131817452139965049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G015082P02AtanDown ^ 2) = (q11EdgeS005G015082P02AtanDown * q11EdgeS005G015082P02AtanDown) := pow_two q11EdgeS005G015082P02AtanDown
  have hBridge10 : (q11EdgeS005G015082P02AtanDown ^ 2) = N3.frac (9616131817452139965049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8550699259696090094044908895452860949707790703943706683262620827321903330527606324904801 : Int) * (9616131817452139965049 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (82224651212628030568267271005914003033188368785797842649481344150650886611838247413904405010625505062392300249 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G015082P02AtanP4 * (q11EdgeS005G015082P02AtanDown ^ 2)) = N3.frac (82224651212628030568267271005914003033188368785797842649481344150650886611838247413904405010625505062392300249) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (82224651212628030568267271005914003033188368785797842649481344150650886611838247413904405010625505062392300249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (82224651212628030568267271005914003033188368785797842649481344150650886611838247413904405010625505062392300249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G015082P02AtanP4 * (q11EdgeS005G015082P02AtanDown ^ 2)) = q11EdgeS005G015082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G015082P02AtanDown ^ 2) 4 q11EdgeS005G015082P02AtanP4 q11EdgeS005G015082P02AtanP5 q11EdgeS005G015082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_cfb9b919e25778c0 : q11EdgeS005G015082P02AtanP6 = N3.frac (790683084704657087859007348488305307254381748439165761481481091178116928509609932277641524434494294620296524892763949631909573997201) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G015082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082P02AtanP6_exact : (q11EdgeS005G015082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G015082P02AtanP6 := by
  have hBridge1 : q11EdgeS005G015082P02AtanP6 = N3.frac (790683084704657087859007348488305307254381748439165761481481091178116928509609932277641524434494294620296524892763949631909573997201) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_cfb9b919e25778c0
  have hBridge2 : q11EdgeS005G015082P02AtanP5 = N3.frac (82224651212628030568267271005914003033188368785797842649481344150650886611838247413904405010625505062392300249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e2a9780dfaeda9d0
  have hBridge3 : q11EdgeS005G015082P02AtanDown = N3.frac (-98061877493) (1099511627776) := by simp only [q11EdgeS005G015082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-98061877493 : Int) * (-98061877493 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9616131817452139965049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G015082P02AtanDown * q11EdgeS005G015082P02AtanDown) = N3.frac (9616131817452139965049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G015082P02AtanDown ^ 2) = (q11EdgeS005G015082P02AtanDown * q11EdgeS005G015082P02AtanDown) := pow_two q11EdgeS005G015082P02AtanDown
  have hBridge10 : (q11EdgeS005G015082P02AtanDown ^ 2) = N3.frac (9616131817452139965049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (82224651212628030568267271005914003033188368785797842649481344150650886611838247413904405010625505062392300249 : Int) * (9616131817452139965049 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (790683084704657087859007348488305307254381748439165761481481091178116928509609932277641524434494294620296524892763949631909573997201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G015082P02AtanP5 * (q11EdgeS005G015082P02AtanDown ^ 2)) = N3.frac (790683084704657087859007348488305307254381748439165761481481091178116928509609932277641524434494294620296524892763949631909573997201) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (790683084704657087859007348488305307254381748439165761481481091178116928509609932277641524434494294620296524892763949631909573997201 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (790683084704657087859007348488305307254381748439165761481481091178116928509609932277641524434494294620296524892763949631909573997201 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G015082P02AtanP5 * (q11EdgeS005G015082P02AtanDown ^ 2)) = q11EdgeS005G015082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G015082P02AtanDown ^ 2) 5 q11EdgeS005G015082P02AtanP5 q11EdgeS005G015082P02AtanP6 q11EdgeS005G015082P02AtanP5_exact hBridge19
def q11EdgeS005G015082P02AtanSeries : QI := ⟨((-13752991168683508749824562206213710020140698552996113603812691402491384637460241854267963405479659280342551369501030584696257896034398173138689244529070162308717 : Rat) / (45045 * 2 ^ 520)), ((-13752991168542352262811806834852853078398955531363950695389431703446055879009244444348395507180152164990306162200972512224140835551373289080329160031935124476307 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS005G015082P02AtanShifted : QI := ⟨((2300620001278956126203062358349018181546915569233834786522922893540115538617285676407840554599785348638074569651341269707012704262555673523086743218081266894432329340375940899 : Rat) / (4295825958251953125 * 2 ^ 520)), ((2300620001292417857858372052826236833924340070951095554068161523085354410250545546597371946792211508708503981187906410707862368266848556376465253163624772949591649895526285533 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G015082P02AtanPositive : QI := ⟨((2300620001278956126203062358349018181546915569233834786522922893540115538617285676407840554599785348638074569651341269707012704262555673523086743218081266894432329340375940899 : Rat) / (4295825958251953125 * 2 ^ 520)), ((2300620001292417857858372052826236833924340070951095554068161523085354410250545546597371946792211508708503981187906410707862368266848556376465253163624772949591649895526285533 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G015082P02AtanValue : QI := ⟨((85776890549 : Rat) / 549755813888), ((42888445275 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_9cedd2cf216ac636 : q11EdgeS005G015082P02AtanSeries.lo = N3.frac (-13752991168683508749824562206213710020140698552996113603812691402491384637460241854267963405479659280342551369501030584696257896034398173138689244529070162308717) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G015082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_44dfaf3367cb66c3 : q11EdgeS005G015082P02AtanSeries.hi = N3.frac (-13752991168542352262811806834852853078398955531363950695389431703446055879009244444348395507180152164990306162200972512224140835551373289080329160031935124476307) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G015082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082P02AtanSeries_exact : atser q11EdgeS005G015082P02AtanRatio = q11EdgeS005G015082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G015082P02AtanRatio q11EdgeS005G015082P02AtanDown q11EdgeS005G015082P02AtanUp q11EdgeS005G015082P02AtanH0 q11EdgeS005G015082P02AtanP6 q11EdgeS005G015082P02AtanSeries
    q11EdgeS005G015082P02AtanDown_exact q11EdgeS005G015082P02AtanUp_exact q11EdgeS005G015082P02AtanH0_exact q11EdgeS005G015082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G015082P02AtanDown = N3.frac (-98061877493) (1099511627776) := by simp only [q11EdgeS005G015082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G015082P02AtanUp = N3.frac (-24515469373) (274877906944) := by simp only [q11EdgeS005G015082P02AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G015082P02AtanH0 = N3.frac (8923884788310049841469660500237517861483313176479071994303158960348758038029739601449873239645270724034857492764574569889533) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6e309e0c82b502ef
  have hBridge7 : q11EdgeS005G015082P02AtanP6 = N3.frac (790683084704657087859007348488305307254381748439165761481481091178116928509609932277641524434494294620296524892763949631909573997201) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_cfb9b919e25778c0
  have hInt8 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-98061877493 : Int) * 1 < (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge11 : q11EdgeS005G015082P02AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-98061877493 : Int) * (8923884788310049841469660500237517861483313176479071994303158960348758038029739601449873239645270724034857492764574569889533 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-875092896872906346054921919050592573935175999975643446983683567872625155279971359888068114806473568517125606117192845362770551588980769 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G015082P02AtanDown * q11EdgeS005G015082P02AtanH0) = N3.frac (-875092896872906346054921919050592573935175999975643446983683567872625155279971359888068114806473568517125606117192845362770551588980769) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G015082P02AtanDown) = N3.frac (98061877493) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-98061877493) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (98061877493 : Int) * (790683084704657087859007348488305307254381748439165761481481091178116928509609932277641524434494294620296524892763949631909573997201 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (77535867788095425436204116264046953783160907202896616865517056951304465285938808252226109632065145622462966775367843390971139088967342786897093 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G015082P02AtanDown) * q11EdgeS005G015082P02AtanP6) = N3.frac (77535867788095425436204116264046953783160907202896616865517056951304465285938808252226109632065145622462966775367843390971139088967342786897093) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (77535867788095425436204116264046953783160907202896616865517056951304465285938808252226109632065145622462966775367843390971139088967342786897093 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (77535867788095425436204116264046953783160907202896616865517056951304465285938808252226109632065145622462966775367843390971139088967342786897093 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G015082P02AtanDown) * q11EdgeS005G015082P02AtanP6) / (13 : Rat)) = N3.frac (77535867788095425436204116264046953783160907202896616865517056951304465285938808252226109632065145622462966775367843390971139088967342786897093) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-875092896872906346054921919050592573935175999975643446983683567872625155279971359888068114806473568517125606117192845362770551588980769 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (77535867788095425436204116264046953783160907202896616865517056951304465285938808252226109632065145622462966775367843390971139088967342786897093 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-13752991168683508749824562206213710020140698552996113603812691402491384637460241854267963405479659280342551369501030584696257896034398173138689244529070162308717 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G015082P02AtanDown * q11EdgeS005G015082P02AtanH0) - (((-q11EdgeS005G015082P02AtanDown) * q11EdgeS005G015082P02AtanP6) / (13 : Rat))) = N3.frac (-13752991168683508749824562206213710020140698552996113603812691402491384637460241854267963405479659280342551369501030584696257896034398173138689244529070162308717) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-875092896872906346054921919050592573935175999975643446983683567872625155279971359888068114806473568517125606117192845362770551588980769 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (77535867788095425436204116264046953783160907202896616865517056951304465285938808252226109632065145622462966775367843390971139088967342786897093 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-13752991168682971426260790704915437125614988707606396298725775328936506604255569314323531849538471353402801158041866916336504596879698743144802700843556965454227 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G015082P02AtanDown * q11EdgeS005G015082P02AtanH0) + (((-q11EdgeS005G015082P02AtanDown) * q11EdgeS005G015082P02AtanP6) / (13 : Rat))) = N3.frac (-13752991168682971426260790704915437125614988707606396298725775328936506604255569314323531849538471353402801158041866916336504596879698743144802700843556965454227) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-24515469373 : Int) * 1099511627776 - (-98061877493 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := by decide +kernel
  have hBridge44 : (q11EdgeS005G015082P02AtanUp - q11EdgeS005G015082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-13752991168682971426260790704915437125614988707606396298725775328936506604255569314323531849538471353402801158041866916336504596879698743144802700843556965454227 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-13752991168542352262811806834852853078398955531363950695389431703446055879009244444348395507180152164990306162200972512224140835551373289080329160031935124476307 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G015082P02AtanDown * q11EdgeS005G015082P02AtanH0) + (((-q11EdgeS005G015082P02AtanDown) * q11EdgeS005G015082P02AtanP6) / (13 : Rat))) + (q11EdgeS005G015082P02AtanUp - q11EdgeS005G015082P02AtanDown)) = N3.frac (-13752991168542352262811806834852853078398955531363950695389431703446055879009244444348395507180152164990306162200972512224140835551373289080329160031935124476307) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G015082P02AtanSeries.lo = N3.frac (-13752991168683508749824562206213710020140698552996113603812691402491384637460241854267963405479659280342551369501030584696257896034398173138689244529070162308717) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9cedd2cf216ac636
  have hBridge53 : q11EdgeS005G015082P02AtanSeries.hi = N3.frac (-13752991168542352262811806834852853078398955531363950695389431703446055879009244444348395507180152164990306162200972512224140835551373289080329160031935124476307) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_44dfaf3367cb66c3
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-13752991168683508749824562206213710020140698552996113603812691402491384637460241854267963405479659280342551369501030584696257896034398173138689244529070162308717 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-13752991168683508749824562206213710020140698552996113603812691402491384637460241854267963405479659280342551369501030584696257896034398173138689244529070162308717 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G015082P02AtanDown * q11EdgeS005G015082P02AtanH0) - (((-q11EdgeS005G015082P02AtanDown) * q11EdgeS005G015082P02AtanP6) / (13 : Rat))) = q11EdgeS005G015082P02AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-13752991168542352262811806834852853078398955531363950695389431703446055879009244444348395507180152164990306162200972512224140835551373289080329160031935124476307 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-13752991168542352262811806834852853078398955531363950695389431703446055879009244444348395507180152164990306162200972512224140835551373289080329160031935124476307 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G015082P02AtanDown * q11EdgeS005G015082P02AtanH0) + (((-q11EdgeS005G015082P02AtanDown) * q11EdgeS005G015082P02AtanP6) / (13 : Rat))) + (q11EdgeS005G015082P02AtanUp - q11EdgeS005G015082P02AtanDown)) = q11EdgeS005G015082P02AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_cdb6213419ccd08d : q11EdgeS005G015082P02AtanShifted.lo = N3.frac (2300620001278956126203062358349018181546915569233834786522922893540115538617285676407840554599785348638074569651341269707012704262555673523086743218081266894432329340375940899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G015082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0e977c8114bfeded : q11EdgeS005G015082P02AtanShifted.hi = N3.frac (2300620001292417857858372052826236833924340070951095554068161523085354410250545546597371946792211508708503981187906410707862368266848556376465253163624772949591649895526285533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G015082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082P02AtanShifted_exact : atanS q11EdgeS005G015082P02AtanReduced = q11EdgeS005G015082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G015082P02AtanReduced q11EdgeS005G015082P02AtanRatio q11EdgeS005G015082P02AtanIndex q11EdgeS005G015082P02AtanSeries q11EdgeS005G015082P02AtanShifted
    q11EdgeS005G015082P02AtanIndex_exact q11EdgeS005G015082P02AtanRatio_exact q11EdgeS005G015082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G015082P02AtanSeries.lo = N3.frac (-13752991168683508749824562206213710020140698552996113603812691402491384637460241854267963405479659280342551369501030584696257896034398173138689244529070162308717) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9cedd2cf216ac636
  have hBridge9 : q11EdgeS005G015082P02AtanSeries.hi = N3.frac (-13752991168542352262811806834852853078398955531363950695389431703446055879009244444348395507180152164990306162200972512224140835551373289080329160031935124476307) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_44dfaf3367cb66c3
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-13752991168683508749824562206213710020140698552996113603812691402491384637460241854267963405479659280342551369501030584696257896034398173138689244529070162308717 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (2300620001278956126203062358349018181546915569233834786522922893540115538617285676407840554599785348638074569651341269707012704262555673523086743218081266894432329340375940899 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G015082P02AtanSeries.lo) = N3.frac (2300620001278956126203062358349018181546915569233834786522922893540115538617285676407840554599785348638074569651341269707012704262555673523086743218081266894432329340375940899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-13752991168542352262811806834852853078398955531363950695389431703446055879009244444348395507180152164990306162200972512224140835551373289080329160031935124476307 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (2300620001292417857858372052826236833924340070951095554068161523085354410250545546597371946792211508708503981187906410707862368266848556376465253163624772949591649895526285533 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G015082P02AtanSeries.hi) = N3.frac (2300620001292417857858372052826236833924340070951095554068161523085354410250545546597371946792211508708503981187906410707862368266848556376465253163624772949591649895526285533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G015082P02AtanShifted.lo = N3.frac (2300620001278956126203062358349018181546915569233834786522922893540115538617285676407840554599785348638074569651341269707012704262555673523086743218081266894432329340375940899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cdb6213419ccd08d
  have hBridge21 : q11EdgeS005G015082P02AtanShifted.hi = N3.frac (2300620001292417857858372052826236833924340070951095554068161523085354410250545546597371946792211508708503981187906410707862368266848556376465253163624772949591649895526285533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0e977c8114bfeded
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (2300620001278956126203062358349018181546915569233834786522922893540115538617285676407840554599785348638074569651341269707012704262555673523086743218081266894432329340375940899 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (2300620001278956126203062358349018181546915569233834786522922893540115538617285676407840554599785348638074569651341269707012704262555673523086743218081266894432329340375940899 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G015082P02AtanSeries.lo) = q11EdgeS005G015082P02AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (2300620001292417857858372052826236833924340070951095554068161523085354410250545546597371946792211508708503981187906410707862368266848556376465253163624772949591649895526285533 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (2300620001292417857858372052826236833924340070951095554068161523085354410250545546597371946792211508708503981187906410707862368266848556376465253163624772949591649895526285533 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G015082P02AtanSeries.hi) = q11EdgeS005G015082P02AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G015082P02AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_7f8c86daaef670ef : q11EdgeS005G015082P02AtanPositive.lo = N3.frac (2300620001278956126203062358349018181546915569233834786522922893540115538617285676407840554599785348638074569651341269707012704262555673523086743218081266894432329340375940899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G015082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_834baf745c67e1d9 : q11EdgeS005G015082P02AtanPositive.hi = N3.frac (2300620001292417857858372052826236833924340070951095554068161523085354410250545546597371946792211508708503981187906410707862368266848556376465253163624772949591649895526285533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G015082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082P02AtanPositive_exact : atanP q11EdgeS005G015082P02AtanMagnitude = q11EdgeS005G015082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G015082P02AtanMagnitude q11EdgeS005G015082P02AtanReduced q11EdgeS005G015082P02AtanShifted q11EdgeS005G015082P02AtanPositive
    q11EdgeS005G015082P02AtanReduced_exact q11EdgeS005G015082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G015082P02AtanMagnitude = N3.frac (65632273002735029) (417227179750000000) := by simp only [q11EdgeS005G015082P02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (417227179750000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (65632273002735029 : Int) * 1 ≤ (1 : Int) * 417227179750000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G015082P02AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G015082P02AtanShifted.lo = N3.frac (2300620001278956126203062358349018181546915569233834786522922893540115538617285676407840554599785348638074569651341269707012704262555673523086743218081266894432329340375940899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cdb6213419ccd08d
  have hBridge10 : q11EdgeS005G015082P02AtanShifted.hi = N3.frac (2300620001292417857858372052826236833924340070951095554068161523085354410250545546597371946792211508708503981187906410707862368266848556376465253163624772949591649895526285533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0e977c8114bfeded
  have hBridge11 : q11EdgeS005G015082P02AtanPositive.lo = N3.frac (2300620001278956126203062358349018181546915569233834786522922893540115538617285676407840554599785348638074569651341269707012704262555673523086743218081266894432329340375940899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7f8c86daaef670ef
  have hBridge12 : q11EdgeS005G015082P02AtanPositive.hi = N3.frac (2300620001292417857858372052826236833924340070951095554068161523085354410250545546597371946792211508708503981187906410707862368266848556376465253163624772949591649895526285533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_834baf745c67e1d9
  have hInt13 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt14 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt15 : (2300620001278956126203062358349018181546915569233834786522922893540115538617285676407840554599785348638074569651341269707012704262555673523086743218081266894432329340375940899 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (2300620001278956126203062358349018181546915569233834786522922893540115538617285676407840554599785348638074569651341269707012704262555673523086743218081266894432329340375940899 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G015082P02AtanShifted.lo = q11EdgeS005G015082P02AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt19 : (2300620001292417857858372052826236833924340070951095554068161523085354410250545546597371946792211508708503981187906410707862368266848556376465253163624772949591649895526285533 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (2300620001292417857858372052826236833924340070951095554068161523085354410250545546597371946792211508708503981187906410707862368266848556376465253163624772949591649895526285533 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G015082P02AtanShifted.hi = q11EdgeS005G015082P02AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G015082P02AtanValue_exact : atanI q11EdgeS005G015082P02AtanArgument = q11EdgeS005G015082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G015082P02AtanArgument q11EdgeS005G015082P02AtanMagnitude q11EdgeS005G015082P02AtanPositive q11EdgeS005G015082P02AtanValue
    q11EdgeS005G015082P02AtanMagnitude_exact q11EdgeS005G015082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G015082P02AtanArgument = N3.frac (65632273002735029) (417227179750000000) := by simp only [q11EdgeS005G015082P02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (417227179750000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 417227179750000000 ≤ (65632273002735029 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G015082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G015082P02AtanPositive.lo = N3.frac (2300620001278956126203062358349018181546915569233834786522922893540115538617285676407840554599785348638074569651341269707012704262555673523086743218081266894432329340375940899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7f8c86daaef670ef
  have hBridge10 : q11EdgeS005G015082P02AtanPositive.hi = N3.frac (2300620001292417857858372052826236833924340070951095554068161523085354410250545546597371946792211508708503981187906410707862368266848556376465253163624772949591649895526285533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_834baf745c67e1d9
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (171553781098 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (2300620001278956126203062358349018181546915569233834786522922893540115538617285676407840554599785348638074569651341269707012704262555673523086743218081266894432329340375940899 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 10482137657046881623662820519860574702927101929364112214992411689351818731250311041652943521155148398371225046933085132684009688688176616919415525977907968516075137647062810624 rfl
  have hInt13 : (2300620001278956126203062358349018181546915569233834786522922893540115538617285676407840554599785348638074569651341269707012704262555673523086743218081266894432329340375940899 : Int) * 1099511627776 < ((171553781098 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 4262850336221289429811592469499345678232762167036873129235074278237215954654545490818746609726886877514944021719509207177009443422764136089302826548436223483924862352937189375 rfl
  have hBridge14 : (rdn q11EdgeS005G015082P02AtanPositive.lo) = N3.frac (171553781098) 1099511627776 := root129_rdn_cert (171553781098 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((171553781100 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (2300620001292417857858372052826236833924340070951095554068161523085354410250545546597371946792211508708503981187906410707862368266848556376465253163624772949591649895526285533 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 10538480148791979698228325355071760519458331672491604160405964101997855618655573173327198067996090204359587503983662661245732434547120875192642633185900763127606546583789764607 rfl
  have hInt17 : (2300620001292417857858372052826236833924340070951095554068161523085354410250545546597371946792211508708503981187906410707862368266848556376465253163624772949591649895526285533 : Int) * 1099511627776 ≤ (171553781100 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 4206507844476191355246087634288159861701532423909381183821521865591179067249283359144492062885945071526581564668931678615286697563819877816075719340443428872393453416210235392 rfl
  have hBridge18 : (rup q11EdgeS005G015082P02AtanPositive.hi) = N3.frac (171553781100) 1099511627776 := root129_rup_cert (171553781100 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G015082P02AtanValue.lo = N3.frac (85776890549) (549755813888) := by simp only [q11EdgeS005G015082P02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G015082P02AtanValue.hi = N3.frac (42888445275) (274877906944) := by simp only [q11EdgeS005G015082P02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (171553781098 : Int) * 549755813888 = (85776890549 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G015082P02AtanPositive.lo) = q11EdgeS005G015082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (171553781100 : Int) * 274877906944 = (42888445275 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G015082P02AtanPositive.hi) = q11EdgeS005G015082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G015082P02 : EV := ⟨⟨((12959820179 : Rat) / 1099511627776), ((6479910091 : Rat) / 549755813888)⟩, ⟨((172114919379 : Rat) / 2199023255552), ((172114919381 : Rat) / 2199023255552)⟩, ⟨((85776890549 : Rat) / 549755813888), ((42888445275 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS005G015082P02AtU_exact : edge q11EdgeS005G015082P02U q11EdgeS005G015082Y = q11EdgeS005G015082P02 := by
  refine q11Edge082_exact q11EdgeS005G015082P02U q11EdgeS005G015082Y q11EdgeS005G015082P02LogArgument q11EdgeS005G015082P02AtanArgument q11EdgeS005G015082P02LogValue q11EdgeS005G015082P02AtanValue q11EdgeS005G015082P02
    q11EdgeS005G015082P02LogArgument_exact q11EdgeS005G015082P02AtanArgument_exact q11EdgeS005G015082P02LogValue_exact q11EdgeS005G015082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G015082P02U = N3.frac (65632273002735029) (390560945858605000) := by simp only [q11EdgeS005G015082P02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 390560945858605000 ≤ (65632273002735029 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G015082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (78112189171721 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 78112189171721 ≤ (83445435950000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G015082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G015082P02LogValue.lo = N3.frac (172114919379) (1099511627776) := by simp only [q11EdgeS005G015082P02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G015082P02LogValue.hi = N3.frac (172114919381) (1099511627776) := by simp only [q11EdgeS005G015082P02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (172114919379 : Int) * (2199023255552 : Int) = (172114919379 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082P02LogValue.lo) = N3.frac (172114919379) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (172114919381 : Int) * (2199023255552 : Int) = (172114919381 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082P02LogValue.hi) = N3.frac (172114919381) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G015082P02AtanValue.lo = N3.frac (85776890549) (549755813888) := by simp only [q11EdgeS005G015082P02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G015082P02AtanValue.hi = N3.frac (42888445275) (274877906944) := by simp only [q11EdgeS005G015082P02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((172114919379 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-2026908336173 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082P02LogValue.lo) - (1 : Rat)) = N3.frac (-2026908336173) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (390560945858605000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (858852602653457978973224960000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (65632273002735029 : Int) * (-2026908336173 : Int) * (858852602653457978973224960000 : Int) = (-133030601271225764308774904017 : Int) * 390560945858605000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G015082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082P02LogValue.lo) - (1 : Rat))) = N3.frac (-133030601271225764308774904017) (858852602653457978973224960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (78112189171721 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (2683914383292056184291328 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (83445435950000 : Int) * (85776890549 : Int) * (2683914383292056184291328 : Int) = (447355626643546239784375 : Int) * 78112189171721 * 549755813888 := by decide +kernel
  have hBridge52 : (q11EdgeS005G015082Y * q11EdgeS005G015082P02AtanValue.lo) = N3.frac (447355626643546239784375) (2683914383292056184291328) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (858852602653457978973224960000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2683914383292056184291328 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (858852602653457978973224960000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-133030601271225764308774904017 : Int) * 2683914383292056184291328 + (447355626643546239784375 : Int) * 858852602653457978973224960000) * (858852602653457978973224960000 : Int) = (10123199254709032422225095983 : Int) * 858852602653457978973224960000 * 2683914383292056184291328 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G015082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G015082Y * q11EdgeS005G015082P02AtanValue.lo)) = N3.frac (10123199254709032422225095983) (858852602653457978973224960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((172114919381 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-2026908336171 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082P02LogValue.hi) - (1 : Rat)) = N3.frac (-2026908336171) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (390560945858605000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (858852602653457978973224960000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (65632273002735029 : Int) * (-2026908336171 : Int) * (858852602653457978973224960000 : Int) = (-133030601271094499762769433959 : Int) * 390560945858605000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G015082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082P02LogValue.hi) - (1 : Rat))) = N3.frac (-133030601271094499762769433959) (858852602653457978973224960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (78112189171721 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (1341957191646028092145664 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (83445435950000 : Int) * (42888445275 : Int) * (1341957191646028092145664 : Int) = (223677813324380789765625 : Int) * 78112189171721 * 274877906944 := by decide +kernel
  have hBridge72 : (q11EdgeS005G015082Y * q11EdgeS005G015082P02AtanValue.hi) = N3.frac (223677813324380789765625) (1341957191646028092145664) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (858852602653457978973224960000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1341957191646028092145664 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (858852602653457978973224960000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-133030601271094499762769433959 : Int) * 1341957191646028092145664 + (223677813324380789765625 : Int) * 858852602653457978973224960000) * (858852602653457978973224960000 : Int) = (10123199256509205687230566041 : Int) * 858852602653457978973224960000 * 1341957191646028092145664 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G015082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G015082Y * q11EdgeS005G015082P02AtanValue.hi)) = N3.frac (10123199256509205687230566041) (858852602653457978973224960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (858852602653457978973224960000 : Nat) := by decide +kernel
  have hInt79 : (12959820179 : Int) * 858852602653457978973224960000 ≤ (10123199254709032422225095983 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (10123199254709032422225095983 : Int) * 1099511627776 < ((12959820179 : Int)+1) * 858852602653457978973224960000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G015082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G015082Y * q11EdgeS005G015082P02AtanValue.lo))) = N3.frac (12959820179) 1099511627776 := root129_rdn_cert (12959820179 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (858852602653457978973224960000 : Nat) := by decide +kernel
  have hInt83 : ((12959820182 : Int)-1) * 858852602653457978973224960000 < (10123199256509205687230566041 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (10123199256509205687230566041 : Int) * 1099511627776 ≤ (12959820182 : Int) * 858852602653457978973224960000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G015082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G015082Y * q11EdgeS005G015082P02AtanValue.hi))) = N3.frac (12959820182) 1099511627776 := root129_rup_cert (12959820182 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G015082P02.g.lo = N3.frac (12959820179) (1099511627776) := by simp only [q11EdgeS005G015082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (12959820179 : Int) * 1099511627776 = (12959820179 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G015082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G015082Y * q11EdgeS005G015082P02AtanValue.lo))) = q11EdgeS005G015082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G015082P02.g.hi = N3.frac (6479910091) (549755813888) := by simp only [q11EdgeS005G015082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (12959820182 : Int) * 549755813888 = (6479910091 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G015082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G015082Y * q11EdgeS005G015082P02AtanValue.hi))) = q11EdgeS005G015082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G015082P02.l.lo = N3.frac (172114919379) (2199023255552) := by simp only [q11EdgeS005G015082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (172114919379 : Int) * 2199023255552 = (172114919379 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082P02LogValue.lo) = q11EdgeS005G015082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G015082P02.l.hi = N3.frac (172114919381) (2199023255552) := by simp only [q11EdgeS005G015082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (172114919381 : Int) * 2199023255552 = (172114919381 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082P02LogValue.hi) = q11EdgeS005G015082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G015082P02.a.lo = N3.frac (85776890549) (549755813888) := by simp only [q11EdgeS005G015082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (85776890549 : Int) * 549755813888 = (85776890549 : Int) * 549755813888 := by decide +kernel
  have hBridge110 : q11EdgeS005G015082P02AtanValue.lo = q11EdgeS005G015082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G015082P02.a.hi = N3.frac (42888445275) (274877906944) := by simp only [q11EdgeS005G015082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (42888445275 : Int) * 274877906944 = (42888445275 : Int) * 274877906944 := by decide +kernel
  have hBridge115 : q11EdgeS005G015082P02AtanValue.hi = q11EdgeS005G015082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G015082P02_exact : edge (q11EdgeS005G015082X - pinnedEdge 2) q11EdgeS005G015082Y = q11EdgeS005G015082P02 := by
  rw [q11EdgeS005G015082P02U_exact]
  exact q11EdgeS005G015082P02AtU_exact

end Li2Lean.P0.Q11Data
end
