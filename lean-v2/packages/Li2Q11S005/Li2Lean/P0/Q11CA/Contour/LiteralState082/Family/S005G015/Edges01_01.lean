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

def q11EdgeS005G015082P01U : Rat := ((57226195617530327 : Rat) / 195280472929302500)
def q11EdgeS005G015082P01LogArgument : Rat := ((46794467345390549719600234764726929 : Rat) / 38134463107492046525163136506250000)
def q11EdgeS005G015082P01AtanArgument : Rat := ((57226195617530327 : Rat) / 208613589875000000)
theorem q11EdgeS005G015082P01U_exact : q11EdgeS005G015082X - pinnedEdge 1 = q11EdgeS005G015082P01U := by
  have hBridge1 : q11EdgeS005G015082X = N3.frac (260912745932037529) (390560945858605000) := by simp only [q11EdgeS005G015082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (390560945858605000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (195280472929302500 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((260912745932037529 : Int) * 32 - (12 : Int) * 390560945858605000) * (195280472929302500 : Int) = (57226195617530327 : Int) * 390560945858605000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G015082X - pinnedEdge 1) = N3.frac (57226195617530327) (195280472929302500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G015082P01U = N3.frac (57226195617530327) (195280472929302500) := by simp only [q11EdgeS005G015082P01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (195280472929302500 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (195280472929302500 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (57226195617530327 : Int) * 195280472929302500 = (57226195617530327 : Int) * 195280472929302500 := by decide +kernel
  have hBridge12 : (q11EdgeS005G015082X - pinnedEdge 1) = q11EdgeS005G015082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G015082P01LogArgument_exact : q11EdgeS005G015082P01U ^ 2 + q11EdgeS005G015082Y ^ 2 = q11EdgeS005G015082P01LogArgument := by
  have hBridge1 : q11EdgeS005G015082P01U = N3.frac (57226195617530327) (195280472929302500) := by simp only [q11EdgeS005G015082P01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (195280472929302500 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (195280472929302500 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (38134463107492046525163136506250000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (57226195617530327 : Int) * (57226195617530327 : Int) * (38134463107492046525163136506250000 : Int) = (3274837464855847203975234764726929 : Int) * 195280472929302500 * 195280472929302500 := by decide +kernel
  have hBridge6 : (q11EdgeS005G015082P01U * q11EdgeS005G015082P01U) = N3.frac (3274837464855847203975234764726929) (38134463107492046525163136506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082P01U ^ 2) = (q11EdgeS005G015082P01U * q11EdgeS005G015082P01U) := pow_two q11EdgeS005G015082P01U
  have hBridge8 : (q11EdgeS005G015082P01U ^ 2) = N3.frac (3274837464855847203975234764726929) (38134463107492046525163136506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G015082Y = N3.frac (83445435950000) (78112189171721) := by simp only [q11EdgeS005G015082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (78112189171721 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (78112189171721 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6101514097198727444026101841 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (83445435950000 : Int) * (83445435950000 : Int) * (6101514097198727444026101841 : Int) = (6963140780885552402500000000 : Int) * 78112189171721 * 78112189171721 := by decide +kernel
  have hBridge14 : (q11EdgeS005G015082Y * q11EdgeS005G015082Y) = N3.frac (6963140780885552402500000000) (6101514097198727444026101841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G015082Y ^ 2) = (q11EdgeS005G015082Y * q11EdgeS005G015082Y) := pow_two q11EdgeS005G015082Y
  have hBridge16 : (q11EdgeS005G015082Y ^ 2) = N3.frac (6963140780885552402500000000) (6101514097198727444026101841) := hBridge15.trans hBridge14
  have hInt17 : (38134463107492046525163136506250000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (6101514097198727444026101841 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (38134463107492046525163136506250000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((3274837464855847203975234764726929 : Int) * 6101514097198727444026101841 + (6963140780885552402500000000 : Int) * 38134463107492046525163136506250000) * (38134463107492046525163136506250000 : Int) = (46794467345390549719600234764726929 : Int) * 38134463107492046525163136506250000 * 6101514097198727444026101841 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G015082P01U ^ 2) + (q11EdgeS005G015082Y ^ 2)) = N3.frac (46794467345390549719600234764726929) (38134463107492046525163136506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G015082P01LogArgument = N3.frac (46794467345390549719600234764726929) (38134463107492046525163136506250000) := by simp only [q11EdgeS005G015082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (38134463107492046525163136506250000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (38134463107492046525163136506250000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (46794467345390549719600234764726929 : Int) * 38134463107492046525163136506250000 = (46794467345390549719600234764726929 : Int) * 38134463107492046525163136506250000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G015082P01U ^ 2) + (q11EdgeS005G015082Y ^ 2)) = q11EdgeS005G015082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G015082P01AtanArgument_exact : q11EdgeS005G015082P01U / q11EdgeS005G015082Y = q11EdgeS005G015082P01AtanArgument := by
  have hBridge1 : q11EdgeS005G015082P01U = N3.frac (57226195617530327) (195280472929302500) := by simp only [q11EdgeS005G015082P01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G015082Y = N3.frac (83445435950000) (78112189171721) := by simp only [q11EdgeS005G015082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (195280472929302500 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (78112189171721 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (208613589875000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (83445435950000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (57226195617530327 : Int) * 78112189171721 * (208613589875000000 : Int) = (57226195617530327 : Int) * 195280472929302500 * (83445435950000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G015082P01U / q11EdgeS005G015082Y) = N3.frac (57226195617530327) (208613589875000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G015082P01AtanArgument = N3.frac (57226195617530327) (208613589875000000) := by simp only [q11EdgeS005G015082P01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (208613589875000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (208613589875000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (57226195617530327 : Int) * 208613589875000000 = (57226195617530327 : Int) * 208613589875000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G015082P01U / q11EdgeS005G015082Y) = q11EdgeS005G015082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G015082P01LogK : Int := 0
def q11EdgeS005G015082P01LogDown : Rat := ((1349201136431 : Rat) / 1099511627776)
def q11EdgeS005G015082P01LogUp : Rat := ((84325071027 : Rat) / 68719476736)
def q11EdgeS005G015082P01LogY : Rat := ((249689508655 : Rat) / 2448712764207)
theorem q11EdgeS005G015082P01LogK_exact : logRed q11EdgeS005G015082P01LogArgument = q11EdgeS005G015082P01LogK := by
  have hBridge1 : q11EdgeS005G015082P01LogArgument = N3.frac (46794467345390549719600234764726929) (38134463107492046525163136506250000) := by simp only [q11EdgeS005G015082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (38134463107492046525163136506250000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (6395826444817725122073142278181169 : Int) * 46794467345390549719600234764726929 + (-7848262892155647530197733843164332 : Int) * 38134463107492046525163136506250000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G015082P01LogArgument.num = (46794467345390549719600234764726929 : Int) ∧ q11EdgeS005G015082P01LogArgument.den = (38134463107492046525163136506250000 : Nat) := N3.canonical hInt2 (6395826444817725122073142278181169) (-7848262892155647530197733843164332) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 115 ≤ 46794467345390549719600234764726929 := by decide +kernel
  have hInt6 : (46794467345390549719600234764726929 : Nat) < 2 ^ (115 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 46794467345390549719600234764726929 = 115 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 114 ≤ 38134463107492046525163136506250000 := by decide +kernel
  have hInt9 : (38134463107492046525163136506250000 : Nat) < 2 ^ (114 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 38134463107492046525163136506250000 = 114 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (38134463107492046525163136506250000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (76268926214984093050326273012500000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (46794467345390549719600234764726929 : Int) * 1 * (76268926214984093050326273012500000 : Int) = (46794467345390549719600234764726929 : Int) * 38134463107492046525163136506250000 * (2 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G015082P01LogArgument / pow2z (1 : Int)) = N3.frac (46794467345390549719600234764726929) (76268926214984093050326273012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (76268926214984093050326273012500000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (46794467345390549719600234764726929 : Int) * 3 ≤ (4 : Int) * 76268926214984093050326273012500000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G015082P01LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (76268926214984093050326273012500000 : Int) := by decide +kernel
  have hInt44 : 0 < (3 : Int) := by decide +kernel
  have hInt45 : (46794467345390549719600234764726929 : Int) * 3 < (2 : Int) * 76268926214984093050326273012500000 := by decide +kernel
  have hBridge46 : (q11EdgeS005G015082P01LogArgument / pow2z (1 : Int)) < ((2 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge38] using N3.lt hInt43 hInt44 hInt45
  have hInt47 : (115 : Int) - 114 = 1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G015082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G015082P01LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 46794467345390549719600234764726929 : Int) - (Nat.log2 38134463107492046525163136506250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_lower q11EdgeS005G015082P01LogArgument 1 he hBridge42 hBridge46
theorem q11EdgeS005G015082P01LogDown_exact : rdn (q11EdgeS005G015082P01LogArgument / pow2z q11EdgeS005G015082P01LogK) = q11EdgeS005G015082P01LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G015082P01LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G015082P01LogK]
  have hBridge8 : pow2z q11EdgeS005G015082P01LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G015082P01LogArgument = N3.frac (46794467345390549719600234764726929) (38134463107492046525163136506250000) := by simp only [q11EdgeS005G015082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (38134463107492046525163136506250000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (38134463107492046525163136506250000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (46794467345390549719600234764726929 : Int) * 1 * (38134463107492046525163136506250000 : Int) = (46794467345390549719600234764726929 : Int) * 38134463107492046525163136506250000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G015082P01LogArgument / pow2z q11EdgeS005G015082P01LogK) = N3.frac (46794467345390549719600234764726929) (38134463107492046525163136506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (38134463107492046525163136506250000 : Nat) := by decide +kernel
  have hInt17 : (1349201136431 : Int) * 38134463107492046525163136506250000 ≤ (46794467345390549719600234764726929 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (46794467345390549719600234764726929 : Int) * 1099511627776 < ((1349201136431 : Int)+1) * 38134463107492046525163136506250000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G015082P01LogArgument / pow2z q11EdgeS005G015082P01LogK)) = N3.frac (1349201136431) 1099511627776 := root129_rdn_cert (1349201136431 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G015082P01LogDown = N3.frac (1349201136431) (1099511627776) := by simp only [q11EdgeS005G015082P01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1349201136431 : Int) * 1099511627776 = (1349201136431 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G015082P01LogArgument / pow2z q11EdgeS005G015082P01LogK)) = q11EdgeS005G015082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G015082P01LogUp_exact : rup (q11EdgeS005G015082P01LogArgument / pow2z q11EdgeS005G015082P01LogK) = q11EdgeS005G015082P01LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G015082P01LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G015082P01LogK]
  have hBridge8 : pow2z q11EdgeS005G015082P01LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G015082P01LogArgument = N3.frac (46794467345390549719600234764726929) (38134463107492046525163136506250000) := by simp only [q11EdgeS005G015082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (38134463107492046525163136506250000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (38134463107492046525163136506250000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (46794467345390549719600234764726929 : Int) * 1 * (38134463107492046525163136506250000 : Int) = (46794467345390549719600234764726929 : Int) * 38134463107492046525163136506250000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G015082P01LogArgument / pow2z q11EdgeS005G015082P01LogK) = N3.frac (46794467345390549719600234764726929) (38134463107492046525163136506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (38134463107492046525163136506250000 : Nat) := by decide +kernel
  have hInt17 : ((1349201136432 : Int)-1) * 38134463107492046525163136506250000 < (46794467345390549719600234764726929 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (46794467345390549719600234764726929 : Int) * 1099511627776 ≤ (1349201136432 : Int) * 38134463107492046525163136506250000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G015082P01LogArgument / pow2z q11EdgeS005G015082P01LogK)) = N3.frac (1349201136432) 1099511627776 := root129_rup_cert (1349201136432 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G015082P01LogUp = N3.frac (84325071027) (68719476736) := by simp only [q11EdgeS005G015082P01LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1349201136432 : Int) * 68719476736 = (84325071027 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G015082P01LogArgument / pow2z q11EdgeS005G015082P01LogK)) = q11EdgeS005G015082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G015082P01LogY_exact : logCoordinate q11EdgeS005G015082P01LogDown = q11EdgeS005G015082P01LogY := by
  have hBridge1 : q11EdgeS005G015082P01LogDown = N3.frac (1349201136431) (1099511627776) := by simp only [q11EdgeS005G015082P01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1349201136431 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (249689508655 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G015082P01LogDown - (1 : Rat)) = N3.frac (249689508655) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((1349201136431 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2448712764207 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G015082P01LogDown + (1 : Rat)) = N3.frac (2448712764207) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2448712764207 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2448712764207 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (249689508655 : Int) * 1099511627776 * (2448712764207 : Int) = (249689508655 : Int) * 1099511627776 * (2448712764207 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G015082P01LogDown - (1 : Rat)) / (q11EdgeS005G015082P01LogDown + (1 : Rat))) = N3.frac (249689508655) (2448712764207) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G015082P01LogDown = ((q11EdgeS005G015082P01LogDown - (1 : Rat)) / (q11EdgeS005G015082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G015082P01LogDown = N3.frac (249689508655) (2448712764207) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G015082P01LogY = N3.frac (249689508655) (2448712764207) := by simp only [q11EdgeS005G015082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2448712764207 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2448712764207 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (249689508655 : Int) * 2448712764207 = (249689508655 : Int) * 2448712764207 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G015082P01LogDown = q11EdgeS005G015082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G015082P01LogH0 : Rat := ((598937050023080210116940420190765721700358693009390399515010359053921503303712642388896606155372949721133071825944401732933148 : Rat) / 596855466293716030427588331538082513630160271338835676001739265400500265621610921439916891541080933602902187323723404134632173)
def q11EdgeS005G015082P01LogH1 : Rat := ((33388222201376212685178871418528937143141498109102084405293419823818996653444647333439652861850344399 : Rat) / 99539048641123130609429652142470179302084085343946640494822078938247376952696047582351735085493379277)
def q11EdgeS005G015082P01LogH2 : Rat := ((16724662787069803164080498992580690567094862765499228958497345980321072535648 : Rat) / 83001855255725189802953659573630163929366212959007273781999027545995187008865)
def q11EdgeS005G015082P01LogH3 : Rat := ((398723341108975419751146143040533711767818913285111 : Rat) / 2768484557545243208959823910271751897916738915649677)
def q11EdgeS005G015082P01LogH4 : Rat := ((7391026652676059162545396 : Rat) / 65958136217493154583727339)
def q11EdgeS005G015082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G015082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G015082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G015082P01LogP1 : Rat := ((62344850732375319909025 : Rat) / 5996194201590286780338849)
def q11EdgeS005G015082P01LogP2 : Rat := ((3886880412842159463233963754346710534276450625 : Rat) / 35954344903184976739737972860672102570347258644801)
def q11EdgeS005G015082P01LogP3 : Rat := ((242326979153237791214801685988869498543248838684425754092774904390625 : Rat) / 215589234430455038449230284606831594621730423270148763070127344275312174049)
def q11EdgeS005G015082P01LogP4 : Rat := ((15107839343736035987558288341290936013125299411468720416213565068619554343713192448062890625 : Rat) / 1292714917417183514408177300551560770156936173298008318114572453743472427957091527043529027084329601)
def q11EdgeS005G015082P01LogP5 : Rat := ((941895988773930275741757020517663780734998016876328106816913953024901888231686414812289057534366468646853525390625 : Rat) / 7751369692126182213345303006988084592599484043361502285736873576629873579501440538180738851182869267570158276931472780969249)
def q11EdgeS005G015082P01LogP6 : Rat := ((58722364825533743050913085955969899188620573239061689727084230933952142727929996264355062354546714189499842475770035197189609902587890625 : Rat) / 46478718002309700206711750022305951967171630267544339294118670480877437799605235427804100762542781712152940690888060385464261923640984891586869054401)
theorem q11EdgeS005G015082P01LogH6_exact : hsum (q11EdgeS005G015082P01LogY ^ 2) 6 0 = q11EdgeS005G015082P01LogH6 := by
  have hBridge1 : q11EdgeS005G015082P01LogY = N3.frac (249689508655) (2448712764207) := by simp only [q11EdgeS005G015082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2448712764207 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2448712764207 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5996194201590286780338849 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (249689508655 : Int) * (249689508655 : Int) * (5996194201590286780338849 : Int) = (62344850732375319909025 : Int) * 2448712764207 * 2448712764207 := by decide +kernel
  have hBridge6 : (q11EdgeS005G015082P01LogY * q11EdgeS005G015082P01LogY) = N3.frac (62344850732375319909025) (5996194201590286780338849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082P01LogY ^ 2) = (q11EdgeS005G015082P01LogY * q11EdgeS005G015082P01LogY) := pow_two q11EdgeS005G015082P01LogY
  have hBridge8 : (q11EdgeS005G015082P01LogY ^ 2) = N3.frac (62344850732375319909025) (5996194201590286780338849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G015082P01LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G015082P01LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G015082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G015082P01LogH5_exact : hsum (q11EdgeS005G015082P01LogY ^ 2) 5 1 = q11EdgeS005G015082P01LogH5 := by
  have hBridge1 : q11EdgeS005G015082P01LogY = N3.frac (249689508655) (2448712764207) := by simp only [q11EdgeS005G015082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2448712764207 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2448712764207 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5996194201590286780338849 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (249689508655 : Int) * (249689508655 : Int) * (5996194201590286780338849 : Int) = (62344850732375319909025 : Int) * 2448712764207 * 2448712764207 := by decide +kernel
  have hBridge6 : (q11EdgeS005G015082P01LogY * q11EdgeS005G015082P01LogY) = N3.frac (62344850732375319909025) (5996194201590286780338849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082P01LogY ^ 2) = (q11EdgeS005G015082P01LogY * q11EdgeS005G015082P01LogY) := pow_two q11EdgeS005G015082P01LogY
  have hBridge8 : (q11EdgeS005G015082P01LogY ^ 2) = N3.frac (62344850732375319909025) (5996194201590286780338849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G015082P01LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G015082P01LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G015082P01LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G015082P01LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5996194201590286780338849 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (62344850732375319909025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5996194201590286780338849 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G015082P01LogY ^ 2) * q11EdgeS005G015082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G015082P01LogY ^ 2) * q11EdgeS005G015082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G015082P01LogY ^ 2) * q11EdgeS005G015082P01LogH6)) = q11EdgeS005G015082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G015082P01LogY ^ 2) 5 0 q11EdgeS005G015082P01LogH6 q11EdgeS005G015082P01LogH5 q11EdgeS005G015082P01LogH6_exact hBridge32
theorem q11EdgeS005G015082P01LogH4_exact : hsum (q11EdgeS005G015082P01LogY ^ 2) 4 2 = q11EdgeS005G015082P01LogH4 := by
  have hBridge1 : q11EdgeS005G015082P01LogY = N3.frac (249689508655) (2448712764207) := by simp only [q11EdgeS005G015082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2448712764207 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2448712764207 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5996194201590286780338849 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (249689508655 : Int) * (249689508655 : Int) * (5996194201590286780338849 : Int) = (62344850732375319909025 : Int) * 2448712764207 * 2448712764207 := by decide +kernel
  have hBridge6 : (q11EdgeS005G015082P01LogY * q11EdgeS005G015082P01LogY) = N3.frac (62344850732375319909025) (5996194201590286780338849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082P01LogY ^ 2) = (q11EdgeS005G015082P01LogY * q11EdgeS005G015082P01LogY) := pow_two q11EdgeS005G015082P01LogY
  have hBridge8 : (q11EdgeS005G015082P01LogY ^ 2) = N3.frac (62344850732375319909025) (5996194201590286780338849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G015082P01LogH4 = N3.frac (7391026652676059162545396) (65958136217493154583727339) := by simp only [q11EdgeS005G015082P01LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G015082P01LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G015082P01LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5996194201590286780338849 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (65958136217493154583727339 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (62344850732375319909025 : Int) * (1 : Int) * (65958136217493154583727339 : Int) = (62344850732375319909025 : Int) * 5996194201590286780338849 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G015082P01LogY ^ 2) * q11EdgeS005G015082P01LogH5) = N3.frac (62344850732375319909025) (65958136217493154583727339) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (65958136217493154583727339 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (65958136217493154583727339 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 65958136217493154583727339 + (62344850732375319909025 : Int) * 9) * (65958136217493154583727339 : Int) = (7391026652676059162545396 : Int) * 9 * 65958136217493154583727339 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G015082P01LogY ^ 2) * q11EdgeS005G015082P01LogH5)) = N3.frac (7391026652676059162545396) (65958136217493154583727339) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (65958136217493154583727339 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (65958136217493154583727339 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (7391026652676059162545396 : Int) * 65958136217493154583727339 = (7391026652676059162545396 : Int) * 65958136217493154583727339 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G015082P01LogY ^ 2) * q11EdgeS005G015082P01LogH5)) = q11EdgeS005G015082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G015082P01LogY ^ 2) 4 1 q11EdgeS005G015082P01LogH5 q11EdgeS005G015082P01LogH4 q11EdgeS005G015082P01LogH5_exact hBridge32
theorem q11EdgeS005G015082P01LogH3_exact : hsum (q11EdgeS005G015082P01LogY ^ 2) 3 3 = q11EdgeS005G015082P01LogH3 := by
  have hBridge1 : q11EdgeS005G015082P01LogY = N3.frac (249689508655) (2448712764207) := by simp only [q11EdgeS005G015082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2448712764207 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2448712764207 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5996194201590286780338849 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (249689508655 : Int) * (249689508655 : Int) * (5996194201590286780338849 : Int) = (62344850732375319909025 : Int) * 2448712764207 * 2448712764207 := by decide +kernel
  have hBridge6 : (q11EdgeS005G015082P01LogY * q11EdgeS005G015082P01LogY) = N3.frac (62344850732375319909025) (5996194201590286780338849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082P01LogY ^ 2) = (q11EdgeS005G015082P01LogY * q11EdgeS005G015082P01LogY) := pow_two q11EdgeS005G015082P01LogY
  have hBridge8 : (q11EdgeS005G015082P01LogY ^ 2) = N3.frac (62344850732375319909025) (5996194201590286780338849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G015082P01LogH3 = N3.frac (398723341108975419751146143040533711767818913285111) (2768484557545243208959823910271751897916738915649677) := by simp only [q11EdgeS005G015082P01LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G015082P01LogH4 = N3.frac (7391026652676059162545396) (65958136217493154583727339) := by simp only [q11EdgeS005G015082P01LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5996194201590286780338849 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (65958136217493154583727339 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (395497793935034744137117701467393128273819845092811 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (62344850732375319909025 : Int) * (7391026652676059162545396 : Int) * (395497793935034744137117701467393128273819845092811 : Int) = (460792453420096516289777367591511927714152598900 : Int) * 5996194201590286780338849 * 65958136217493154583727339 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G015082P01LogY ^ 2) * q11EdgeS005G015082P01LogH4) = N3.frac (460792453420096516289777367591511927714152598900) (395497793935034744137117701467393128273819845092811) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (395497793935034744137117701467393128273819845092811 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2768484557545243208959823910271751897916738915649677 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 395497793935034744137117701467393128273819845092811 + (460792453420096516289777367591511927714152598900 : Int) * 7) * (2768484557545243208959823910271751897916738915649677 : Int) = (398723341108975419751146143040533711767818913285111 : Int) * 7 * 395497793935034744137117701467393128273819845092811 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G015082P01LogY ^ 2) * q11EdgeS005G015082P01LogH4)) = N3.frac (398723341108975419751146143040533711767818913285111) (2768484557545243208959823910271751897916738915649677) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2768484557545243208959823910271751897916738915649677 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2768484557545243208959823910271751897916738915649677 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (398723341108975419751146143040533711767818913285111 : Int) * 2768484557545243208959823910271751897916738915649677 = (398723341108975419751146143040533711767818913285111 : Int) * 2768484557545243208959823910271751897916738915649677 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G015082P01LogY ^ 2) * q11EdgeS005G015082P01LogH4)) = q11EdgeS005G015082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G015082P01LogY ^ 2) 3 2 q11EdgeS005G015082P01LogH4 q11EdgeS005G015082P01LogH3 q11EdgeS005G015082P01LogH4_exact hBridge32
theorem q11EdgeS005G015082P01LogH2_exact : hsum (q11EdgeS005G015082P01LogY ^ 2) 2 4 = q11EdgeS005G015082P01LogH2 := by
  have hBridge1 : q11EdgeS005G015082P01LogY = N3.frac (249689508655) (2448712764207) := by simp only [q11EdgeS005G015082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2448712764207 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2448712764207 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5996194201590286780338849 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (249689508655 : Int) * (249689508655 : Int) * (5996194201590286780338849 : Int) = (62344850732375319909025 : Int) * 2448712764207 * 2448712764207 := by decide +kernel
  have hBridge6 : (q11EdgeS005G015082P01LogY * q11EdgeS005G015082P01LogY) = N3.frac (62344850732375319909025) (5996194201590286780338849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082P01LogY ^ 2) = (q11EdgeS005G015082P01LogY * q11EdgeS005G015082P01LogY) := pow_two q11EdgeS005G015082P01LogY
  have hBridge8 : (q11EdgeS005G015082P01LogY ^ 2) = N3.frac (62344850732375319909025) (5996194201590286780338849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G015082P01LogH2 = N3.frac (16724662787069803164080498992580690567094862765499228958497345980321072535648) (83001855255725189802953659573630163929366212959007273781999027545995187008865) := by simp only [q11EdgeS005G015082P01LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G015082P01LogH3 = N3.frac (398723341108975419751146143040533711767818913285111) (2768484557545243208959823910271751897916738915649677) := by simp only [q11EdgeS005G015082P01LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5996194201590286780338849 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2768484557545243208959823910271751897916738915649677 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (16600371051145037960590731914726032785873242591801454756399805509199037401773 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (62344850732375319909025 : Int) * (398723341108975419751146143040533711767818913285111 : Int) * (16600371051145037960590731914726032785873242591801454756399805509199037401773 : Int) = (24858347184953040697953415570931556244324034739554840419508094224407026775 : Int) * 5996194201590286780338849 * 2768484557545243208959823910271751897916738915649677 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G015082P01LogY ^ 2) * q11EdgeS005G015082P01LogH3) = N3.frac (24858347184953040697953415570931556244324034739554840419508094224407026775) (16600371051145037960590731914726032785873242591801454756399805509199037401773) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (16600371051145037960590731914726032785873242591801454756399805509199037401773 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (83001855255725189802953659573630163929366212959007273781999027545995187008865 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 16600371051145037960590731914726032785873242591801454756399805509199037401773 + (24858347184953040697953415570931556244324034739554840419508094224407026775 : Int) * 5) * (83001855255725189802953659573630163929366212959007273781999027545995187008865 : Int) = (16724662787069803164080498992580690567094862765499228958497345980321072535648 : Int) * 5 * 16600371051145037960590731914726032785873242591801454756399805509199037401773 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G015082P01LogY ^ 2) * q11EdgeS005G015082P01LogH3)) = N3.frac (16724662787069803164080498992580690567094862765499228958497345980321072535648) (83001855255725189802953659573630163929366212959007273781999027545995187008865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (83001855255725189802953659573630163929366212959007273781999027545995187008865 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (83001855255725189802953659573630163929366212959007273781999027545995187008865 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (16724662787069803164080498992580690567094862765499228958497345980321072535648 : Int) * 83001855255725189802953659573630163929366212959007273781999027545995187008865 = (16724662787069803164080498992580690567094862765499228958497345980321072535648 : Int) * 83001855255725189802953659573630163929366212959007273781999027545995187008865 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G015082P01LogY ^ 2) * q11EdgeS005G015082P01LogH3)) = q11EdgeS005G015082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G015082P01LogY ^ 2) 2 3 q11EdgeS005G015082P01LogH3 q11EdgeS005G015082P01LogH2 q11EdgeS005G015082P01LogH3_exact hBridge32
theorem q11EdgeS005G015082P01LogH1_exact : hsum (q11EdgeS005G015082P01LogY ^ 2) 1 5 = q11EdgeS005G015082P01LogH1 := by
  have hBridge1 : q11EdgeS005G015082P01LogY = N3.frac (249689508655) (2448712764207) := by simp only [q11EdgeS005G015082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2448712764207 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2448712764207 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5996194201590286780338849 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (249689508655 : Int) * (249689508655 : Int) * (5996194201590286780338849 : Int) = (62344850732375319909025 : Int) * 2448712764207 * 2448712764207 := by decide +kernel
  have hBridge6 : (q11EdgeS005G015082P01LogY * q11EdgeS005G015082P01LogY) = N3.frac (62344850732375319909025) (5996194201590286780338849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082P01LogY ^ 2) = (q11EdgeS005G015082P01LogY * q11EdgeS005G015082P01LogY) := pow_two q11EdgeS005G015082P01LogY
  have hBridge8 : (q11EdgeS005G015082P01LogY ^ 2) = N3.frac (62344850732375319909025) (5996194201590286780338849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G015082P01LogH1 = N3.frac (33388222201376212685178871418528937143141498109102084405293419823818996653444647333439652861850344399) (99539048641123130609429652142470179302084085343946640494822078938247376952696047582351735085493379277) := by simp only [q11EdgeS005G015082P01LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G015082P01LogH2 = N3.frac (16724662787069803164080498992580690567094862765499228958497345980321072535648) (83001855255725189802953659573630163929366212959007273781999027545995187008865) := by simp only [q11EdgeS005G015082P01LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5996194201590286780338849 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (83001855255725189802953659573630163929366212959007273781999027545995187008865 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (99539048641123130609429652142470179302084085343946640494822078938247376952696047582351735085493379277 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (62344850732375319909025 : Int) * (16724662787069803164080498992580690567094862765499228958497345980321072535648 : Int) * (99539048641123130609429652142470179302084085343946640494822078938247376952696047582351735085493379277 : Int) = (208539321001835815368987371038877375780136327786537573686060177736537669212631472655741166685884640 : Int) * 5996194201590286780338849 * 83001855255725189802953659573630163929366212959007273781999027545995187008865 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G015082P01LogY ^ 2) * q11EdgeS005G015082P01LogH2) = N3.frac (208539321001835815368987371038877375780136327786537573686060177736537669212631472655741166685884640) (99539048641123130609429652142470179302084085343946640494822078938247376952696047582351735085493379277) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (99539048641123130609429652142470179302084085343946640494822078938247376952696047582351735085493379277 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (99539048641123130609429652142470179302084085343946640494822078938247376952696047582351735085493379277 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 99539048641123130609429652142470179302084085343946640494822078938247376952696047582351735085493379277 + (208539321001835815368987371038877375780136327786537573686060177736537669212631472655741166685884640 : Int) * 3) * (99539048641123130609429652142470179302084085343946640494822078938247376952696047582351735085493379277 : Int) = (33388222201376212685178871418528937143141498109102084405293419823818996653444647333439652861850344399 : Int) * 3 * 99539048641123130609429652142470179302084085343946640494822078938247376952696047582351735085493379277 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G015082P01LogY ^ 2) * q11EdgeS005G015082P01LogH2)) = N3.frac (33388222201376212685178871418528937143141498109102084405293419823818996653444647333439652861850344399) (99539048641123130609429652142470179302084085343946640494822078938247376952696047582351735085493379277) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (99539048641123130609429652142470179302084085343946640494822078938247376952696047582351735085493379277 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (99539048641123130609429652142470179302084085343946640494822078938247376952696047582351735085493379277 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (33388222201376212685178871418528937143141498109102084405293419823818996653444647333439652861850344399 : Int) * 99539048641123130609429652142470179302084085343946640494822078938247376952696047582351735085493379277 = (33388222201376212685178871418528937143141498109102084405293419823818996653444647333439652861850344399 : Int) * 99539048641123130609429652142470179302084085343946640494822078938247376952696047582351735085493379277 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G015082P01LogY ^ 2) * q11EdgeS005G015082P01LogH2)) = q11EdgeS005G015082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G015082P01LogY ^ 2) 1 4 q11EdgeS005G015082P01LogH2 q11EdgeS005G015082P01LogH1 q11EdgeS005G015082P01LogH2_exact hBridge32
theorem q11EdgeS005G015082P01LogH0_exact : hsum (q11EdgeS005G015082P01LogY ^ 2) 0 6 = q11EdgeS005G015082P01LogH0 := by
  have hBridge1 : q11EdgeS005G015082P01LogY = N3.frac (249689508655) (2448712764207) := by simp only [q11EdgeS005G015082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2448712764207 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2448712764207 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5996194201590286780338849 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (249689508655 : Int) * (249689508655 : Int) * (5996194201590286780338849 : Int) = (62344850732375319909025 : Int) * 2448712764207 * 2448712764207 := by decide +kernel
  have hBridge6 : (q11EdgeS005G015082P01LogY * q11EdgeS005G015082P01LogY) = N3.frac (62344850732375319909025) (5996194201590286780338849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082P01LogY ^ 2) = (q11EdgeS005G015082P01LogY * q11EdgeS005G015082P01LogY) := pow_two q11EdgeS005G015082P01LogY
  have hBridge8 : (q11EdgeS005G015082P01LogY ^ 2) = N3.frac (62344850732375319909025) (5996194201590286780338849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G015082P01LogH0 = N3.frac (598937050023080210116940420190765721700358693009390399515010359053921503303712642388896606155372949721133071825944401732933148) (596855466293716030427588331538082513630160271338835676001739265400500265621610921439916891541080933602902187323723404134632173) := by simp only [q11EdgeS005G015082P01LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G015082P01LogH1 = N3.frac (33388222201376212685178871418528937143141498109102084405293419823818996653444647333439652861850344399) (99539048641123130609429652142470179302084085343946640494822078938247376952696047582351735085493379277) := by simp only [q11EdgeS005G015082P01LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5996194201590286780338849 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (99539048641123130609429652142470179302084085343946640494822078938247376952696047582351735085493379277 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (596855466293716030427588331538082513630160271338835676001739265400500265621610921439916891541080933602902187323723404134632173 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (62344850732375319909025 : Int) * (33388222201376212685178871418528937143141498109102084405293419823818996653444647333439652861850344399 : Int) * (596855466293716030427588331538082513630160271338835676001739265400500265621610921439916891541080933602902187323723404134632173 : Int) = (2081583729364179689352088652683208070198421670554723513271093653421237682101720948979714614292016118230884502220997598300975 : Int) * 5996194201590286780338849 * 99539048641123130609429652142470179302084085343946640494822078938247376952696047582351735085493379277 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G015082P01LogY ^ 2) * q11EdgeS005G015082P01LogH1) = N3.frac (2081583729364179689352088652683208070198421670554723513271093653421237682101720948979714614292016118230884502220997598300975) (596855466293716030427588331538082513630160271338835676001739265400500265621610921439916891541080933602902187323723404134632173) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (596855466293716030427588331538082513630160271338835676001739265400500265621610921439916891541080933602902187323723404134632173 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (596855466293716030427588331538082513630160271338835676001739265400500265621610921439916891541080933602902187323723404134632173 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 596855466293716030427588331538082513630160271338835676001739265400500265621610921439916891541080933602902187323723404134632173 + (2081583729364179689352088652683208070198421670554723513271093653421237682101720948979714614292016118230884502220997598300975 : Int) * 1) * (596855466293716030427588331538082513630160271338835676001739265400500265621610921439916891541080933602902187323723404134632173 : Int) = (598937050023080210116940420190765721700358693009390399515010359053921503303712642388896606155372949721133071825944401732933148 : Int) * 1 * 596855466293716030427588331538082513630160271338835676001739265400500265621610921439916891541080933602902187323723404134632173 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G015082P01LogY ^ 2) * q11EdgeS005G015082P01LogH1)) = N3.frac (598937050023080210116940420190765721700358693009390399515010359053921503303712642388896606155372949721133071825944401732933148) (596855466293716030427588331538082513630160271338835676001739265400500265621610921439916891541080933602902187323723404134632173) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (596855466293716030427588331538082513630160271338835676001739265400500265621610921439916891541080933602902187323723404134632173 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (596855466293716030427588331538082513630160271338835676001739265400500265621610921439916891541080933602902187323723404134632173 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (598937050023080210116940420190765721700358693009390399515010359053921503303712642388896606155372949721133071825944401732933148 : Int) * 596855466293716030427588331538082513630160271338835676001739265400500265621610921439916891541080933602902187323723404134632173 = (598937050023080210116940420190765721700358693009390399515010359053921503303712642388896606155372949721133071825944401732933148 : Int) * 596855466293716030427588331538082513630160271338835676001739265400500265621610921439916891541080933602902187323723404134632173 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G015082P01LogY ^ 2) * q11EdgeS005G015082P01LogH1)) = q11EdgeS005G015082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G015082P01LogY ^ 2) 0 5 q11EdgeS005G015082P01LogH1 q11EdgeS005G015082P01LogH0 q11EdgeS005G015082P01LogH1_exact hBridge32
theorem q11EdgeS005G015082P01LogP0_exact : (q11EdgeS005G015082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G015082P01LogP0 := by
  have hBridge1 : q11EdgeS005G015082P01LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G015082P01LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G015082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G015082P01LogP1_exact : (q11EdgeS005G015082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G015082P01LogP1 := by
  have hBridge1 : q11EdgeS005G015082P01LogP1 = N3.frac (62344850732375319909025) (5996194201590286780338849) := by simp only [q11EdgeS005G015082P01LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G015082P01LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G015082P01LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G015082P01LogY = N3.frac (249689508655) (2448712764207) := by simp only [q11EdgeS005G015082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2448712764207 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2448712764207 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5996194201590286780338849 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (249689508655 : Int) * (249689508655 : Int) * (5996194201590286780338849 : Int) = (62344850732375319909025 : Int) * 2448712764207 * 2448712764207 := by decide +kernel
  have hBridge8 : (q11EdgeS005G015082P01LogY * q11EdgeS005G015082P01LogY) = N3.frac (62344850732375319909025) (5996194201590286780338849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G015082P01LogY ^ 2) = (q11EdgeS005G015082P01LogY * q11EdgeS005G015082P01LogY) := pow_two q11EdgeS005G015082P01LogY
  have hBridge10 : (q11EdgeS005G015082P01LogY ^ 2) = N3.frac (62344850732375319909025) (5996194201590286780338849) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5996194201590286780338849 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (5996194201590286780338849 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (62344850732375319909025 : Int) * (5996194201590286780338849 : Int) = (62344850732375319909025 : Int) * 1 * 5996194201590286780338849 := by decide +kernel
  have hBridge15 : (q11EdgeS005G015082P01LogP0 * (q11EdgeS005G015082P01LogY ^ 2)) = N3.frac (62344850732375319909025) (5996194201590286780338849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5996194201590286780338849 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (5996194201590286780338849 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (62344850732375319909025 : Int) * 5996194201590286780338849 = (62344850732375319909025 : Int) * 5996194201590286780338849 := by decide +kernel
  have hBridge19 : (q11EdgeS005G015082P01LogP0 * (q11EdgeS005G015082P01LogY ^ 2)) = q11EdgeS005G015082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G015082P01LogY ^ 2) 0 q11EdgeS005G015082P01LogP0 q11EdgeS005G015082P01LogP1 q11EdgeS005G015082P01LogP0_exact hBridge19
theorem q11EdgeS005G015082P01LogP2_exact : (q11EdgeS005G015082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G015082P01LogP2 := by
  have hBridge1 : q11EdgeS005G015082P01LogP2 = N3.frac (3886880412842159463233963754346710534276450625) (35954344903184976739737972860672102570347258644801) := by simp only [q11EdgeS005G015082P01LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G015082P01LogP1 = N3.frac (62344850732375319909025) (5996194201590286780338849) := by simp only [q11EdgeS005G015082P01LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G015082P01LogY = N3.frac (249689508655) (2448712764207) := by simp only [q11EdgeS005G015082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2448712764207 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2448712764207 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5996194201590286780338849 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (249689508655 : Int) * (249689508655 : Int) * (5996194201590286780338849 : Int) = (62344850732375319909025 : Int) * 2448712764207 * 2448712764207 := by decide +kernel
  have hBridge8 : (q11EdgeS005G015082P01LogY * q11EdgeS005G015082P01LogY) = N3.frac (62344850732375319909025) (5996194201590286780338849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G015082P01LogY ^ 2) = (q11EdgeS005G015082P01LogY * q11EdgeS005G015082P01LogY) := pow_two q11EdgeS005G015082P01LogY
  have hBridge10 : (q11EdgeS005G015082P01LogY ^ 2) = N3.frac (62344850732375319909025) (5996194201590286780338849) := hBridge9.trans hBridge8
  have hInt11 : (5996194201590286780338849 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5996194201590286780338849 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (35954344903184976739737972860672102570347258644801 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (62344850732375319909025 : Int) * (62344850732375319909025 : Int) * (35954344903184976739737972860672102570347258644801 : Int) = (3886880412842159463233963754346710534276450625 : Int) * 5996194201590286780338849 * 5996194201590286780338849 := by decide +kernel
  have hBridge15 : (q11EdgeS005G015082P01LogP1 * (q11EdgeS005G015082P01LogY ^ 2)) = N3.frac (3886880412842159463233963754346710534276450625) (35954344903184976739737972860672102570347258644801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (35954344903184976739737972860672102570347258644801 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (35954344903184976739737972860672102570347258644801 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3886880412842159463233963754346710534276450625 : Int) * 35954344903184976739737972860672102570347258644801 = (3886880412842159463233963754346710534276450625 : Int) * 35954344903184976739737972860672102570347258644801 := by decide +kernel
  have hBridge19 : (q11EdgeS005G015082P01LogP1 * (q11EdgeS005G015082P01LogY ^ 2)) = q11EdgeS005G015082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G015082P01LogY ^ 2) 1 q11EdgeS005G015082P01LogP1 q11EdgeS005G015082P01LogP2 q11EdgeS005G015082P01LogP1_exact hBridge19
theorem q11EdgeS005G015082P01LogP3_exact : (q11EdgeS005G015082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G015082P01LogP3 := by
  have hBridge1 : q11EdgeS005G015082P01LogP3 = N3.frac (242326979153237791214801685988869498543248838684425754092774904390625) (215589234430455038449230284606831594621730423270148763070127344275312174049) := by simp only [q11EdgeS005G015082P01LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G015082P01LogP2 = N3.frac (3886880412842159463233963754346710534276450625) (35954344903184976739737972860672102570347258644801) := by simp only [q11EdgeS005G015082P01LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G015082P01LogY = N3.frac (249689508655) (2448712764207) := by simp only [q11EdgeS005G015082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2448712764207 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2448712764207 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5996194201590286780338849 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (249689508655 : Int) * (249689508655 : Int) * (5996194201590286780338849 : Int) = (62344850732375319909025 : Int) * 2448712764207 * 2448712764207 := by decide +kernel
  have hBridge8 : (q11EdgeS005G015082P01LogY * q11EdgeS005G015082P01LogY) = N3.frac (62344850732375319909025) (5996194201590286780338849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G015082P01LogY ^ 2) = (q11EdgeS005G015082P01LogY * q11EdgeS005G015082P01LogY) := pow_two q11EdgeS005G015082P01LogY
  have hBridge10 : (q11EdgeS005G015082P01LogY ^ 2) = N3.frac (62344850732375319909025) (5996194201590286780338849) := hBridge9.trans hBridge8
  have hInt11 : (35954344903184976739737972860672102570347258644801 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5996194201590286780338849 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (215589234430455038449230284606831594621730423270148763070127344275312174049 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3886880412842159463233963754346710534276450625 : Int) * (62344850732375319909025 : Int) * (215589234430455038449230284606831594621730423270148763070127344275312174049 : Int) = (242326979153237791214801685988869498543248838684425754092774904390625 : Int) * 35954344903184976739737972860672102570347258644801 * 5996194201590286780338849 := by decide +kernel
  have hBridge15 : (q11EdgeS005G015082P01LogP2 * (q11EdgeS005G015082P01LogY ^ 2)) = N3.frac (242326979153237791214801685988869498543248838684425754092774904390625) (215589234430455038449230284606831594621730423270148763070127344275312174049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (215589234430455038449230284606831594621730423270148763070127344275312174049 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (215589234430455038449230284606831594621730423270148763070127344275312174049 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (242326979153237791214801685988869498543248838684425754092774904390625 : Int) * 215589234430455038449230284606831594621730423270148763070127344275312174049 = (242326979153237791214801685988869498543248838684425754092774904390625 : Int) * 215589234430455038449230284606831594621730423270148763070127344275312174049 := by decide +kernel
  have hBridge19 : (q11EdgeS005G015082P01LogP2 * (q11EdgeS005G015082P01LogY ^ 2)) = q11EdgeS005G015082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G015082P01LogY ^ 2) 2 q11EdgeS005G015082P01LogP2 q11EdgeS005G015082P01LogP3 q11EdgeS005G015082P01LogP2_exact hBridge19
theorem q11EdgeS005G015082P01LogP4_exact : (q11EdgeS005G015082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G015082P01LogP4 := by
  have hBridge1 : q11EdgeS005G015082P01LogP4 = N3.frac (15107839343736035987558288341290936013125299411468720416213565068619554343713192448062890625) (1292714917417183514408177300551560770156936173298008318114572453743472427957091527043529027084329601) := by simp only [q11EdgeS005G015082P01LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G015082P01LogP3 = N3.frac (242326979153237791214801685988869498543248838684425754092774904390625) (215589234430455038449230284606831594621730423270148763070127344275312174049) := by simp only [q11EdgeS005G015082P01LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G015082P01LogY = N3.frac (249689508655) (2448712764207) := by simp only [q11EdgeS005G015082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2448712764207 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2448712764207 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5996194201590286780338849 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (249689508655 : Int) * (249689508655 : Int) * (5996194201590286780338849 : Int) = (62344850732375319909025 : Int) * 2448712764207 * 2448712764207 := by decide +kernel
  have hBridge8 : (q11EdgeS005G015082P01LogY * q11EdgeS005G015082P01LogY) = N3.frac (62344850732375319909025) (5996194201590286780338849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G015082P01LogY ^ 2) = (q11EdgeS005G015082P01LogY * q11EdgeS005G015082P01LogY) := pow_two q11EdgeS005G015082P01LogY
  have hBridge10 : (q11EdgeS005G015082P01LogY ^ 2) = N3.frac (62344850732375319909025) (5996194201590286780338849) := hBridge9.trans hBridge8
  have hInt11 : (215589234430455038449230284606831594621730423270148763070127344275312174049 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5996194201590286780338849 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1292714917417183514408177300551560770156936173298008318114572453743472427957091527043529027084329601 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (242326979153237791214801685988869498543248838684425754092774904390625 : Int) * (62344850732375319909025 : Int) * (1292714917417183514408177300551560770156936173298008318114572453743472427957091527043529027084329601 : Int) = (15107839343736035987558288341290936013125299411468720416213565068619554343713192448062890625 : Int) * 215589234430455038449230284606831594621730423270148763070127344275312174049 * 5996194201590286780338849 := by decide +kernel
  have hBridge15 : (q11EdgeS005G015082P01LogP3 * (q11EdgeS005G015082P01LogY ^ 2)) = N3.frac (15107839343736035987558288341290936013125299411468720416213565068619554343713192448062890625) (1292714917417183514408177300551560770156936173298008318114572453743472427957091527043529027084329601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1292714917417183514408177300551560770156936173298008318114572453743472427957091527043529027084329601 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1292714917417183514408177300551560770156936173298008318114572453743472427957091527043529027084329601 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (15107839343736035987558288341290936013125299411468720416213565068619554343713192448062890625 : Int) * 1292714917417183514408177300551560770156936173298008318114572453743472427957091527043529027084329601 = (15107839343736035987558288341290936013125299411468720416213565068619554343713192448062890625 : Int) * 1292714917417183514408177300551560770156936173298008318114572453743472427957091527043529027084329601 := by decide +kernel
  have hBridge19 : (q11EdgeS005G015082P01LogP3 * (q11EdgeS005G015082P01LogY ^ 2)) = q11EdgeS005G015082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G015082P01LogY ^ 2) 3 q11EdgeS005G015082P01LogP3 q11EdgeS005G015082P01LogP4 q11EdgeS005G015082P01LogP3_exact hBridge19
theorem q11EdgeS005G015082P01LogP5_exact : (q11EdgeS005G015082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G015082P01LogP5 := by
  have hBridge1 : q11EdgeS005G015082P01LogP5 = N3.frac (941895988773930275741757020517663780734998016876328106816913953024901888231686414812289057534366468646853525390625) (7751369692126182213345303006988084592599484043361502285736873576629873579501440538180738851182869267570158276931472780969249) := by simp only [q11EdgeS005G015082P01LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G015082P01LogP4 = N3.frac (15107839343736035987558288341290936013125299411468720416213565068619554343713192448062890625) (1292714917417183514408177300551560770156936173298008318114572453743472427957091527043529027084329601) := by simp only [q11EdgeS005G015082P01LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G015082P01LogY = N3.frac (249689508655) (2448712764207) := by simp only [q11EdgeS005G015082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2448712764207 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2448712764207 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5996194201590286780338849 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (249689508655 : Int) * (249689508655 : Int) * (5996194201590286780338849 : Int) = (62344850732375319909025 : Int) * 2448712764207 * 2448712764207 := by decide +kernel
  have hBridge8 : (q11EdgeS005G015082P01LogY * q11EdgeS005G015082P01LogY) = N3.frac (62344850732375319909025) (5996194201590286780338849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G015082P01LogY ^ 2) = (q11EdgeS005G015082P01LogY * q11EdgeS005G015082P01LogY) := pow_two q11EdgeS005G015082P01LogY
  have hBridge10 : (q11EdgeS005G015082P01LogY ^ 2) = N3.frac (62344850732375319909025) (5996194201590286780338849) := hBridge9.trans hBridge8
  have hInt11 : (1292714917417183514408177300551560770156936173298008318114572453743472427957091527043529027084329601 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5996194201590286780338849 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (7751369692126182213345303006988084592599484043361502285736873576629873579501440538180738851182869267570158276931472780969249 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (15107839343736035987558288341290936013125299411468720416213565068619554343713192448062890625 : Int) * (62344850732375319909025 : Int) * (7751369692126182213345303006988084592599484043361502285736873576629873579501440538180738851182869267570158276931472780969249 : Int) = (941895988773930275741757020517663780734998016876328106816913953024901888231686414812289057534366468646853525390625 : Int) * 1292714917417183514408177300551560770156936173298008318114572453743472427957091527043529027084329601 * 5996194201590286780338849 := by decide +kernel
  have hBridge15 : (q11EdgeS005G015082P01LogP4 * (q11EdgeS005G015082P01LogY ^ 2)) = N3.frac (941895988773930275741757020517663780734998016876328106816913953024901888231686414812289057534366468646853525390625) (7751369692126182213345303006988084592599484043361502285736873576629873579501440538180738851182869267570158276931472780969249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7751369692126182213345303006988084592599484043361502285736873576629873579501440538180738851182869267570158276931472780969249 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (7751369692126182213345303006988084592599484043361502285736873576629873579501440538180738851182869267570158276931472780969249 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (941895988773930275741757020517663780734998016876328106816913953024901888231686414812289057534366468646853525390625 : Int) * 7751369692126182213345303006988084592599484043361502285736873576629873579501440538180738851182869267570158276931472780969249 = (941895988773930275741757020517663780734998016876328106816913953024901888231686414812289057534366468646853525390625 : Int) * 7751369692126182213345303006988084592599484043361502285736873576629873579501440538180738851182869267570158276931472780969249 := by decide +kernel
  have hBridge19 : (q11EdgeS005G015082P01LogP4 * (q11EdgeS005G015082P01LogY ^ 2)) = q11EdgeS005G015082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G015082P01LogY ^ 2) 4 q11EdgeS005G015082P01LogP4 q11EdgeS005G015082P01LogP5 q11EdgeS005G015082P01LogP4_exact hBridge19
theorem q11EdgeS005G015082P01LogP6_exact : (q11EdgeS005G015082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G015082P01LogP6 := by
  have hBridge1 : q11EdgeS005G015082P01LogP6 = N3.frac (58722364825533743050913085955969899188620573239061689727084230933952142727929996264355062354546714189499842475770035197189609902587890625) (46478718002309700206711750022305951967171630267544339294118670480877437799605235427804100762542781712152940690888060385464261923640984891586869054401) := by simp only [q11EdgeS005G015082P01LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G015082P01LogP5 = N3.frac (941895988773930275741757020517663780734998016876328106816913953024901888231686414812289057534366468646853525390625) (7751369692126182213345303006988084592599484043361502285736873576629873579501440538180738851182869267570158276931472780969249) := by simp only [q11EdgeS005G015082P01LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G015082P01LogY = N3.frac (249689508655) (2448712764207) := by simp only [q11EdgeS005G015082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2448712764207 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2448712764207 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5996194201590286780338849 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (249689508655 : Int) * (249689508655 : Int) * (5996194201590286780338849 : Int) = (62344850732375319909025 : Int) * 2448712764207 * 2448712764207 := by decide +kernel
  have hBridge8 : (q11EdgeS005G015082P01LogY * q11EdgeS005G015082P01LogY) = N3.frac (62344850732375319909025) (5996194201590286780338849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G015082P01LogY ^ 2) = (q11EdgeS005G015082P01LogY * q11EdgeS005G015082P01LogY) := pow_two q11EdgeS005G015082P01LogY
  have hBridge10 : (q11EdgeS005G015082P01LogY ^ 2) = N3.frac (62344850732375319909025) (5996194201590286780338849) := hBridge9.trans hBridge8
  have hInt11 : (7751369692126182213345303006988084592599484043361502285736873576629873579501440538180738851182869267570158276931472780969249 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5996194201590286780338849 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (46478718002309700206711750022305951967171630267544339294118670480877437799605235427804100762542781712152940690888060385464261923640984891586869054401 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (941895988773930275741757020517663780734998016876328106816913953024901888231686414812289057534366468646853525390625 : Int) * (62344850732375319909025 : Int) * (46478718002309700206711750022305951967171630267544339294118670480877437799605235427804100762542781712152940690888060385464261923640984891586869054401 : Int) = (58722364825533743050913085955969899188620573239061689727084230933952142727929996264355062354546714189499842475770035197189609902587890625 : Int) * 7751369692126182213345303006988084592599484043361502285736873576629873579501440538180738851182869267570158276931472780969249 * 5996194201590286780338849 := by decide +kernel
  have hBridge15 : (q11EdgeS005G015082P01LogP5 * (q11EdgeS005G015082P01LogY ^ 2)) = N3.frac (58722364825533743050913085955969899188620573239061689727084230933952142727929996264355062354546714189499842475770035197189609902587890625) (46478718002309700206711750022305951967171630267544339294118670480877437799605235427804100762542781712152940690888060385464261923640984891586869054401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (46478718002309700206711750022305951967171630267544339294118670480877437799605235427804100762542781712152940690888060385464261923640984891586869054401 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (46478718002309700206711750022305951967171630267544339294118670480877437799605235427804100762542781712152940690888060385464261923640984891586869054401 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (58722364825533743050913085955969899188620573239061689727084230933952142727929996264355062354546714189499842475770035197189609902587890625 : Int) * 46478718002309700206711750022305951967171630267544339294118670480877437799605235427804100762542781712152940690888060385464261923640984891586869054401 = (58722364825533743050913085955969899188620573239061689727084230933952142727929996264355062354546714189499842475770035197189609902587890625 : Int) * 46478718002309700206711750022305951967171630267544339294118670480877437799605235427804100762542781712152940690888060385464261923640984891586869054401 := by decide +kernel
  have hBridge19 : (q11EdgeS005G015082P01LogP5 * (q11EdgeS005G015082P01LogY ^ 2)) = q11EdgeS005G015082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G015082P01LogY ^ 2) 5 q11EdgeS005G015082P01LogP5 q11EdgeS005G015082P01LogP6 q11EdgeS005G015082P01LogP5_exact hBridge19
def q11EdgeS005G015082P01LogPositive : QI := ⟨((225011272343 : Rat) / 1099511627776), ((225011272345 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G015082P01LogPositive_exact : logPos q11EdgeS005G015082P01LogArgument q11EdgeS005G015082P01LogK = q11EdgeS005G015082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G015082P01LogArgument q11EdgeS005G015082P01LogK q11EdgeS005G015082P01LogDown q11EdgeS005G015082P01LogUp q11EdgeS005G015082P01LogY q11EdgeS005G015082P01LogH0 q11EdgeS005G015082P01LogP6 q11EdgeS005G015082P01LogPositive
    q11EdgeS005G015082P01LogDown_exact q11EdgeS005G015082P01LogUp_exact q11EdgeS005G015082P01LogY_exact q11EdgeS005G015082P01LogH0_exact q11EdgeS005G015082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G015082P01LogDown = N3.frac (1349201136431) (1099511627776) := by simp only [q11EdgeS005G015082P01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G015082P01LogUp = N3.frac (84325071027) (68719476736) := by simp only [q11EdgeS005G015082P01LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G015082P01LogY = N3.frac (249689508655) (2448712764207) := by simp only [q11EdgeS005G015082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G015082P01LogH0 = N3.frac (598937050023080210116940420190765721700358693009390399515010359053921503303712642388896606155372949721133071825944401732933148) (596855466293716030427588331538082513630160271338835676001739265400500265621610921439916891541080933602902187323723404134632173) := by simp only [q11EdgeS005G015082P01LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G015082P01LogP6 = N3.frac (58722364825533743050913085955969899188620573239061689727084230933952142727929996264355062354546714189499842475770035197189609902587890625) (46478718002309700206711750022305951967171630267544339294118670480877437799605235427804100762542781712152940690888060385464261923640984891586869054401) := by simp only [q11EdgeS005G015082P01LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (1349201136431 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G015082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (2448712764207 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 2448712764207 ≤ (249689508655 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G015082P01LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2448712764207 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (596855466293716030427588331538082513630160271338835676001739265400500265621610921439916891541080933602902187323723404134632173 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1461527598700143298222247143473277187839760512114553464891166410318548600350932612555399212153911309019466846798921252486014921126025031811 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (249689508655 : Int) * (598937050023080210116940420190765721700358693009390399515010359053921503303712642388896606155372949721133071825944401732933148 : Int) * (1461527598700143298222247143473277187839760512114553464891166410318548600350932612555399212153911309019466846798921252486014921126025031811 : Int) = (149548297735538054073753013609341534419579033194772672155977086849408790810842968915395319018532120404147735974090881350044008256082395940 : Int) * 2448712764207 * 596855466293716030427588331538082513630160271338835676001739265400500265621610921439916891541080933602902187323723404134632173 := by decide +kernel
  have hBridge21 : (q11EdgeS005G015082P01LogY * q11EdgeS005G015082P01LogH0) = N3.frac (149548297735538054073753013609341534419579033194772672155977086849408790810842968915395319018532120404147735974090881350044008256082395940) (1461527598700143298222247143473277187839760512114553464891166410318548600350932612555399212153911309019466846798921252486014921126025031811) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1461527598700143298222247143473277187839760512114553464891166410318548600350932612555399212153911309019466846798921252486014921126025031811 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1461527598700143298222247143473277187839760512114553464891166410318548600350932612555399212153911309019466846798921252486014921126025031811 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (149548297735538054073753013609341534419579033194772672155977086849408790810842968915395319018532120404147735974090881350044008256082395940 : Int) * (1461527598700143298222247143473277187839760512114553464891166410318548600350932612555399212153911309019466846798921252486014921126025031811 : Int) = (299096595471076108147506027218683068839158066389545344311954173698817581621685937830790638037064240808295471948181762700088016512164791880 : Int) * 1 * 1461527598700143298222247143473277187839760512114553464891166410318548600350932612555399212153911309019466846798921252486014921126025031811 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G015082P01LogY * q11EdgeS005G015082P01LogH0)) = N3.frac (299096595471076108147506027218683068839158066389545344311954173698817581621685937830790638037064240808295471948181762700088016512164791880) (1461527598700143298222247143473277187839760512114553464891166410318548600350932612555399212153911309019466846798921252486014921126025031811) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2448712764207 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (46478718002309700206711750022305951967171630267544339294118670480877437799605235427804100762542781712152940690888060385464261923640984891586869054401 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (113813030036233439003666608691187201549801412072029086030836816771117164649051043777807185762336091532461035604328230684102926738049975275753606340866820968625007 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (249689508655 : Int) * (58722364825533743050913085955969899188620573239061689727084230933952142727929996264355062354546714189499842475770035197189609902587890625 : Int) * (113813030036233439003666608691187201549801412072029086030836816771117164649051043777807185762336091532461035604328230684102926738049975275753606340866820968625007 : Int) = (14662358420347175100505509081455905092376554099285755161189722667697062275021272112482801009768656471220932227974918831158329733448292823109130859375 : Int) * 2448712764207 * 46478718002309700206711750022305951967171630267544339294118670480877437799605235427804100762542781712152940690888060385464261923640984891586869054401 := by decide +kernel
  have hBridge31 : (q11EdgeS005G015082P01LogY * q11EdgeS005G015082P01LogP6) = N3.frac (14662358420347175100505509081455905092376554099285755161189722667697062275021272112482801009768656471220932227974918831158329733448292823109130859375) (113813030036233439003666608691187201549801412072029086030836816771117164649051043777807185762336091532461035604328230684102926738049975275753606340866820968625007) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2448712764207 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2448712764207 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (5996194201590286780338849 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (249689508655 : Int) * (249689508655 : Int) * (5996194201590286780338849 : Int) = (62344850732375319909025 : Int) * 2448712764207 * 2448712764207 := by decide +kernel
  have hBridge36 : (q11EdgeS005G015082P01LogY * q11EdgeS005G015082P01LogY) = N3.frac (62344850732375319909025) (5996194201590286780338849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G015082P01LogY ^ 2) = (q11EdgeS005G015082P01LogY * q11EdgeS005G015082P01LogY) := pow_two q11EdgeS005G015082P01LogY
  have hBridge38 : (q11EdgeS005G015082P01LogY ^ 2) = N3.frac (62344850732375319909025) (5996194201590286780338849) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (5996194201590286780338849 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (5996194201590286780338849 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 5996194201590286780338849 - (62344850732375319909025 : Int) * 1) * (5996194201590286780338849 : Int) = (5933849350857911460429824 : Int) * 1 * 5996194201590286780338849 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G015082P01LogY ^ 2)) = N3.frac (5933849350857911460429824) (5996194201590286780338849) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (113813030036233439003666608691187201549801412072029086030836816771117164649051043777807185762336091532461035604328230684102926738049975275753606340866820968625007 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (5996194201590286780338849 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (112629670036464512100289234358558654906309852965807419274925676588084649997513208582629122047094218821086184324942509093664515583347663923233682199293429056274432 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (5933849350857911460429824 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (14662358420347175100505509081455905092376554099285755161189722667697062275021272112482801009768656471220932227974918831158329733448292823109130859375 : Int) * 5996194201590286780338849 * (112629670036464512100289234358558654906309852965807419274925676588084649997513208582629122047094218821086184324942509093664515583347663923233682199293429056274432 : Int) = (14662358420347175100505509081455905092376554099285755161189722667697062275021272112482801009768656471220932227974918831158329733448292823109130859375 : Int) * 113813030036233439003666608691187201549801412072029086030836816771117164649051043777807185762336091532461035604328230684102926738049975275753606340866820968625007 * (5933849350857911460429824 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G015082P01LogY * q11EdgeS005G015082P01LogP6) / ((1 : Rat) - (q11EdgeS005G015082P01LogY ^ 2))) = N3.frac (14662358420347175100505509081455905092376554099285755161189722667697062275021272112482801009768656471220932227974918831158329733448292823109130859375) (112629670036464512100289234358558654906309852965807419274925676588084649997513208582629122047094218821086184324942509093664515583347663923233682199293429056274432) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (112629670036464512100289234358558654906309852965807419274925676588084649997513208582629122047094218821086184324942509093664515583347663923233682199293429056274432 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (56314835018232256050144617179279327453154926482903709637462838294042324998756604291314561023547109410543092162471254546832257791673831961616841099646714528137216 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (14662358420347175100505509081455905092376554099285755161189722667697062275021272112482801009768656471220932227974918831158329733448292823109130859375 : Int) * (56314835018232256050144617179279327453154926482903709637462838294042324998756604291314561023547109410543092162471254546832257791673831961616841099646714528137216 : Int) = (14662358420347175100505509081455905092376554099285755161189722667697062275021272112482801009768656471220932227974918831158329733448292823109130859375 : Int) * 1 * 112629670036464512100289234358558654906309852965807419274925676588084649997513208582629122047094218821086184324942509093664515583347663923233682199293429056274432 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G015082P01LogY * q11EdgeS005G015082P01LogP6) / ((1 : Rat) - (q11EdgeS005G015082P01LogY ^ 2)))) = N3.frac (14662358420347175100505509081455905092376554099285755161189722667697062275021272112482801009768656471220932227974918831158329733448292823109130859375) (56314835018232256050144617179279327453154926482903709637462838294042324998756604291314561023547109410543092162471254546832257791673831961616841099646714528137216) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS005G015082P01LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS005G015082P01LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS005G015082P01LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G015082P01LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((84325071027 : Int) * 1099511627776 - (1349201136431 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := by decide +kernel
  have hBridge70 : (q11EdgeS005G015082P01LogUp - q11EdgeS005G015082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1349201136431 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1349201136431 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 1099511627776 * (1349201136431 : Int) = (1 : Int) * 1099511627776 * (1349201136431 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G015082P01LogUp - q11EdgeS005G015082P01LogDown) / q11EdgeS005G015082P01LogDown) = N3.frac (1) (1349201136431) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (1461527598700143298222247143473277187839760512114553464891166410318548600350932612555399212153911309019466846798921252486014921126025031811 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (56314835018232256050144617179279327453154926482903709637462838294042324998756604291314561023547109410543092162471254546832257791673831961616841099646714528137216 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (1445414098801294571953711840934836071297643113061195214028212849547086341634752843477073732937709141537272698836762200035361283319628353681498921557599006222188544 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((299096595471076108147506027218683068839158066389545344311954173698817581621685937830790638037064240808295471948181762700088016512164791880 : Int) * 56314835018232256050144617179279327453154926482903709637462838294042324998756604291314561023547109410543092162471254546832257791673831961616841099646714528137216 - (14662358420347175100505509081455905092376554099285755161189722667697062275021272112482801009768656471220932227974918831158329733448292823109130859375 : Int) * 1461527598700143298222247143473277187839760512114553464891166410318548600350932612555399212153911309019466846798921252486014921126025031811) * (1445414098801294571953711840934836071297643113061195214028212849547086341634752843477073732937709141537272698836762200035361283319628353681498921557599006222188544 : Int) = (295799023146266383660842344255148599294512149819493388682913252723397303978029213831612413397639822607989043313395501901383639590260210826055046146155476358780895 : Int) * 1461527598700143298222247143473277187839760512114553464891166410318548600350932612555399212153911309019466846798921252486014921126025031811 * 56314835018232256050144617179279327453154926482903709637462838294042324998756604291314561023547109410543092162471254546832257791673831961616841099646714528137216 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G015082P01LogY * q11EdgeS005G015082P01LogH0)) - ((2 : Rat) * ((q11EdgeS005G015082P01LogY * q11EdgeS005G015082P01LogP6) / ((1 : Rat) - (q11EdgeS005G015082P01LogY ^ 2))))) = N3.frac (295799023146266383660842344255148599294512149819493388682913252723397303978029213831612413397639822607989043313395501901383639590260210826055046146155476358780895) (1445414098801294571953711840934836071297643113061195214028212849547086341634752843477073732937709141537272698836762200035361283319628353681498921557599006222188544) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G015082P01LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (1445414098801294571953711840934836071297643113061195214028212849547086341634752843477073732937709141537272698836762200035361283319628353681498921557599006222188544 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1445414098801294571953711840934836071297643113061195214028212849547086341634752843477073732937709141537272698836762200035361283319628353681498921557599006222188544 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((295799023146266383660842344255148599294512149819493388682913252723397303978029213831612413397639822607989043313395501901383639590260210826055046146155476358780895 : Int) * 1 + (0 : Int) * 1445414098801294571953711840934836071297643113061195214028212849547086341634752843477073732937709141537272698836762200035361283319628353681498921557599006222188544) * (1445414098801294571953711840934836071297643113061195214028212849547086341634752843477073732937709141537272698836762200035361283319628353681498921557599006222188544 : Int) = (295799023146266383660842344255148599294512149819493388682913252723397303978029213831612413397639822607989043313395501901383639590260210826055046146155476358780895 : Int) * 1445414098801294571953711840934836071297643113061195214028212849547086341634752843477073732937709141537272698836762200035361283319628353681498921557599006222188544 * 1 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G015082P01LogY * q11EdgeS005G015082P01LogH0)) - ((2 : Rat) * ((q11EdgeS005G015082P01LogY * q11EdgeS005G015082P01LogP6) / ((1 : Rat) - (q11EdgeS005G015082P01LogY ^ 2))))) + ((q11EdgeS005G015082P01LogK : Rat) * L2.lo)) = N3.frac (295799023146266383660842344255148599294512149819493388682913252723397303978029213831612413397639822607989043313395501901383639590260210826055046146155476358780895) (1445414098801294571953711840934836071297643113061195214028212849547086341634752843477073732937709141537272698836762200035361283319628353681498921557599006222188544) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (1461527598700143298222247143473277187839760512114553464891166410318548600350932612555399212153911309019466846798921252486014921126025031811 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (56314835018232256050144617179279327453154926482903709637462838294042324998756604291314561023547109410543092162471254546832257791673831961616841099646714528137216 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (4336242296403883715861135522804508213892929339183585642084638548641259024904258530431221198813127424611818096510286600106083849958885061044496764672797018666565632 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((299096595471076108147506027218683068839158066389545344311954173698817581621685937830790638037064240808295471948181762700088016512164791880 : Int) * 56314835018232256050144617179279327453154926482903709637462838294042324998756604291314561023547109410543092162471254546832257791673831961616841099646714528137216 + (14662358420347175100505509081455905092376554099285755161189722667697062275021272112482801009768656471220932227974918831158329733448292823109130859375 : Int) * 1461527598700143298222247143473277187839760512114553464891166410318548600350932612555399212153911309019466846798921252486014921126025031811) * (4336242296403883715861135522804508213892929339183585642084638548641259024904258530431221198813127424611818096510286600106083849958885061044496764672797018666565632 : Int) = (887397069441057154179260497730923646282080658842706155380029764465015129224912989085190516098241819179471503036754529267259056270779015257116175533225235228686435 : Int) * 1461527598700143298222247143473277187839760512114553464891166410318548600350932612555399212153911309019466846798921252486014921126025031811 * 56314835018232256050144617179279327453154926482903709637462838294042324998756604291314561023547109410543092162471254546832257791673831961616841099646714528137216 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G015082P01LogY * q11EdgeS005G015082P01LogH0)) + ((2 : Rat) * ((q11EdgeS005G015082P01LogY * q11EdgeS005G015082P01LogP6) / ((1 : Rat) - (q11EdgeS005G015082P01LogY ^ 2))))) = N3.frac (887397069441057154179260497730923646282080658842706155380029764465015129224912989085190516098241819179471503036754529267259056270779015257116175533225235228686435) (4336242296403883715861135522804508213892929339183585642084638548641259024904258530431221198813127424611818096510286600106083849958885061044496764672797018666565632) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (4336242296403883715861135522804508213892929339183585642084638548641259024904258530431221198813127424611818096510286600106083849958885061044496764672797018666565632 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1349201136431 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (4336242296403883715861135522804508213892929339183585642084638548641259024904258530431221198813127424611818096510286600106083849958885061044496764672797018666565632 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((887397069441057154179260497730923646282080658842706155380029764465015129224912989085190516098241819179471503036754529267259056270779015257116175533225235228686435 : Int) * 1349201136431 + (1 : Int) * 4336242296403883715861135522804508213892929339183585642084638548641259024904258530431221198813127424611818096510286600106083849958885061044496764672797018666565632) * (4336242296403883715861135522804508213892929339183585642084638548641259024904258530431221198813127424611818096510286600106083849958885061044496764672797018666565632 : Int) = (887397069444271087357433183850029247009554397273024040967487924560938863717898273273705756901582761824937213009604787153650152113342493162321575600351304811051107 : Int) * 4336242296403883715861135522804508213892929339183585642084638548641259024904258530431221198813127424611818096510286600106083849958885061044496764672797018666565632 * 1349201136431 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G015082P01LogY * q11EdgeS005G015082P01LogH0)) + ((2 : Rat) * ((q11EdgeS005G015082P01LogY * q11EdgeS005G015082P01LogP6) / ((1 : Rat) - (q11EdgeS005G015082P01LogY ^ 2))))) + ((q11EdgeS005G015082P01LogUp - q11EdgeS005G015082P01LogDown) / q11EdgeS005G015082P01LogDown)) = N3.frac (887397069444271087357433183850029247009554397273024040967487924560938863717898273273705756901582761824937213009604787153650152113342493162321575600351304811051107) (4336242296403883715861135522804508213892929339183585642084638548641259024904258530431221198813127424611818096510286600106083849958885061044496764672797018666565632) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G015082P01LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (4336242296403883715861135522804508213892929339183585642084638548641259024904258530431221198813127424611818096510286600106083849958885061044496764672797018666565632 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (4336242296403883715861135522804508213892929339183585642084638548641259024904258530431221198813127424611818096510286600106083849958885061044496764672797018666565632 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((887397069444271087357433183850029247009554397273024040967487924560938863717898273273705756901582761824937213009604787153650152113342493162321575600351304811051107 : Int) * 1 + (0 : Int) * 4336242296403883715861135522804508213892929339183585642084638548641259024904258530431221198813127424611818096510286600106083849958885061044496764672797018666565632) * (4336242296403883715861135522804508213892929339183585642084638548641259024904258530431221198813127424611818096510286600106083849958885061044496764672797018666565632 : Int) = (887397069444271087357433183850029247009554397273024040967487924560938863717898273273705756901582761824937213009604787153650152113342493162321575600351304811051107 : Int) * 4336242296403883715861135522804508213892929339183585642084638548641259024904258530431221198813127424611818096510286600106083849958885061044496764672797018666565632 * 1 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G015082P01LogY * q11EdgeS005G015082P01LogH0)) + ((2 : Rat) * ((q11EdgeS005G015082P01LogY * q11EdgeS005G015082P01LogP6) / ((1 : Rat) - (q11EdgeS005G015082P01LogY ^ 2))))) + ((q11EdgeS005G015082P01LogUp - q11EdgeS005G015082P01LogDown) / q11EdgeS005G015082P01LogDown)) + ((q11EdgeS005G015082P01LogK : Rat) * L2.hi)) = N3.frac (887397069444271087357433183850029247009554397273024040967487924560938863717898273273705756901582761824937213009604787153650152113342493162321575600351304811051107) (4336242296403883715861135522804508213892929339183585642084638548641259024904258530431221198813127424611818096510286600106083849958885061044496764672797018666565632) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (1445414098801294571953711840934836071297643113061195214028212849547086341634752843477073732937709141537272698836762200035361283319628353681498921557599006222188544 : Nat) := by decide +kernel
  have hInt113 : (225011272343 : Int) * 1445414098801294571953711840934836071297643113061195214028212849547086341634752843477073732937709141537272698836762200035361283319628353681498921557599006222188544 ≤ (295799023146266383660842344255148599294512149819493388682913252723397303978029213831612413397639822607989043313395501901383639590260210826055046146155476358780895 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (295799023146266383660842344255148599294512149819493388682913252723397303978029213831612413397639822607989043313395501901383639590260210826055046146155476358780895 : Int) * 1099511627776 < ((225011272343 : Int)+1) * 1445414098801294571953711840934836071297643113061195214028212849547086341634752843477073732937709141537272698836762200035361283319628353681498921557599006222188544 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G015082P01LogY * q11EdgeS005G015082P01LogH0)) - ((2 : Rat) * ((q11EdgeS005G015082P01LogY * q11EdgeS005G015082P01LogP6) / ((1 : Rat) - (q11EdgeS005G015082P01LogY ^ 2))))) + ((q11EdgeS005G015082P01LogK : Rat) * L2.lo))) = N3.frac (225011272343) 1099511627776 := root129_rdn_cert (225011272343 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (4336242296403883715861135522804508213892929339183585642084638548641259024904258530431221198813127424611818096510286600106083849958885061044496764672797018666565632 : Nat) := by decide +kernel
  have hInt117 : ((225011272345 : Int)-1) * 4336242296403883715861135522804508213892929339183585642084638548641259024904258530431221198813127424611818096510286600106083849958885061044496764672797018666565632 < (887397069444271087357433183850029247009554397273024040967487924560938863717898273273705756901582761824937213009604787153650152113342493162321575600351304811051107 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (887397069444271087357433183850029247009554397273024040967487924560938863717898273273705756901582761824937213009604787153650152113342493162321575600351304811051107 : Int) * 1099511627776 ≤ (225011272345 : Int) * 4336242296403883715861135522804508213892929339183585642084638548641259024904258530431221198813127424611818096510286600106083849958885061044496764672797018666565632 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G015082P01LogY * q11EdgeS005G015082P01LogH0)) + ((2 : Rat) * ((q11EdgeS005G015082P01LogY * q11EdgeS005G015082P01LogP6) / ((1 : Rat) - (q11EdgeS005G015082P01LogY ^ 2))))) + ((q11EdgeS005G015082P01LogUp - q11EdgeS005G015082P01LogDown) / q11EdgeS005G015082P01LogDown)) + ((q11EdgeS005G015082P01LogK : Rat) * L2.hi))) = N3.frac (225011272345) 1099511627776 := root129_rup_cert (225011272345 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G015082P01LogPositive.lo = N3.frac (225011272343) (1099511627776) := by simp only [q11EdgeS005G015082P01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G015082P01LogPositive.hi = N3.frac (225011272345) (1099511627776) := by simp only [q11EdgeS005G015082P01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (225011272343 : Int) * 1099511627776 = (225011272343 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G015082P01LogY * q11EdgeS005G015082P01LogH0)) - ((2 : Rat) * ((q11EdgeS005G015082P01LogY * q11EdgeS005G015082P01LogP6) / ((1 : Rat) - (q11EdgeS005G015082P01LogY ^ 2))))) + ((q11EdgeS005G015082P01LogK : Rat) * L2.lo))) = q11EdgeS005G015082P01LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (225011272345 : Int) * 1099511627776 = (225011272345 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G015082P01LogY * q11EdgeS005G015082P01LogH0)) + ((2 : Rat) * ((q11EdgeS005G015082P01LogY * q11EdgeS005G015082P01LogP6) / ((1 : Rat) - (q11EdgeS005G015082P01LogY ^ 2))))) + ((q11EdgeS005G015082P01LogUp - q11EdgeS005G015082P01LogDown) / q11EdgeS005G015082P01LogDown)) + ((q11EdgeS005G015082P01LogK : Rat) * L2.hi))) = q11EdgeS005G015082P01LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G015082P01LogValue : QI := ⟨((225011272343 : Rat) / 1099511627776), ((225011272345 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G015082P01LogValue_exact : logI q11EdgeS005G015082P01LogArgument = q11EdgeS005G015082P01LogValue := by
  refine q11LogI082_exact q11EdgeS005G015082P01LogArgument q11EdgeS005G015082P01LogK q11EdgeS005G015082P01LogPositive q11EdgeS005G015082P01LogValue q11EdgeS005G015082P01LogK_exact q11EdgeS005G015082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G015082P01LogArgument = N3.frac (46794467345390549719600234764726929) (38134463107492046525163136506250000) := by simp only [q11EdgeS005G015082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (38134463107492046525163136506250000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 38134463107492046525163136506250000 < (46794467345390549719600234764726929 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G015082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G015082P01LogPositive.lo = N3.frac (225011272343) (1099511627776) := by simp only [q11EdgeS005G015082P01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G015082P01LogPositive.hi = N3.frac (225011272345) (1099511627776) := by simp only [q11EdgeS005G015082P01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G015082P01LogValue.lo = N3.frac (225011272343) (1099511627776) := by simp only [q11EdgeS005G015082P01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G015082P01LogValue.hi = N3.frac (225011272345) (1099511627776) := by simp only [q11EdgeS005G015082P01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (225011272343 : Int) * 1099511627776 = (225011272343 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G015082P01LogPositive.lo = q11EdgeS005G015082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (225011272345 : Int) * 1099511627776 = (225011272345 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G015082P01LogPositive.hi = q11EdgeS005G015082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G015082P01AtanMagnitude : Rat := ((57226195617530327 : Rat) / 208613589875000000)
def q11EdgeS005G015082P01AtanReduced : Rat := ((57226195617530327 : Rat) / 208613589875000000)
def q11EdgeS005G015082P01AtanRatio : Rat := ((20291192595121308 : Rat) / 891680555117530327)
def q11EdgeS005G015082P01AtanDown : Rat := ((25020622095 : Rat) / 1099511627776)
def q11EdgeS005G015082P01AtanUp : Rat := ((1563788881 : Rat) / 68719476736)
def q11EdgeS005G015082P01AtanIndex : Nat := 1
theorem q11EdgeS005G015082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G015082P01AtanArgument = q11EdgeS005G015082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS005G015082P01AtanArgument = N3.frac (57226195617530327) (208613589875000000) := by simp only [q11EdgeS005G015082P01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (208613589875000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 208613589875000000 ≤ (57226195617530327 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G015082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G015082P01AtanMagnitude = N3.frac (57226195617530327) (208613589875000000) := by simp only [q11EdgeS005G015082P01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (208613589875000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (208613589875000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (57226195617530327 : Int) * 208613589875000000 = (57226195617530327 : Int) * 208613589875000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G015082P01AtanArgument = q11EdgeS005G015082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G015082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS005G015082P01AtanMagnitude = q11EdgeS005G015082P01AtanReduced := by
  have hBridge1 : q11EdgeS005G015082P01AtanMagnitude = N3.frac (57226195617530327) (208613589875000000) := by simp only [q11EdgeS005G015082P01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (208613589875000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (57226195617530327 : Int) * 1 ≤ (1 : Int) * 208613589875000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G015082P01AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G015082P01AtanReduced = N3.frac (57226195617530327) (208613589875000000) := by simp only [q11EdgeS005G015082P01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (208613589875000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (208613589875000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (57226195617530327 : Int) * 208613589875000000 = (57226195617530327 : Int) * 208613589875000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G015082P01AtanMagnitude = q11EdgeS005G015082P01AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G015082P01AtanIndex_exact : atIdx q11EdgeS005G015082P01AtanReduced = q11EdgeS005G015082P01AtanIndex := by
  have hBridge1 : q11EdgeS005G015082P01AtanReduced = N3.frac (57226195617530327) (208613589875000000) := by simp only [q11EdgeS005G015082P01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (208613589875000000 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 208613589875000000 ≤ (57226195617530327 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G015082P01AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (208613589875000000 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (57226195617530327 : Int) * 8 < (3 : Int) * 208613589875000000 := by decide +kernel
  have hBridge25 : q11EdgeS005G015082P01AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G015082P01AtanIndex]
theorem q11EdgeS005G015082P01AtanRatio_exact : (q11EdgeS005G015082P01AtanReduced - (q11EdgeS005G015082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS005G015082P01AtanReduced * ((q11EdgeS005G015082P01AtanIndex : Rat) / 4)) = q11EdgeS005G015082P01AtanRatio := by
  have hBridge1 : q11EdgeS005G015082P01AtanReduced = N3.frac (57226195617530327) (208613589875000000) := by simp only [q11EdgeS005G015082P01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G015082P01AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G015082P01AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G015082P01AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G015082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (208613589875000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (208613589875000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((57226195617530327 : Int) * 4 - (1 : Int) * 208613589875000000) * (208613589875000000 : Int) = (5072798148780327 : Int) * 208613589875000000 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G015082P01AtanReduced - ((q11EdgeS005G015082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (5072798148780327) (208613589875000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (208613589875000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (834454359500000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (57226195617530327 : Int) * (1 : Int) * (834454359500000000 : Int) = (57226195617530327 : Int) * 208613589875000000 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G015082P01AtanReduced * ((q11EdgeS005G015082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (57226195617530327) (834454359500000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (834454359500000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (834454359500000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 834454359500000000 + (57226195617530327 : Int) * 1) * (834454359500000000 : Int) = (891680555117530327 : Int) * 1 * 834454359500000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G015082P01AtanReduced * ((q11EdgeS005G015082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (891680555117530327) (834454359500000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (208613589875000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (834454359500000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (891680555117530327 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (891680555117530327 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5072798148780327 : Int) * 834454359500000000 * (891680555117530327 : Int) = (20291192595121308 : Int) * 208613589875000000 * (891680555117530327 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G015082P01AtanReduced - ((q11EdgeS005G015082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G015082P01AtanReduced * ((q11EdgeS005G015082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (20291192595121308) (891680555117530327) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G015082P01AtanRatio = N3.frac (20291192595121308) (891680555117530327) := by simp only [q11EdgeS005G015082P01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (891680555117530327 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (891680555117530327 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (20291192595121308 : Int) * 891680555117530327 = (20291192595121308 : Int) * 891680555117530327 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G015082P01AtanReduced - ((q11EdgeS005G015082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G015082P01AtanReduced * ((q11EdgeS005G015082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G015082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G015082P01AtanDown_exact : rdn q11EdgeS005G015082P01AtanRatio = q11EdgeS005G015082P01AtanDown := by
  have hBridge1 : q11EdgeS005G015082P01AtanRatio = N3.frac (20291192595121308) (891680555117530327) := by simp only [q11EdgeS005G015082P01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (891680555117530327 : Nat) := by decide +kernel
  have hInt3 : (25020622095 : Int) * 891680555117530327 ≤ (20291192595121308 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (20291192595121308 : Int) * 1099511627776 < ((25020622095 : Int)+1) * 891680555117530327 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G015082P01AtanRatio) = N3.frac (25020622095) 1099511627776 := root129_rdn_cert (25020622095 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G015082P01AtanDown = N3.frac (25020622095) (1099511627776) := by simp only [q11EdgeS005G015082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (25020622095 : Int) * 1099511627776 = (25020622095 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G015082P01AtanRatio) = q11EdgeS005G015082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G015082P01AtanUp_exact : rup q11EdgeS005G015082P01AtanRatio = q11EdgeS005G015082P01AtanUp := by
  have hBridge1 : q11EdgeS005G015082P01AtanRatio = N3.frac (20291192595121308) (891680555117530327) := by simp only [q11EdgeS005G015082P01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (891680555117530327 : Nat) := by decide +kernel
  have hInt3 : ((25020622096 : Int)-1) * 891680555117530327 < (20291192595121308 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (20291192595121308 : Int) * 1099511627776 ≤ (25020622096 : Int) * 891680555117530327 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G015082P01AtanRatio) = N3.frac (25020622096) 1099511627776 := root129_rup_cert (25020622096 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G015082P01AtanUp = N3.frac (1563788881) (68719476736) := by simp only [q11EdgeS005G015082P01AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (25020622096 : Int) * 68719476736 = (1563788881 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G015082P01AtanRatio) = q11EdgeS005G015082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G015082P01AtanH0 : Rat := ((28399847132608355554171179391833735886489651889969502122926434832837842071178402630362610479934979108999425225670379447711 : Rat) / (11 * 2 ^ 400))
def q11EdgeS005G015082P01AtanH1 : Rat := ((23488559821305138848943743899999085875333662146639253469444886120494655337333253715888378587568771 : Rat) / (33 * 2 ^ 320))
def q11EdgeS005G015082P01AtanH2 : Rat := ((19428131744497407875829845760415250405307720797685297974731777325447048411 : Rat) / (55 * 2 ^ 240))
def q11EdgeS005G015082P01AtanH3 : Rat := ((16070045689892579840053607015315789147516627491911 : Rat) / (77 * 2 ^ 160))
def q11EdgeS005G015082P01AtanH4 : Rat := ((13292549731990733702066711 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G015082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G015082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G015082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G015082P01AtanP1 : Rat := ((626031530020802189025 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G015082P01AtanP2 : Rat := ((391915476580186552445772647568231830450625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G015082P01AtanP3 : Rat := ((245351445442326054938696293823030990888594423328305652179390625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G015082P01AtanP4 : Rat := ((153597740783074754077784338357878935554576456956584473652148031246017836990562890625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G015082P01AtanP5 : Rat := ((96157028670166855637271540907252096939708053565981814276124566226724468341753951302790732641931650390625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G015082P01AtanP6 : Rat := ((60197331780638698676369383088881027772079428641100982102052483675787032575519242414669369620690711079903766238805996337890625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G015082P01AtanH6_exact : hsum (-q11EdgeS005G015082P01AtanDown ^ 2) 6 0 = q11EdgeS005G015082P01AtanH6 := by
  have hBridge1 : q11EdgeS005G015082P01AtanDown = N3.frac (25020622095) (1099511627776) := by simp only [q11EdgeS005G015082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25020622095 : Int) * (25020622095 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (626031530020802189025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G015082P01AtanDown * q11EdgeS005G015082P01AtanDown) = N3.frac (626031530020802189025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082P01AtanDown ^ 2) = (q11EdgeS005G015082P01AtanDown * q11EdgeS005G015082P01AtanDown) := pow_two q11EdgeS005G015082P01AtanDown
  have hBridge8 : (q11EdgeS005G015082P01AtanDown ^ 2) = N3.frac (626031530020802189025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G015082P01AtanDown ^ 2)) = N3.frac (-626031530020802189025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (626031530020802189025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G015082P01AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G015082P01AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G015082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G015082P01AtanH5_exact : hsum (-q11EdgeS005G015082P01AtanDown ^ 2) 5 1 = q11EdgeS005G015082P01AtanH5 := by
  have hBridge1 : q11EdgeS005G015082P01AtanDown = N3.frac (25020622095) (1099511627776) := by simp only [q11EdgeS005G015082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25020622095 : Int) * (25020622095 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (626031530020802189025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G015082P01AtanDown * q11EdgeS005G015082P01AtanDown) = N3.frac (626031530020802189025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082P01AtanDown ^ 2) = (q11EdgeS005G015082P01AtanDown * q11EdgeS005G015082P01AtanDown) := pow_two q11EdgeS005G015082P01AtanDown
  have hBridge8 : (q11EdgeS005G015082P01AtanDown ^ 2) = N3.frac (626031530020802189025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G015082P01AtanDown ^ 2)) = N3.frac (-626031530020802189025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (626031530020802189025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G015082P01AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G015082P01AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G015082P01AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G015082P01AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-626031530020802189025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G015082P01AtanDown ^ 2)) * q11EdgeS005G015082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G015082P01AtanDown ^ 2)) * q11EdgeS005G015082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G015082P01AtanDown ^ 2)) * q11EdgeS005G015082P01AtanH6)) = q11EdgeS005G015082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G015082P01AtanDown ^ 2) 5 0 q11EdgeS005G015082P01AtanH6 q11EdgeS005G015082P01AtanH5 q11EdgeS005G015082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_e3174bd7eb73fdae : q11EdgeS005G015082P01AtanH4 = N3.frac (13292549731990733702066711) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G015082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082P01AtanH4_exact : hsum (-q11EdgeS005G015082P01AtanDown ^ 2) 4 2 = q11EdgeS005G015082P01AtanH4 := by
  have hBridge1 : q11EdgeS005G015082P01AtanDown = N3.frac (25020622095) (1099511627776) := by simp only [q11EdgeS005G015082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25020622095 : Int) * (25020622095 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (626031530020802189025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G015082P01AtanDown * q11EdgeS005G015082P01AtanDown) = N3.frac (626031530020802189025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082P01AtanDown ^ 2) = (q11EdgeS005G015082P01AtanDown * q11EdgeS005G015082P01AtanDown) := pow_two q11EdgeS005G015082P01AtanDown
  have hBridge8 : (q11EdgeS005G015082P01AtanDown ^ 2) = N3.frac (626031530020802189025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G015082P01AtanDown ^ 2)) = N3.frac (-626031530020802189025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (626031530020802189025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G015082P01AtanH4 = N3.frac (13292549731990733702066711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e3174bd7eb73fdae
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G015082P01AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G015082P01AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-626031530020802189025 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-626031530020802189025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G015082P01AtanDown ^ 2)) * q11EdgeS005G015082P01AtanH5) = N3.frac (-626031530020802189025) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-626031530020802189025 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13292549731990733702066711 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G015082P01AtanDown ^ 2)) * q11EdgeS005G015082P01AtanH5)) = N3.frac (13292549731990733702066711) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13292549731990733702066711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13292549731990733702066711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G015082P01AtanDown ^ 2)) * q11EdgeS005G015082P01AtanH5)) = q11EdgeS005G015082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G015082P01AtanDown ^ 2) 4 1 q11EdgeS005G015082P01AtanH5 q11EdgeS005G015082P01AtanH4 q11EdgeS005G015082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_ed5b16e8e0f0cd0e : q11EdgeS005G015082P01AtanH3 = N3.frac (16070045689892579840053607015315789147516627491911) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G015082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082P01AtanH3_exact : hsum (-q11EdgeS005G015082P01AtanDown ^ 2) 3 3 = q11EdgeS005G015082P01AtanH3 := by
  have hBridge1 : q11EdgeS005G015082P01AtanDown = N3.frac (25020622095) (1099511627776) := by simp only [q11EdgeS005G015082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25020622095 : Int) * (25020622095 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (626031530020802189025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G015082P01AtanDown * q11EdgeS005G015082P01AtanDown) = N3.frac (626031530020802189025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082P01AtanDown ^ 2) = (q11EdgeS005G015082P01AtanDown * q11EdgeS005G015082P01AtanDown) := pow_two q11EdgeS005G015082P01AtanDown
  have hBridge8 : (q11EdgeS005G015082P01AtanDown ^ 2) = N3.frac (626031530020802189025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G015082P01AtanDown ^ 2)) = N3.frac (-626031530020802189025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (626031530020802189025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G015082P01AtanH3 = N3.frac (16070045689892579840053607015315789147516627491911) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ed5b16e8e0f0cd0e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G015082P01AtanH4 = N3.frac (13292549731990733702066711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e3174bd7eb73fdae
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-626031530020802189025 : Int) * (13292549731990733702066711 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-924617249621751455275163509046295528375782975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G015082P01AtanDown ^ 2)) * q11EdgeS005G015082P01AtanH4) = N3.frac (-924617249621751455275163509046295528375782975) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-924617249621751455275163509046295528375782975 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16070045689892579840053607015315789147516627491911 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G015082P01AtanDown ^ 2)) * q11EdgeS005G015082P01AtanH4)) = N3.frac (16070045689892579840053607015315789147516627491911) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16070045689892579840053607015315789147516627491911 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16070045689892579840053607015315789147516627491911 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G015082P01AtanDown ^ 2)) * q11EdgeS005G015082P01AtanH4)) = q11EdgeS005G015082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G015082P01AtanDown ^ 2) 3 2 q11EdgeS005G015082P01AtanH4 q11EdgeS005G015082P01AtanH3 q11EdgeS005G015082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_fbe5f89f2c98c24b : q11EdgeS005G015082P01AtanH2 = N3.frac (19428131744497407875829845760415250405307720797685297974731777325447048411) (((55 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G015082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082P01AtanH2_exact : hsum (-q11EdgeS005G015082P01AtanDown ^ 2) 2 4 = q11EdgeS005G015082P01AtanH2 := by
  have hBridge1 : q11EdgeS005G015082P01AtanDown = N3.frac (25020622095) (1099511627776) := by simp only [q11EdgeS005G015082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25020622095 : Int) * (25020622095 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (626031530020802189025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G015082P01AtanDown * q11EdgeS005G015082P01AtanDown) = N3.frac (626031530020802189025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082P01AtanDown ^ 2) = (q11EdgeS005G015082P01AtanDown * q11EdgeS005G015082P01AtanDown) := pow_two q11EdgeS005G015082P01AtanDown
  have hBridge8 : (q11EdgeS005G015082P01AtanDown ^ 2) = N3.frac (626031530020802189025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G015082P01AtanDown ^ 2)) = N3.frac (-626031530020802189025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (626031530020802189025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G015082P01AtanH2 = N3.frac (19428131744497407875829845760415250405307720797685297974731777325447048411) (((55 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_fbe5f89f2c98c24b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G015082P01AtanH3 = N3.frac (16070045689892579840053607015315789147516627491911) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ed5b16e8e0f0cd0e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((11 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-626031530020802189025 : Int) * (16070045689892579840053607015315789147516627491911 : Int) * (((11 * 2 ^ 240 : Nat) : Int) : Int) = (-1437193612963949917285349551370653758920413589302112921178177754353825 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G015082P01AtanDown ^ 2)) * q11EdgeS005G015082P01AtanH3) = N3.frac (-1437193612963949917285349551370653758920413589302112921178177754353825) (((11 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 240 : Nat) : Int) + (-1437193612963949917285349551370653758920413589302112921178177754353825 : Int) * 5) * (((55 * 2 ^ 240 : Nat) : Int) : Int) = (19428131744497407875829845760415250405307720797685297974731777325447048411 : Int) * 5 * ((11 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G015082P01AtanDown ^ 2)) * q11EdgeS005G015082P01AtanH3)) = N3.frac (19428131744497407875829845760415250405307720797685297974731777325447048411) (((55 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (19428131744497407875829845760415250405307720797685297974731777325447048411 : Int) * ((55 * 2 ^ 240 : Nat) : Int) = (19428131744497407875829845760415250405307720797685297974731777325447048411 : Int) * ((55 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G015082P01AtanDown ^ 2)) * q11EdgeS005G015082P01AtanH3)) = q11EdgeS005G015082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G015082P01AtanDown ^ 2) 2 3 q11EdgeS005G015082P01AtanH3 q11EdgeS005G015082P01AtanH2 q11EdgeS005G015082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_1248fce0df1a56cf : q11EdgeS005G015082P01AtanH1 = N3.frac (23488559821305138848943743899999085875333662146639253469444886120494655337333253715888378587568771) (((33 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G015082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082P01AtanH1_exact : hsum (-q11EdgeS005G015082P01AtanDown ^ 2) 1 5 = q11EdgeS005G015082P01AtanH1 := by
  have hBridge1 : q11EdgeS005G015082P01AtanDown = N3.frac (25020622095) (1099511627776) := by simp only [q11EdgeS005G015082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25020622095 : Int) * (25020622095 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (626031530020802189025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G015082P01AtanDown * q11EdgeS005G015082P01AtanDown) = N3.frac (626031530020802189025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082P01AtanDown ^ 2) = (q11EdgeS005G015082P01AtanDown * q11EdgeS005G015082P01AtanDown) := pow_two q11EdgeS005G015082P01AtanDown
  have hBridge8 : (q11EdgeS005G015082P01AtanDown ^ 2) = N3.frac (626031530020802189025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G015082P01AtanDown ^ 2)) = N3.frac (-626031530020802189025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (626031530020802189025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G015082P01AtanH1 = N3.frac (23488559821305138848943743899999085875333662146639253469444886120494655337333253715888378587568771) (((33 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1248fce0df1a56cf
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G015082P01AtanH2 = N3.frac (19428131744497407875829845760415250405307720797685297974731777325447048411) (((55 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_fbe5f89f2c98c24b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt22 : (((11 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-626031530020802189025 : Int) * (19428131744497407875829845760415250405307720797685297974731777325447048411 : Int) * (((11 * 2 ^ 320 : Nat) : Int) : Int) = (-2432524608290685800498289288662461765362533094642333324190521849920548751264111454734789577855 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((55 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G015082P01AtanDown ^ 2)) * q11EdgeS005G015082P01AtanH2) = N3.frac (-2432524608290685800498289288662461765362533094642333324190521849920548751264111454734789577855) (((11 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((33 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 33 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 32)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 320 : Nat) : Int) + (-2432524608290685800498289288662461765362533094642333324190521849920548751264111454734789577855 : Int) * 3) * (((33 * 2 ^ 320 : Nat) : Int) : Int) = (23488559821305138848943743899999085875333662146639253469444886120494655337333253715888378587568771 : Int) * 3 * ((11 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G015082P01AtanDown ^ 2)) * q11EdgeS005G015082P01AtanH2)) = N3.frac (23488559821305138848943743899999085875333662146639253469444886120494655337333253715888378587568771) (((33 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((33 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 33 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 32)
  have hInt31 : (((33 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 33 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 32)
  have hInt32 : (23488559821305138848943743899999085875333662146639253469444886120494655337333253715888378587568771 : Int) * ((33 * 2 ^ 320 : Nat) : Int) = (23488559821305138848943743899999085875333662146639253469444886120494655337333253715888378587568771 : Int) * ((33 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G015082P01AtanDown ^ 2)) * q11EdgeS005G015082P01AtanH2)) = q11EdgeS005G015082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G015082P01AtanDown ^ 2) 1 4 q11EdgeS005G015082P01AtanH2 q11EdgeS005G015082P01AtanH1 q11EdgeS005G015082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_b50acd6eb3f9ac2b : q11EdgeS005G015082P01AtanH0 = N3.frac (28399847132608355554171179391833735886489651889969502122926434832837842071178402630362610479934979108999425225670379447711) (((11 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G015082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082P01AtanH0_exact : hsum (-q11EdgeS005G015082P01AtanDown ^ 2) 0 6 = q11EdgeS005G015082P01AtanH0 := by
  have hBridge1 : q11EdgeS005G015082P01AtanDown = N3.frac (25020622095) (1099511627776) := by simp only [q11EdgeS005G015082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25020622095 : Int) * (25020622095 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (626031530020802189025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G015082P01AtanDown * q11EdgeS005G015082P01AtanDown) = N3.frac (626031530020802189025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082P01AtanDown ^ 2) = (q11EdgeS005G015082P01AtanDown * q11EdgeS005G015082P01AtanDown) := pow_two q11EdgeS005G015082P01AtanDown
  have hBridge8 : (q11EdgeS005G015082P01AtanDown ^ 2) = N3.frac (626031530020802189025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G015082P01AtanDown ^ 2)) = N3.frac (-626031530020802189025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (626031530020802189025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G015082P01AtanH0 = N3.frac (28399847132608355554171179391833735886489651889969502122926434832837842071178402630362610479934979108999425225670379447711) (((11 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b50acd6eb3f9ac2b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G015082P01AtanH1 = N3.frac (23488559821305138848943743899999085875333662146639253469444886120494655337333253715888378587568771) (((33 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1248fce0df1a56cf
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((33 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 33 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 32)
  have hInt22 : (((11 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-626031530020802189025 : Int) * (23488559821305138848943743899999085875333662146639253469444886120494655337333253715888378587568771 : Int) * (((11 * 2 ^ 400 : Nat) : Int) : Int) = (-4901526347638932043931500199394731137111831151956518210818089109281771006850510563488406146537036795509666029842979425 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((33 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G015082P01AtanDown ^ 2)) * q11EdgeS005G015082P01AtanH1) = N3.frac (-4901526347638932043931500199394731137111831151956518210818089109281771006850510563488406146537036795509666029842979425) (((11 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((11 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 400 : Nat) : Int) + (-4901526347638932043931500199394731137111831151956518210818089109281771006850510563488406146537036795509666029842979425 : Int) * 1) * (((11 * 2 ^ 400 : Nat) : Int) : Int) = (28399847132608355554171179391833735886489651889969502122926434832837842071178402630362610479934979108999425225670379447711 : Int) * 1 * ((11 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G015082P01AtanDown ^ 2)) * q11EdgeS005G015082P01AtanH1)) = N3.frac (28399847132608355554171179391833735886489651889969502122926434832837842071178402630362610479934979108999425225670379447711) (((11 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((11 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt31 : (((11 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt32 : (28399847132608355554171179391833735886489651889969502122926434832837842071178402630362610479934979108999425225670379447711 : Int) * ((11 * 2 ^ 400 : Nat) : Int) = (28399847132608355554171179391833735886489651889969502122926434832837842071178402630362610479934979108999425225670379447711 : Int) * ((11 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G015082P01AtanDown ^ 2)) * q11EdgeS005G015082P01AtanH1)) = q11EdgeS005G015082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G015082P01AtanDown ^ 2) 0 5 q11EdgeS005G015082P01AtanH1 q11EdgeS005G015082P01AtanH0 q11EdgeS005G015082P01AtanH1_exact hBridge33
theorem q11EdgeS005G015082P01AtanP0_exact : (q11EdgeS005G015082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G015082P01AtanP0 := by
  have hBridge1 : q11EdgeS005G015082P01AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G015082P01AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G015082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_fb3cd00b2b42e642 : q11EdgeS005G015082P01AtanP1 = N3.frac (626031530020802189025) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G015082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082P01AtanP1_exact : (q11EdgeS005G015082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G015082P01AtanP1 := by
  have hBridge1 : q11EdgeS005G015082P01AtanP1 = N3.frac (626031530020802189025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_fb3cd00b2b42e642
  have hBridge2 : q11EdgeS005G015082P01AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G015082P01AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G015082P01AtanDown = N3.frac (25020622095) (1099511627776) := by simp only [q11EdgeS005G015082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25020622095 : Int) * (25020622095 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (626031530020802189025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G015082P01AtanDown * q11EdgeS005G015082P01AtanDown) = N3.frac (626031530020802189025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G015082P01AtanDown ^ 2) = (q11EdgeS005G015082P01AtanDown * q11EdgeS005G015082P01AtanDown) := pow_two q11EdgeS005G015082P01AtanDown
  have hBridge10 : (q11EdgeS005G015082P01AtanDown ^ 2) = N3.frac (626031530020802189025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (626031530020802189025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (626031530020802189025 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G015082P01AtanP0 * (q11EdgeS005G015082P01AtanDown ^ 2)) = N3.frac (626031530020802189025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (626031530020802189025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (626031530020802189025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G015082P01AtanP0 * (q11EdgeS005G015082P01AtanDown ^ 2)) = q11EdgeS005G015082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G015082P01AtanDown ^ 2) 0 q11EdgeS005G015082P01AtanP0 q11EdgeS005G015082P01AtanP1 q11EdgeS005G015082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_97973a259fb48a26 : q11EdgeS005G015082P01AtanP2 = N3.frac (391915476580186552445772647568231830450625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G015082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082P01AtanP2_exact : (q11EdgeS005G015082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G015082P01AtanP2 := by
  have hBridge1 : q11EdgeS005G015082P01AtanP2 = N3.frac (391915476580186552445772647568231830450625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_97973a259fb48a26
  have hBridge2 : q11EdgeS005G015082P01AtanP1 = N3.frac (626031530020802189025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_fb3cd00b2b42e642
  have hBridge3 : q11EdgeS005G015082P01AtanDown = N3.frac (25020622095) (1099511627776) := by simp only [q11EdgeS005G015082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25020622095 : Int) * (25020622095 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (626031530020802189025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G015082P01AtanDown * q11EdgeS005G015082P01AtanDown) = N3.frac (626031530020802189025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G015082P01AtanDown ^ 2) = (q11EdgeS005G015082P01AtanDown * q11EdgeS005G015082P01AtanDown) := pow_two q11EdgeS005G015082P01AtanDown
  have hBridge10 : (q11EdgeS005G015082P01AtanDown ^ 2) = N3.frac (626031530020802189025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (626031530020802189025 : Int) * (626031530020802189025 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (391915476580186552445772647568231830450625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G015082P01AtanP1 * (q11EdgeS005G015082P01AtanDown ^ 2)) = N3.frac (391915476580186552445772647568231830450625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (391915476580186552445772647568231830450625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (391915476580186552445772647568231830450625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G015082P01AtanP1 * (q11EdgeS005G015082P01AtanDown ^ 2)) = q11EdgeS005G015082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G015082P01AtanDown ^ 2) 1 q11EdgeS005G015082P01AtanP1 q11EdgeS005G015082P01AtanP2 q11EdgeS005G015082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_cefc34b34d90eefd : q11EdgeS005G015082P01AtanP3 = N3.frac (245351445442326054938696293823030990888594423328305652179390625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G015082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082P01AtanP3_exact : (q11EdgeS005G015082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G015082P01AtanP3 := by
  have hBridge1 : q11EdgeS005G015082P01AtanP3 = N3.frac (245351445442326054938696293823030990888594423328305652179390625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_cefc34b34d90eefd
  have hBridge2 : q11EdgeS005G015082P01AtanP2 = N3.frac (391915476580186552445772647568231830450625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_97973a259fb48a26
  have hBridge3 : q11EdgeS005G015082P01AtanDown = N3.frac (25020622095) (1099511627776) := by simp only [q11EdgeS005G015082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25020622095 : Int) * (25020622095 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (626031530020802189025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G015082P01AtanDown * q11EdgeS005G015082P01AtanDown) = N3.frac (626031530020802189025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G015082P01AtanDown ^ 2) = (q11EdgeS005G015082P01AtanDown * q11EdgeS005G015082P01AtanDown) := pow_two q11EdgeS005G015082P01AtanDown
  have hBridge10 : (q11EdgeS005G015082P01AtanDown ^ 2) = N3.frac (626031530020802189025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (391915476580186552445772647568231830450625 : Int) * (626031530020802189025 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (245351445442326054938696293823030990888594423328305652179390625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G015082P01AtanP2 * (q11EdgeS005G015082P01AtanDown ^ 2)) = N3.frac (245351445442326054938696293823030990888594423328305652179390625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (245351445442326054938696293823030990888594423328305652179390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (245351445442326054938696293823030990888594423328305652179390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G015082P01AtanP2 * (q11EdgeS005G015082P01AtanDown ^ 2)) = q11EdgeS005G015082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G015082P01AtanDown ^ 2) 2 q11EdgeS005G015082P01AtanP2 q11EdgeS005G015082P01AtanP3 q11EdgeS005G015082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_384de9bbb6553269 : q11EdgeS005G015082P01AtanP4 = N3.frac (153597740783074754077784338357878935554576456956584473652148031246017836990562890625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G015082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082P01AtanP4_exact : (q11EdgeS005G015082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G015082P01AtanP4 := by
  have hBridge1 : q11EdgeS005G015082P01AtanP4 = N3.frac (153597740783074754077784338357878935554576456956584473652148031246017836990562890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_384de9bbb6553269
  have hBridge2 : q11EdgeS005G015082P01AtanP3 = N3.frac (245351445442326054938696293823030990888594423328305652179390625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_cefc34b34d90eefd
  have hBridge3 : q11EdgeS005G015082P01AtanDown = N3.frac (25020622095) (1099511627776) := by simp only [q11EdgeS005G015082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25020622095 : Int) * (25020622095 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (626031530020802189025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G015082P01AtanDown * q11EdgeS005G015082P01AtanDown) = N3.frac (626031530020802189025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G015082P01AtanDown ^ 2) = (q11EdgeS005G015082P01AtanDown * q11EdgeS005G015082P01AtanDown) := pow_two q11EdgeS005G015082P01AtanDown
  have hBridge10 : (q11EdgeS005G015082P01AtanDown ^ 2) = N3.frac (626031530020802189025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (245351445442326054938696293823030990888594423328305652179390625 : Int) * (626031530020802189025 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (153597740783074754077784338357878935554576456956584473652148031246017836990562890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G015082P01AtanP3 * (q11EdgeS005G015082P01AtanDown ^ 2)) = N3.frac (153597740783074754077784338357878935554576456956584473652148031246017836990562890625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (153597740783074754077784338357878935554576456956584473652148031246017836990562890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (153597740783074754077784338357878935554576456956584473652148031246017836990562890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G015082P01AtanP3 * (q11EdgeS005G015082P01AtanDown ^ 2)) = q11EdgeS005G015082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G015082P01AtanDown ^ 2) 3 q11EdgeS005G015082P01AtanP3 q11EdgeS005G015082P01AtanP4 q11EdgeS005G015082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_5793e823e7c6ed8e : q11EdgeS005G015082P01AtanP5 = N3.frac (96157028670166855637271540907252096939708053565981814276124566226724468341753951302790732641931650390625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G015082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082P01AtanP5_exact : (q11EdgeS005G015082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G015082P01AtanP5 := by
  have hBridge1 : q11EdgeS005G015082P01AtanP5 = N3.frac (96157028670166855637271540907252096939708053565981814276124566226724468341753951302790732641931650390625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5793e823e7c6ed8e
  have hBridge2 : q11EdgeS005G015082P01AtanP4 = N3.frac (153597740783074754077784338357878935554576456956584473652148031246017836990562890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_384de9bbb6553269
  have hBridge3 : q11EdgeS005G015082P01AtanDown = N3.frac (25020622095) (1099511627776) := by simp only [q11EdgeS005G015082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25020622095 : Int) * (25020622095 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (626031530020802189025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G015082P01AtanDown * q11EdgeS005G015082P01AtanDown) = N3.frac (626031530020802189025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G015082P01AtanDown ^ 2) = (q11EdgeS005G015082P01AtanDown * q11EdgeS005G015082P01AtanDown) := pow_two q11EdgeS005G015082P01AtanDown
  have hBridge10 : (q11EdgeS005G015082P01AtanDown ^ 2) = N3.frac (626031530020802189025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (153597740783074754077784338357878935554576456956584473652148031246017836990562890625 : Int) * (626031530020802189025 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (96157028670166855637271540907252096939708053565981814276124566226724468341753951302790732641931650390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G015082P01AtanP4 * (q11EdgeS005G015082P01AtanDown ^ 2)) = N3.frac (96157028670166855637271540907252096939708053565981814276124566226724468341753951302790732641931650390625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (96157028670166855637271540907252096939708053565981814276124566226724468341753951302790732641931650390625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (96157028670166855637271540907252096939708053565981814276124566226724468341753951302790732641931650390625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G015082P01AtanP4 * (q11EdgeS005G015082P01AtanDown ^ 2)) = q11EdgeS005G015082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G015082P01AtanDown ^ 2) 4 q11EdgeS005G015082P01AtanP4 q11EdgeS005G015082P01AtanP5 q11EdgeS005G015082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_819126b040769835 : q11EdgeS005G015082P01AtanP6 = N3.frac (60197331780638698676369383088881027772079428641100982102052483675787032575519242414669369620690711079903766238805996337890625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G015082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082P01AtanP6_exact : (q11EdgeS005G015082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G015082P01AtanP6 := by
  have hBridge1 : q11EdgeS005G015082P01AtanP6 = N3.frac (60197331780638698676369383088881027772079428641100982102052483675787032575519242414669369620690711079903766238805996337890625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_819126b040769835
  have hBridge2 : q11EdgeS005G015082P01AtanP5 = N3.frac (96157028670166855637271540907252096939708053565981814276124566226724468341753951302790732641931650390625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5793e823e7c6ed8e
  have hBridge3 : q11EdgeS005G015082P01AtanDown = N3.frac (25020622095) (1099511627776) := by simp only [q11EdgeS005G015082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25020622095 : Int) * (25020622095 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (626031530020802189025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G015082P01AtanDown * q11EdgeS005G015082P01AtanDown) = N3.frac (626031530020802189025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G015082P01AtanDown ^ 2) = (q11EdgeS005G015082P01AtanDown * q11EdgeS005G015082P01AtanDown) := pow_two q11EdgeS005G015082P01AtanDown
  have hBridge10 : (q11EdgeS005G015082P01AtanDown ^ 2) = N3.frac (626031530020802189025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (96157028670166855637271540907252096939708053565981814276124566226724468341753951302790732641931650390625 : Int) * (626031530020802189025 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (60197331780638698676369383088881027772079428641100982102052483675787032575519242414669369620690711079903766238805996337890625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G015082P01AtanP5 * (q11EdgeS005G015082P01AtanDown ^ 2)) = N3.frac (60197331780638698676369383088881027772079428641100982102052483675787032575519242414669369620690711079903766238805996337890625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (60197331780638698676369383088881027772079428641100982102052483675787032575519242414669369620690711079903766238805996337890625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (60197331780638698676369383088881027772079428641100982102052483675787032575519242414669369620690711079903766238805996337890625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G015082P01AtanP5 * (q11EdgeS005G015082P01AtanDown ^ 2)) = q11EdgeS005G015082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G015082P01AtanDown ^ 2) 5 q11EdgeS005G015082P01AtanP5 q11EdgeS005G015082P01AtanP6 q11EdgeS005G015082P01AtanP5_exact hBridge19
def q11EdgeS005G015082P01AtanSeries : QI := ⟨((11167529575045173196740037186046589551404778735163953079140642513892327784945327728784950957291513785369695064745267452580690156015306163925704574845068215835 : Rat) / (143 * 2 ^ 520)), ((11167529575491583239468359918305593230246109847785696485372342170344942385445749793630153965531735031390653443417448570776807535737979680332429735310371617253 : Rat) / (143 * 2 ^ 520))⟩
def q11EdgeS005G015082P01AtanShifted : QI := ⟨((62661719200245638191424017216667578888197685807579485991451623333120603107164185452969113805296657713737460718250332279057246660849185813384174519753372064390189672960766423 : Rat) / (68187713623046875 * 2 ^ 520)), ((62661719200458503088060021091283095964729927117170008107302657928788016472549160094534787482486525716378415883773274402259508944294379714019909843062918955356222695863078441 : Rat) / (68187713623046875 * 2 ^ 520))⟩
def q11EdgeS005G015082P01AtanPositive : QI := ⟨((62661719200245638191424017216667578888197685807579485991451623333120603107164185452969113805296657713737460718250332279057246660849185813384174519753372064390189672960766423 : Rat) / (68187713623046875 * 2 ^ 520)), ((62661719200458503088060021091283095964729927117170008107302657928788016472549160094534787482486525716378415883773274402259508944294379714019909843062918955356222695863078441 : Rat) / (68187713623046875 * 2 ^ 520))⟩
def q11EdgeS005G015082P01AtanValue : QI := ⟨((147186596599 : Rat) / 549755813888), ((18398324575 : Rat) / 68719476736)⟩
private theorem root158SharedFracBridge_a68a03b12fa038bb : q11EdgeS005G015082P01AtanSeries.lo = N3.frac (11167529575045173196740037186046589551404778735163953079140642513892327784945327728784950957291513785369695064745267452580690156015306163925704574845068215835) (((143 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G015082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_42d48150e23cf2d6 : q11EdgeS005G015082P01AtanSeries.hi = N3.frac (11167529575491583239468359918305593230246109847785696485372342170344942385445749793630153965531735031390653443417448570776807535737979680332429735310371617253) (((143 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G015082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082P01AtanSeries_exact : atser q11EdgeS005G015082P01AtanRatio = q11EdgeS005G015082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G015082P01AtanRatio q11EdgeS005G015082P01AtanDown q11EdgeS005G015082P01AtanUp q11EdgeS005G015082P01AtanH0 q11EdgeS005G015082P01AtanP6 q11EdgeS005G015082P01AtanSeries
    q11EdgeS005G015082P01AtanDown_exact q11EdgeS005G015082P01AtanUp_exact q11EdgeS005G015082P01AtanH0_exact q11EdgeS005G015082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G015082P01AtanDown = N3.frac (25020622095) (1099511627776) := by simp only [q11EdgeS005G015082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G015082P01AtanUp = N3.frac (1563788881) (68719476736) := by simp only [q11EdgeS005G015082P01AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G015082P01AtanH0 = N3.frac (28399847132608355554171179391833735886489651889969502122926434832837842071178402630362610479934979108999425225670379447711) (((11 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b50acd6eb3f9ac2b
  have hBridge7 : q11EdgeS005G015082P01AtanP6 = N3.frac (60197331780638698676369383088881027772079428641100982102052483675787032575519242414669369620690711079903766238805996337890625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_819126b040769835
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1099511627776 ≤ (25020622095 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G015082P01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((11 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt14 : (((11 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt15 : (25020622095 : Int) * (28399847132608355554171179391833735886489651889969502122926434832837842071178402630362610479934979108999425225670379447711 : Int) * (((11 * 2 ^ 440 : Nat) : Int) : Int) = (710581842660763015960311380503523834687897396067029433693042561438080142878246903540056849636139692457994432143708657196431743774545 : Int) * 1099511627776 * ((11 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G015082P01AtanDown * q11EdgeS005G015082P01AtanH0) = N3.frac (710581842660763015960311380503523834687897396067029433693042561438080142878246903540056849636139692457994432143708657196431743774545) (((11 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (25020622095 : Int) * (60197331780638698676369383088881027772079428641100982102052483675787032575519242414669369620690711079903766238805996337890625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1506174689610694317314015040895175992300399176352507057908813917908023843773521512858137581651175774807101484028384358390315257568359375 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G015082P01AtanDown * q11EdgeS005G015082P01AtanP6) = N3.frac (1506174689610694317314015040895175992300399176352507057908813917908023843773521512858137581651175774807101484028384358390315257568359375) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1506174689610694317314015040895175992300399176352507057908813917908023843773521512858137581651175774807101484028384358390315257568359375 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1506174689610694317314015040895175992300399176352507057908813917908023843773521512858137581651175774807101484028384358390315257568359375 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G015082P01AtanDown * q11EdgeS005G015082P01AtanP6) / (13 : Rat)) = N3.frac (1506174689610694317314015040895175992300399176352507057908813917908023843773521512858137581651175774807101484028384358390315257568359375) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((11 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((143 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt32 : ((710581842660763015960311380503523834687897396067029433693042561438080142878246903540056849636139692457994432143708657196431743774545 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1506174689610694317314015040895175992300399176352507057908813917908023843773521512858137581651175774807101484028384358390315257568359375 : Int) * ((11 * 2 ^ 440 : Nat) : Int)) * (((143 * 2 ^ 520 : Nat) : Int) : Int) = (11167529575045173196740037186046589551404778735163953079140642513892327784945327728784950957291513785369695064745267452580690156015306163925704574845068215835 : Int) * ((11 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G015082P01AtanDown * q11EdgeS005G015082P01AtanH0) - ((q11EdgeS005G015082P01AtanDown * q11EdgeS005G015082P01AtanP6) / (13 : Rat))) = N3.frac (11167529575045173196740037186046589551404778735163953079140642513892327784945327728784950957291513785369695064745267452580690156015306163925704574845068215835) (((143 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((11 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((143 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt37 : ((710581842660763015960311380503523834687897396067029433693042561438080142878246903540056849636139692457994432143708657196431743774545 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1506174689610694317314015040895175992300399176352507057908813917908023843773521512858137581651175774807101484028384358390315257568359375 : Int) * ((11 * 2 ^ 440 : Nat) : Int)) * (((143 * 2 ^ 520 : Nat) : Int) : Int) = (11167529575045173196773173029218024826385687066063646950971251295772082940219321634978927481854531258652574091541593319626446388663930619810291510511572122085 : Int) * ((11 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G015082P01AtanDown * q11EdgeS005G015082P01AtanH0) + ((q11EdgeS005G015082P01AtanDown * q11EdgeS005G015082P01AtanP6) / (13 : Rat))) = N3.frac (11167529575045173196773173029218024826385687066063646950971251295772082940219321634978927481854531258652574091541593319626446388663930619810291510511572122085) (((143 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1563788881 : Int) * 1099511627776 - (25020622095 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := by decide +kernel
  have hBridge43 : (q11EdgeS005G015082P01AtanUp - q11EdgeS005G015082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((143 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((143 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt47 : ((11167529575045173196773173029218024826385687066063646950971251295772082940219321634978927481854531258652574091541593319626446388663930619810291510511572122085 : Int) * 1099511627776 + (1 : Int) * ((143 * 2 ^ 520 : Nat) : Int)) * (((143 * 2 ^ 520 : Nat) : Int) : Int) = (11167529575491583239468359918305593230246109847785696485372342170344942385445749793630153965531735031390653443417448570776807535737979680332429735310371617253 : Int) * ((143 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G015082P01AtanDown * q11EdgeS005G015082P01AtanH0) + ((q11EdgeS005G015082P01AtanDown * q11EdgeS005G015082P01AtanP6) / (13 : Rat))) + (q11EdgeS005G015082P01AtanUp - q11EdgeS005G015082P01AtanDown)) = N3.frac (11167529575491583239468359918305593230246109847785696485372342170344942385445749793630153965531735031390653443417448570776807535737979680332429735310371617253) (((143 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G015082P01AtanSeries.lo = N3.frac (11167529575045173196740037186046589551404778735163953079140642513892327784945327728784950957291513785369695064745267452580690156015306163925704574845068215835) (((143 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a68a03b12fa038bb
  have hBridge52 : q11EdgeS005G015082P01AtanSeries.hi = N3.frac (11167529575491583239468359918305593230246109847785696485372342170344942385445749793630153965531735031390653443417448570776807535737979680332429735310371617253) (((143 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_42d48150e23cf2d6
  have hInt53 : (((143 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt54 : (((143 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt55 : (11167529575045173196740037186046589551404778735163953079140642513892327784945327728784950957291513785369695064745267452580690156015306163925704574845068215835 : Int) * ((143 * 2 ^ 520 : Nat) : Int) = (11167529575045173196740037186046589551404778735163953079140642513892327784945327728784950957291513785369695064745267452580690156015306163925704574845068215835 : Int) * ((143 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G015082P01AtanDown * q11EdgeS005G015082P01AtanH0) - ((q11EdgeS005G015082P01AtanDown * q11EdgeS005G015082P01AtanP6) / (13 : Rat))) = q11EdgeS005G015082P01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((143 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt58 : (((143 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt59 : (11167529575491583239468359918305593230246109847785696485372342170344942385445749793630153965531735031390653443417448570776807535737979680332429735310371617253 : Int) * ((143 * 2 ^ 520 : Nat) : Int) = (11167529575491583239468359918305593230246109847785696485372342170344942385445749793630153965531735031390653443417448570776807535737979680332429735310371617253 : Int) * ((143 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G015082P01AtanDown * q11EdgeS005G015082P01AtanH0) + ((q11EdgeS005G015082P01AtanDown * q11EdgeS005G015082P01AtanP6) / (13 : Rat))) + (q11EdgeS005G015082P01AtanUp - q11EdgeS005G015082P01AtanDown)) = q11EdgeS005G015082P01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_96ccc6c04b8917d8 : q11EdgeS005G015082P01AtanShifted.lo = N3.frac (62661719200245638191424017216667578888197685807579485991451623333120603107164185452969113805296657713737460718250332279057246660849185813384174519753372064390189672960766423) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G015082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_17e80b82482ca659 : q11EdgeS005G015082P01AtanShifted.hi = N3.frac (62661719200458503088060021091283095964729927117170008107302657928788016472549160094534787482486525716378415883773274402259508944294379714019909843062918955356222695863078441) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G015082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082P01AtanShifted_exact : atanS q11EdgeS005G015082P01AtanReduced = q11EdgeS005G015082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G015082P01AtanReduced q11EdgeS005G015082P01AtanRatio q11EdgeS005G015082P01AtanIndex q11EdgeS005G015082P01AtanSeries q11EdgeS005G015082P01AtanShifted
    q11EdgeS005G015082P01AtanIndex_exact q11EdgeS005G015082P01AtanRatio_exact q11EdgeS005G015082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G015082P01AtanSeries.lo = N3.frac (11167529575045173196740037186046589551404778735163953079140642513892327784945327728784950957291513785369695064745267452580690156015306163925704574845068215835) (((143 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a68a03b12fa038bb
  have hBridge9 : q11EdgeS005G015082P01AtanSeries.hi = N3.frac (11167529575491583239468359918305593230246109847785696485372342170344942385445749793630153965531735031390653443417448570776807535737979680332429735310371617253) (((143 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_42d48150e23cf2d6
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((143 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt12 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt13 : ((244978663126864154172 : Int) * ((143 * 2 ^ 520 : Nat) : Int) + (11167529575045173196740037186046589551404778735163953079140642513892327784945327728784950957291513785369695064745267452580690156015306163925704574845068215835 : Int) * 1000000000000000000000) * (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) = (62661719200245638191424017216667578888197685807579485991451623333120603107164185452969113805296657713737460718250332279057246660849185813384174519753372064390189672960766423 : Int) * 1000000000000000000000 * ((143 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G015082P01AtanSeries.lo) = N3.frac (62661719200245638191424017216667578888197685807579485991451623333120603107164185452969113805296657713737460718250332279057246660849185813384174519753372064390189672960766423) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((143 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt17 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt18 : ((244978663126864154174 : Int) * ((143 * 2 ^ 520 : Nat) : Int) + (11167529575491583239468359918305593230246109847785696485372342170344942385445749793630153965531735031390653443417448570776807535737979680332429735310371617253 : Int) * 1000000000000000000000) * (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) = (62661719200458503088060021091283095964729927117170008107302657928788016472549160094534787482486525716378415883773274402259508944294379714019909843062918955356222695863078441 : Int) * 1000000000000000000000 * ((143 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G015082P01AtanSeries.hi) = N3.frac (62661719200458503088060021091283095964729927117170008107302657928788016472549160094534787482486525716378415883773274402259508944294379714019909843062918955356222695863078441) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G015082P01AtanShifted.lo = N3.frac (62661719200245638191424017216667578888197685807579485991451623333120603107164185452969113805296657713737460718250332279057246660849185813384174519753372064390189672960766423) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_96ccc6c04b8917d8
  have hBridge21 : q11EdgeS005G015082P01AtanShifted.hi = N3.frac (62661719200458503088060021091283095964729927117170008107302657928788016472549160094534787482486525716378415883773274402259508944294379714019909843062918955356222695863078441) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_17e80b82482ca659
  have hInt22 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt23 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt24 : (62661719200245638191424017216667578888197685807579485991451623333120603107164185452969113805296657713737460718250332279057246660849185813384174519753372064390189672960766423 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) = (62661719200245638191424017216667578888197685807579485991451623333120603107164185452969113805296657713737460718250332279057246660849185813384174519753372064390189672960766423 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G015082P01AtanSeries.lo) = q11EdgeS005G015082P01AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt27 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt28 : (62661719200458503088060021091283095964729927117170008107302657928788016472549160094534787482486525716378415883773274402259508944294379714019909843062918955356222695863078441 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) = (62661719200458503088060021091283095964729927117170008107302657928788016472549160094534787482486525716378415883773274402259508944294379714019909843062918955356222695863078441 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G015082P01AtanSeries.hi) = q11EdgeS005G015082P01AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G015082P01AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_7bc4903ef4793d68 : q11EdgeS005G015082P01AtanPositive.lo = N3.frac (62661719200245638191424017216667578888197685807579485991451623333120603107164185452969113805296657713737460718250332279057246660849185813384174519753372064390189672960766423) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G015082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ac09b8931c6301d0 : q11EdgeS005G015082P01AtanPositive.hi = N3.frac (62661719200458503088060021091283095964729927117170008107302657928788016472549160094534787482486525716378415883773274402259508944294379714019909843062918955356222695863078441) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G015082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082P01AtanPositive_exact : atanP q11EdgeS005G015082P01AtanMagnitude = q11EdgeS005G015082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G015082P01AtanMagnitude q11EdgeS005G015082P01AtanReduced q11EdgeS005G015082P01AtanShifted q11EdgeS005G015082P01AtanPositive
    q11EdgeS005G015082P01AtanReduced_exact q11EdgeS005G015082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G015082P01AtanMagnitude = N3.frac (57226195617530327) (208613589875000000) := by simp only [q11EdgeS005G015082P01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (208613589875000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (57226195617530327 : Int) * 1 ≤ (1 : Int) * 208613589875000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G015082P01AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G015082P01AtanShifted.lo = N3.frac (62661719200245638191424017216667578888197685807579485991451623333120603107164185452969113805296657713737460718250332279057246660849185813384174519753372064390189672960766423) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_96ccc6c04b8917d8
  have hBridge10 : q11EdgeS005G015082P01AtanShifted.hi = N3.frac (62661719200458503088060021091283095964729927117170008107302657928788016472549160094534787482486525716378415883773274402259508944294379714019909843062918955356222695863078441) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_17e80b82482ca659
  have hBridge11 : q11EdgeS005G015082P01AtanPositive.lo = N3.frac (62661719200245638191424017216667578888197685807579485991451623333120603107164185452969113805296657713737460718250332279057246660849185813384174519753372064390189672960766423) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7bc4903ef4793d68
  have hBridge12 : q11EdgeS005G015082P01AtanPositive.hi = N3.frac (62661719200458503088060021091283095964729927117170008107302657928788016472549160094534787482486525716378415883773274402259508944294379714019909843062918955356222695863078441) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ac09b8931c6301d0
  have hInt13 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt14 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt15 : (62661719200245638191424017216667578888197685807579485991451623333120603107164185452969113805296657713737460718250332279057246660849185813384174519753372064390189672960766423 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) = (62661719200245638191424017216667578888197685807579485991451623333120603107164185452969113805296657713737460718250332279057246660849185813384174519753372064390189672960766423 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G015082P01AtanShifted.lo = q11EdgeS005G015082P01AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt18 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt19 : (62661719200458503088060021091283095964729927117170008107302657928788016472549160094534787482486525716378415883773274402259508944294379714019909843062918955356222695863078441 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) = (62661719200458503088060021091283095964729927117170008107302657928788016472549160094534787482486525716378415883773274402259508944294379714019909843062918955356222695863078441 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G015082P01AtanShifted.hi = q11EdgeS005G015082P01AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G015082P01AtanValue_exact : atanI q11EdgeS005G015082P01AtanArgument = q11EdgeS005G015082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G015082P01AtanArgument q11EdgeS005G015082P01AtanMagnitude q11EdgeS005G015082P01AtanPositive q11EdgeS005G015082P01AtanValue
    q11EdgeS005G015082P01AtanMagnitude_exact q11EdgeS005G015082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G015082P01AtanArgument = N3.frac (57226195617530327) (208613589875000000) := by simp only [q11EdgeS005G015082P01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (208613589875000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 208613589875000000 ≤ (57226195617530327 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G015082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G015082P01AtanPositive.lo = N3.frac (62661719200245638191424017216667578888197685807579485991451623333120603107164185452969113805296657713737460718250332279057246660849185813384174519753372064390189672960766423) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7bc4903ef4793d68
  have hBridge10 : q11EdgeS005G015082P01AtanPositive.hi = N3.frac (62661719200458503088060021091283095964729927117170008107302657928788016472549160094534787482486525716378415883773274402259508944294379714019909843062918955356222695863078441) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ac09b8931c6301d0
  have hInt11 : 0 < ((68187713623046875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt12 : (294373193198 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) ≤ (62661719200245638191424017216667578888197685807579485991451623333120603107164185452969113805296657713737460718250332279057246660849185813384174519753372064390189672960766423 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 207545642951580772898765196868233440766807487730740404872598700839768986433032444635710916643615755118600333341505064313501160388684620966286990673714900122477383137254965248 rfl
  have hInt13 : (62661719200245638191424017216667578888197685807579485991451623333120603107164185452969113805296657713737460718250332279057246660849185813384174519753372064390189672960766423 : Int) * 1099511627776 < ((294373193198 : Int)+1) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 26501785512993370807177866454939898616682418561338727575456631979104580009901786038442894957686392117688064573615480763657873454346184637025999048925483877522616862745034751 rfl
  have hBridge14 : (rdn q11EdgeS005G015082P01AtanPositive.lo) = N3.frac (294373193198) 1099511627776 := root129_rdn_cert (294373193198 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((68187713623046875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt16 : ((294373193200 : Int)-1) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) < (62661719200458503088060021091283095964729927117170008107302657928788016472549160094534787482486525716378415883773274402259508944294379714019909843062918955356222695863078441 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 207545643483629235939172320510949513036822513059759972240511034514787141030454227974624434040648088809877543581141460192857969517597961929755538558137474259168357882282377215 rfl
  have hInt17 : (62661719200458503088060021091283095964729927117170008107302657928788016472549160094534787482486525716378415883773274402259508944294379714019909843062918955356222695863078441 : Int) * 1099511627776 ≤ (294373193200 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 26501784980944907766770742812223826346667393232319160207544298304086425412480002699529377560654058426410854333979084884301064325432843673557451164502909740831642117717622784 rfl
  have hBridge18 : (rup q11EdgeS005G015082P01AtanPositive.hi) = N3.frac (294373193200) 1099511627776 := root129_rup_cert (294373193200 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G015082P01AtanValue.lo = N3.frac (147186596599) (549755813888) := by simp only [q11EdgeS005G015082P01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G015082P01AtanValue.hi = N3.frac (18398324575) (68719476736) := by simp only [q11EdgeS005G015082P01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (294373193198 : Int) * 549755813888 = (147186596599 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G015082P01AtanPositive.lo) = q11EdgeS005G015082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (294373193200 : Int) * 68719476736 = (18398324575 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G015082P01AtanPositive.hi) = q11EdgeS005G015082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G015082P01 : EV := ⟨⟨((25233709089 : Rat) / 1099511627776), ((6308427273 : Rat) / 274877906944)⟩, ⟨((225011272343 : Rat) / 2199023255552), ((225011272345 : Rat) / 2199023255552)⟩, ⟨((147186596599 : Rat) / 549755813888), ((18398324575 : Rat) / 68719476736)⟩⟩
theorem q11EdgeS005G015082P01AtU_exact : edge q11EdgeS005G015082P01U q11EdgeS005G015082Y = q11EdgeS005G015082P01 := by
  refine q11Edge082_exact q11EdgeS005G015082P01U q11EdgeS005G015082Y q11EdgeS005G015082P01LogArgument q11EdgeS005G015082P01AtanArgument q11EdgeS005G015082P01LogValue q11EdgeS005G015082P01AtanValue q11EdgeS005G015082P01
    q11EdgeS005G015082P01LogArgument_exact q11EdgeS005G015082P01AtanArgument_exact q11EdgeS005G015082P01LogValue_exact q11EdgeS005G015082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G015082P01U = N3.frac (57226195617530327) (195280472929302500) := by simp only [q11EdgeS005G015082P01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt17 : 0 < (195280472929302500 : Int) := by decide +kernel
  have hInt18 : (0 : Int) * 195280472929302500 ≤ (57226195617530327 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G015082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (78112189171721 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 78112189171721 ≤ (83445435950000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G015082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G015082P01LogValue.lo = N3.frac (225011272343) (1099511627776) := by simp only [q11EdgeS005G015082P01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G015082P01LogValue.hi = N3.frac (225011272345) (1099511627776) := by simp only [q11EdgeS005G015082P01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (225011272343 : Int) * (2199023255552 : Int) = (225011272343 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082P01LogValue.lo) = N3.frac (225011272343) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (225011272345 : Int) * (2199023255552 : Int) = (225011272345 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082P01LogValue.hi) = N3.frac (225011272345) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G015082P01AtanValue.lo = N3.frac (147186596599) (549755813888) := by simp only [q11EdgeS005G015082P01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G015082P01AtanValue.hi = N3.frac (18398324575) (68719476736) := by simp only [q11EdgeS005G015082P01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((225011272343 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1974011983209 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082P01LogValue.lo) - (1 : Rat)) = N3.frac (-1974011983209) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (195280472929302500 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (429426301326728989486612480000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (57226195617530327 : Int) * (-1974011983209 : Int) * (429426301326728989486612480000 : Int) = (-112965195902467225247972279343 : Int) * 195280472929302500 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G015082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082P01LogValue.lo) - (1 : Rat))) = N3.frac (-112965195902467225247972279343) (429426301326728989486612480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (78112189171721 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (2683914383292056184291328 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (83445435950000 : Int) * (147186596599 : Int) * (2683914383292056184291328 : Int) = (767628107450021395878125 : Int) * 78112189171721 * 549755813888 := by decide +kernel
  have hBridge52 : (q11EdgeS005G015082Y * q11EdgeS005G015082P01AtanValue.lo) = N3.frac (767628107450021395878125) (2683914383292056184291328) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (429426301326728989486612480000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2683914383292056184291328 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (429426301326728989486612480000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-112965195902467225247972279343 : Int) * 2683914383292056184291328 + (767628107450021395878125 : Int) * 429426301326728989486612480000) * (429426301326728989486612480000 : Int) = (9855301289536198092527720657 : Int) * 429426301326728989486612480000 * 2683914383292056184291328 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G015082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G015082Y * q11EdgeS005G015082P01AtanValue.lo)) = N3.frac (9855301289536198092527720657) (429426301326728989486612480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((225011272345 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1974011983207 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082P01LogValue.hi) - (1 : Rat)) = N3.frac (-1974011983207) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (195280472929302500 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (429426301326728989486612480000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (57226195617530327 : Int) * (-1974011983207 : Int) * (429426301326728989486612480000 : Int) = (-112965195902352772856737218689 : Int) * 195280472929302500 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G015082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082P01LogValue.hi) - (1 : Rat))) = N3.frac (-112965195902352772856737218689) (429426301326728989486612480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (78112189171721 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (335489297911507023036416 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (83445435950000 : Int) * (18398324575 : Int) * (335489297911507023036416 : Int) = (95953513431904591953125 : Int) * 78112189171721 * 68719476736 := by decide +kernel
  have hBridge72 : (q11EdgeS005G015082Y * q11EdgeS005G015082P01AtanValue.hi) = N3.frac (95953513431904591953125) (335489297911507023036416) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (429426301326728989486612480000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (335489297911507023036416 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (429426301326728989486612480000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-112965195902352772856737218689 : Int) * 335489297911507023036416 + (95953513431904591953125 : Int) * 429426301326728989486612480000) * (429426301326728989486612480000 : Int) = (9855301290485104843262781311 : Int) * 429426301326728989486612480000 * 335489297911507023036416 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G015082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G015082Y * q11EdgeS005G015082P01AtanValue.hi)) = N3.frac (9855301290485104843262781311) (429426301326728989486612480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (429426301326728989486612480000 : Nat) := by decide +kernel
  have hInt79 : (25233709089 : Int) * 429426301326728989486612480000 ≤ (9855301289536198092527720657 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (9855301289536198092527720657 : Int) * 1099511627776 < ((25233709089 : Int)+1) * 429426301326728989486612480000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G015082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G015082Y * q11EdgeS005G015082P01AtanValue.lo))) = N3.frac (25233709089) 1099511627776 := root129_rdn_cert (25233709089 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (429426301326728989486612480000 : Nat) := by decide +kernel
  have hInt83 : ((25233709092 : Int)-1) * 429426301326728989486612480000 < (9855301290485104843262781311 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (9855301290485104843262781311 : Int) * 1099511627776 ≤ (25233709092 : Int) * 429426301326728989486612480000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G015082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G015082Y * q11EdgeS005G015082P01AtanValue.hi))) = N3.frac (25233709092) 1099511627776 := root129_rup_cert (25233709092 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G015082P01.g.lo = N3.frac (25233709089) (1099511627776) := by simp only [q11EdgeS005G015082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (25233709089 : Int) * 1099511627776 = (25233709089 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G015082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G015082Y * q11EdgeS005G015082P01AtanValue.lo))) = q11EdgeS005G015082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G015082P01.g.hi = N3.frac (6308427273) (274877906944) := by simp only [q11EdgeS005G015082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (25233709092 : Int) * 274877906944 = (6308427273 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G015082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G015082Y * q11EdgeS005G015082P01AtanValue.hi))) = q11EdgeS005G015082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G015082P01.l.lo = N3.frac (225011272343) (2199023255552) := by simp only [q11EdgeS005G015082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (225011272343 : Int) * 2199023255552 = (225011272343 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082P01LogValue.lo) = q11EdgeS005G015082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G015082P01.l.hi = N3.frac (225011272345) (2199023255552) := by simp only [q11EdgeS005G015082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (225011272345 : Int) * 2199023255552 = (225011272345 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082P01LogValue.hi) = q11EdgeS005G015082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G015082P01.a.lo = N3.frac (147186596599) (549755813888) := by simp only [q11EdgeS005G015082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (147186596599 : Int) * 549755813888 = (147186596599 : Int) * 549755813888 := by decide +kernel
  have hBridge110 : q11EdgeS005G015082P01AtanValue.lo = q11EdgeS005G015082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G015082P01.a.hi = N3.frac (18398324575) (68719476736) := by simp only [q11EdgeS005G015082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (18398324575 : Int) * 68719476736 = (18398324575 : Int) * 68719476736 := by decide +kernel
  have hBridge115 : q11EdgeS005G015082P01AtanValue.hi = q11EdgeS005G015082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G015082P01_exact : edge (q11EdgeS005G015082X - pinnedEdge 1) q11EdgeS005G015082Y = q11EdgeS005G015082P01 := by
  rw [q11EdgeS005G015082P01U_exact]
  exact q11EdgeS005G015082P01AtU_exact

end Li2Lean.P0.Q11Data
end
