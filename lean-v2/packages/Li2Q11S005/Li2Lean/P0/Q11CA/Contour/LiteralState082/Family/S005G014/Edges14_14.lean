/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S005G014.Coordinates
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

def q11EdgeS005G014082E0U : Rat := ((165539233490322559249 : Rat) / 227664057987200005000)
def q11EdgeS005G014082E0LogArgument : Rat := ((88668688917585057050245806642489115444001 : Rat) / 51830923299199166392004419872000025000000)
def q11EdgeS005G014082E0AtanArgument : Rat := ((165539233490322559249 : Rat) / 247518587368750000000)
theorem q11EdgeS005G014082E0U_exact : q11EdgeS005G014082X = q11EdgeS005G014082E0U := by
  have hBridge1 : q11EdgeS005G014082X = N3.frac (165539233490322559249) (227664057987200005000) := by simp only [q11EdgeS005G014082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G014082E0U = N3.frac (165539233490322559249) (227664057987200005000) := by simp only [q11EdgeS005G014082E0U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (227664057987200005000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (227664057987200005000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (165539233490322559249 : Int) * 227664057987200005000 = (165539233490322559249 : Int) * 227664057987200005000 := by decide +kernel
  have hBridge6 : q11EdgeS005G014082X = q11EdgeS005G014082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS005G014082E0LogArgument_exact : q11EdgeS005G014082E0U ^ 2 + q11EdgeS005G014082Y ^ 2 = q11EdgeS005G014082E0LogArgument := by
  have hBridge1 : q11EdgeS005G014082E0U = N3.frac (165539233490322559249) (227664057987200005000) := by simp only [q11EdgeS005G014082E0U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (227664057987200005000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (227664057987200005000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (51830923299199166392004419872000025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (165539233490322559249 : Int) * (165539233490322559249 : Int) * (51830923299199166392004419872000025000000 : Int) = (27403237824563530001769244142489115444001 : Int) * 227664057987200005000 * 227664057987200005000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G014082E0U * q11EdgeS005G014082E0U) = N3.frac (27403237824563530001769244142489115444001) (51830923299199166392004419872000025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082E0U ^ 2) = (q11EdgeS005G014082E0U * q11EdgeS005G014082E0U) := pow_two q11EdgeS005G014082E0U
  have hBridge8 : (q11EdgeS005G014082E0U ^ 2) = N3.frac (27403237824563530001769244142489115444001) (51830923299199166392004419872000025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G014082Y = N3.frac (49503717473750000) (45532811597440001) := by simp only [q11EdgeS005G014082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (45532811597440001 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (45532811597440001 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (2073236931967966655680176794880001 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (49503717473750000 : Int) * (49503717473750000 : Int) * (2073236931967966655680176794880001 : Int) = (2450618043720861081939062500000000 : Int) * 45532811597440001 * 45532811597440001 := by decide +kernel
  have hBridge14 : (q11EdgeS005G014082Y * q11EdgeS005G014082Y) = N3.frac (2450618043720861081939062500000000) (2073236931967966655680176794880001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G014082Y ^ 2) = (q11EdgeS005G014082Y * q11EdgeS005G014082Y) := pow_two q11EdgeS005G014082Y
  have hBridge16 : (q11EdgeS005G014082Y ^ 2) = N3.frac (2450618043720861081939062500000000) (2073236931967966655680176794880001) := hBridge15.trans hBridge14
  have hInt17 : (51830923299199166392004419872000025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2073236931967966655680176794880001 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (51830923299199166392004419872000025000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((27403237824563530001769244142489115444001 : Int) * 2073236931967966655680176794880001 + (2450618043720861081939062500000000 : Int) * 51830923299199166392004419872000025000000) * (51830923299199166392004419872000025000000 : Int) = (88668688917585057050245806642489115444001 : Int) * 51830923299199166392004419872000025000000 * 2073236931967966655680176794880001 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G014082E0U ^ 2) + (q11EdgeS005G014082Y ^ 2)) = N3.frac (88668688917585057050245806642489115444001) (51830923299199166392004419872000025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G014082E0LogArgument = N3.frac (88668688917585057050245806642489115444001) (51830923299199166392004419872000025000000) := by simp only [q11EdgeS005G014082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (51830923299199166392004419872000025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (51830923299199166392004419872000025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (88668688917585057050245806642489115444001 : Int) * 51830923299199166392004419872000025000000 = (88668688917585057050245806642489115444001 : Int) * 51830923299199166392004419872000025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G014082E0U ^ 2) + (q11EdgeS005G014082Y ^ 2)) = q11EdgeS005G014082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G014082E0AtanArgument_exact : q11EdgeS005G014082E0U / q11EdgeS005G014082Y = q11EdgeS005G014082E0AtanArgument := by
  have hBridge1 : q11EdgeS005G014082E0U = N3.frac (165539233490322559249) (227664057987200005000) := by simp only [q11EdgeS005G014082E0U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G014082Y = N3.frac (49503717473750000) (45532811597440001) := by simp only [q11EdgeS005G014082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (227664057987200005000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (45532811597440001 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (247518587368750000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (49503717473750000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (165539233490322559249 : Int) * 45532811597440001 * (247518587368750000000 : Int) = (165539233490322559249 : Int) * 227664057987200005000 * (49503717473750000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G014082E0U / q11EdgeS005G014082Y) = N3.frac (165539233490322559249) (247518587368750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G014082E0AtanArgument = N3.frac (165539233490322559249) (247518587368750000000) := by simp only [q11EdgeS005G014082E0AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (247518587368750000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (247518587368750000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (165539233490322559249 : Int) * 247518587368750000000 = (165539233490322559249 : Int) * 247518587368750000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G014082E0U / q11EdgeS005G014082Y) = q11EdgeS005G014082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G014082E0LogK : Int := 1
def q11EdgeS005G014082E0LogDown : Rat := ((940483482435 : Rat) / 1099511627776)
def q11EdgeS005G014082E0LogUp : Rat := ((235120870609 : Rat) / 274877906944)
def q11EdgeS005G014082E0LogY : Rat := ((-159028145341 : Rat) / 2039995110211)
theorem q11EdgeS005G014082E0LogK_exact : logRed q11EdgeS005G014082E0LogArgument = q11EdgeS005G014082E0LogK := by
  have hBridge1 : q11EdgeS005G014082E0LogArgument = N3.frac (88668688917585057050245806642489115444001) (51830923299199166392004419872000025000000) := by simp only [q11EdgeS005G014082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (51830923299199166392004419872000025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (13092224208675919499653852526888270556001 : Int) * 88668688917585057050245806642489115444001 + (-22397254027236242006367105356766284777770 : Int) * 51830923299199166392004419872000025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G014082E0LogArgument.num = (88668688917585057050245806642489115444001 : Int) ∧ q11EdgeS005G014082E0LogArgument.den = (51830923299199166392004419872000025000000 : Nat) := N3.canonical hInt2 (13092224208675919499653852526888270556001) (-22397254027236242006367105356766284777770) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 136 ≤ 88668688917585057050245806642489115444001 := by decide +kernel
  have hInt6 : (88668688917585057050245806642489115444001 : Nat) < 2 ^ (136 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 88668688917585057050245806642489115444001 = 136 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 135 ≤ 51830923299199166392004419872000025000000 := by decide +kernel
  have hInt9 : (51830923299199166392004419872000025000000 : Nat) < 2 ^ (135 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 51830923299199166392004419872000025000000 = 135 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (51830923299199166392004419872000025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (103661846598398332784008839744000050000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (88668688917585057050245806642489115444001 : Int) * 1 * (103661846598398332784008839744000050000000 : Int) = (88668688917585057050245806642489115444001 : Int) * 51830923299199166392004419872000025000000 * (2 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G014082E0LogArgument / pow2z (1 : Int)) = N3.frac (88668688917585057050245806642489115444001) (103661846598398332784008839744000050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (103661846598398332784008839744000050000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (88668688917585057050245806642489115444001 : Int) * 3 ≤ (4 : Int) * 103661846598398332784008839744000050000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G014082E0LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (103661846598398332784008839744000050000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 103661846598398332784008839744000050000000 ≤ (88668688917585057050245806642489115444001 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G014082E0LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (136 : Int) - 135 = 1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G014082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G014082E0LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 88668688917585057050245806642489115444001 : Int) - (Nat.log2 51830923299199166392004419872000025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G014082E0LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS005G014082E0LogDown_exact : rdn (q11EdgeS005G014082E0LogArgument / pow2z q11EdgeS005G014082E0LogK) = q11EdgeS005G014082E0LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G014082E0LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G014082E0LogK]
  have hBridge8 : pow2z q11EdgeS005G014082E0LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G014082E0LogArgument = N3.frac (88668688917585057050245806642489115444001) (51830923299199166392004419872000025000000) := by simp only [q11EdgeS005G014082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (51830923299199166392004419872000025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (103661846598398332784008839744000050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (88668688917585057050245806642489115444001 : Int) * 1 * (103661846598398332784008839744000050000000 : Int) = (88668688917585057050245806642489115444001 : Int) * 51830923299199166392004419872000025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G014082E0LogArgument / pow2z q11EdgeS005G014082E0LogK) = N3.frac (88668688917585057050245806642489115444001) (103661846598398332784008839744000050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (103661846598398332784008839744000050000000 : Nat) := by decide +kernel
  have hInt17 : (940483482435 : Int) * 103661846598398332784008839744000050000000 ≤ (88668688917585057050245806642489115444001 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (88668688917585057050245806642489115444001 : Int) * 1099511627776 < ((940483482435 : Int)+1) * 103661846598398332784008839744000050000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G014082E0LogArgument / pow2z q11EdgeS005G014082E0LogK)) = N3.frac (940483482435) 1099511627776 := root129_rdn_cert (940483482435 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G014082E0LogDown = N3.frac (940483482435) (1099511627776) := by simp only [q11EdgeS005G014082E0LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (940483482435 : Int) * 1099511627776 = (940483482435 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G014082E0LogArgument / pow2z q11EdgeS005G014082E0LogK)) = q11EdgeS005G014082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G014082E0LogUp_exact : rup (q11EdgeS005G014082E0LogArgument / pow2z q11EdgeS005G014082E0LogK) = q11EdgeS005G014082E0LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G014082E0LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G014082E0LogK]
  have hBridge8 : pow2z q11EdgeS005G014082E0LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G014082E0LogArgument = N3.frac (88668688917585057050245806642489115444001) (51830923299199166392004419872000025000000) := by simp only [q11EdgeS005G014082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (51830923299199166392004419872000025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (103661846598398332784008839744000050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (88668688917585057050245806642489115444001 : Int) * 1 * (103661846598398332784008839744000050000000 : Int) = (88668688917585057050245806642489115444001 : Int) * 51830923299199166392004419872000025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G014082E0LogArgument / pow2z q11EdgeS005G014082E0LogK) = N3.frac (88668688917585057050245806642489115444001) (103661846598398332784008839744000050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (103661846598398332784008839744000050000000 : Nat) := by decide +kernel
  have hInt17 : ((940483482436 : Int)-1) * 103661846598398332784008839744000050000000 < (88668688917585057050245806642489115444001 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (88668688917585057050245806642489115444001 : Int) * 1099511627776 ≤ (940483482436 : Int) * 103661846598398332784008839744000050000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G014082E0LogArgument / pow2z q11EdgeS005G014082E0LogK)) = N3.frac (940483482436) 1099511627776 := root129_rup_cert (940483482436 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G014082E0LogUp = N3.frac (235120870609) (274877906944) := by simp only [q11EdgeS005G014082E0LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (940483482436 : Int) * 274877906944 = (235120870609 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G014082E0LogArgument / pow2z q11EdgeS005G014082E0LogK)) = q11EdgeS005G014082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G014082E0LogY_exact : logCoordinate q11EdgeS005G014082E0LogDown = q11EdgeS005G014082E0LogY := by
  have hBridge1 : q11EdgeS005G014082E0LogDown = N3.frac (940483482435) (1099511627776) := by simp only [q11EdgeS005G014082E0LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((940483482435 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-159028145341 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G014082E0LogDown - (1 : Rat)) = N3.frac (-159028145341) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((940483482435 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2039995110211 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G014082E0LogDown + (1 : Rat)) = N3.frac (2039995110211) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2039995110211 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2039995110211 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-159028145341 : Int) * 1099511627776 * (2039995110211 : Int) = (-159028145341 : Int) * 1099511627776 * (2039995110211 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G014082E0LogDown - (1 : Rat)) / (q11EdgeS005G014082E0LogDown + (1 : Rat))) = N3.frac (-159028145341) (2039995110211) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G014082E0LogDown = ((q11EdgeS005G014082E0LogDown - (1 : Rat)) / (q11EdgeS005G014082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G014082E0LogDown = N3.frac (-159028145341) (2039995110211) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G014082E0LogY = N3.frac (-159028145341) (2039995110211) := by simp only [q11EdgeS005G014082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2039995110211 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2039995110211 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-159028145341 : Int) * 2039995110211 = (-159028145341 : Int) * 2039995110211 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G014082E0LogDown = q11EdgeS005G014082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G014082E0LogH0 : Rat := ((4333876841641255556675361551574831601954529540334902226779374615601870964080622094485597044251339708436780332494813838361621068 : Rat) / 4325083569558036263984256915103326548899892047125558302788747516462906601256216236029565073002457604531464919995188183568372465)
def q11EdgeS005G014082E0LogH1 : Rat := ((347698264798310996528620719774320756917030987369971541877129287942888557111618327560665998528191200963 : Rat) / 1039288808077987218167616576044766077545553065907316263193337936006387938929539887297844050274771546665)
def q11EdgeS005G014082E0LogH2 : Rat := ((50164672328425398644263044403853912455855289724798322986638584235335203254368 : Rat) / 249734186455624209841609654198509359147779289186088124772932045347747309416865)
def q11EdgeS005G014082E0LogH3 : Rat := ((1722700350105612220162313892479512378790005021138079 : Rat) / 12001892717384580439375533676729427634583015189292613)
def q11EdgeS005G014082E0LogH4 : Rat := ((46004990105628074381166260 : Rat) / 411996424918794213609987579)
def q11EdgeS005G014082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G014082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G014082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G014082E0LogP1 : Rat := ((25289951010598220006281 : Rat) / 4161580049684790036464521)
def q11EdgeS005G014082E0LogP2 : Rat := ((639581622118457929404454631763534839679450961 : Rat) / 17318748509934459508478403573924138000841291759441)
def q11EdgeS005G014082E0LogP3 : Rat := ((16174987890654743973385612184121753104324480261287224091916051486041 : Rat) / 72073358284451431411719957921647722697771800630905663715131903419263292761)
def q11EdgeS005G014082E0LogP4 : Rat := ((409064651351677913268557455856259423701301870222203618653617982832025663692714166403823521 : Rat) / 299939049950357061520235664082183572163218778039629513187110515441959001134066345540503333412632481)
def q11EdgeS005G014082E0LogP5 : Rat := ((10345224992851375366161782868390443841738898063820665575066924640693578372304625904987893385055739195915035535401 : Rat) / 1248220366394815660601517147215967257979766824567260693445525978777173622296166301884434364502873767541548317458928768706601)
def q11EdgeS005G014082E0LogP6 : Rat := ((261630233262827603781554208427496392732123614756773907188736818933676585592730596055597177416489923274065043466015801152539924417853681 : Rat) / 5194568974398903780411292678240128109420750527899889298135845381391038366782552385086366747697219417191590641318068269942133082221817022795995003121)
theorem q11EdgeS005G014082E0LogH6_exact : hsum (q11EdgeS005G014082E0LogY ^ 2) 6 0 = q11EdgeS005G014082E0LogH6 := by
  have hBridge1 : q11EdgeS005G014082E0LogY = N3.frac (-159028145341) (2039995110211) := by simp only [q11EdgeS005G014082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2039995110211 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2039995110211 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4161580049684790036464521 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-159028145341 : Int) * (-159028145341 : Int) * (4161580049684790036464521 : Int) = (25289951010598220006281 : Int) * 2039995110211 * 2039995110211 := by decide +kernel
  have hBridge6 : (q11EdgeS005G014082E0LogY * q11EdgeS005G014082E0LogY) = N3.frac (25289951010598220006281) (4161580049684790036464521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082E0LogY ^ 2) = (q11EdgeS005G014082E0LogY * q11EdgeS005G014082E0LogY) := pow_two q11EdgeS005G014082E0LogY
  have hBridge8 : (q11EdgeS005G014082E0LogY ^ 2) = N3.frac (25289951010598220006281) (4161580049684790036464521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G014082E0LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G014082E0LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G014082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G014082E0LogH5_exact : hsum (q11EdgeS005G014082E0LogY ^ 2) 5 1 = q11EdgeS005G014082E0LogH5 := by
  have hBridge1 : q11EdgeS005G014082E0LogY = N3.frac (-159028145341) (2039995110211) := by simp only [q11EdgeS005G014082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2039995110211 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2039995110211 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4161580049684790036464521 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-159028145341 : Int) * (-159028145341 : Int) * (4161580049684790036464521 : Int) = (25289951010598220006281 : Int) * 2039995110211 * 2039995110211 := by decide +kernel
  have hBridge6 : (q11EdgeS005G014082E0LogY * q11EdgeS005G014082E0LogY) = N3.frac (25289951010598220006281) (4161580049684790036464521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082E0LogY ^ 2) = (q11EdgeS005G014082E0LogY * q11EdgeS005G014082E0LogY) := pow_two q11EdgeS005G014082E0LogY
  have hBridge8 : (q11EdgeS005G014082E0LogY ^ 2) = N3.frac (25289951010598220006281) (4161580049684790036464521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G014082E0LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G014082E0LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G014082E0LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G014082E0LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4161580049684790036464521 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (25289951010598220006281 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4161580049684790036464521 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G014082E0LogY ^ 2) * q11EdgeS005G014082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G014082E0LogY ^ 2) * q11EdgeS005G014082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G014082E0LogY ^ 2) * q11EdgeS005G014082E0LogH6)) = q11EdgeS005G014082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G014082E0LogY ^ 2) 5 0 q11EdgeS005G014082E0LogH6 q11EdgeS005G014082E0LogH5 q11EdgeS005G014082E0LogH6_exact hBridge32
theorem q11EdgeS005G014082E0LogH4_exact : hsum (q11EdgeS005G014082E0LogY ^ 2) 4 2 = q11EdgeS005G014082E0LogH4 := by
  have hBridge1 : q11EdgeS005G014082E0LogY = N3.frac (-159028145341) (2039995110211) := by simp only [q11EdgeS005G014082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2039995110211 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2039995110211 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4161580049684790036464521 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-159028145341 : Int) * (-159028145341 : Int) * (4161580049684790036464521 : Int) = (25289951010598220006281 : Int) * 2039995110211 * 2039995110211 := by decide +kernel
  have hBridge6 : (q11EdgeS005G014082E0LogY * q11EdgeS005G014082E0LogY) = N3.frac (25289951010598220006281) (4161580049684790036464521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082E0LogY ^ 2) = (q11EdgeS005G014082E0LogY * q11EdgeS005G014082E0LogY) := pow_two q11EdgeS005G014082E0LogY
  have hBridge8 : (q11EdgeS005G014082E0LogY ^ 2) = N3.frac (25289951010598220006281) (4161580049684790036464521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G014082E0LogH4 = N3.frac (46004990105628074381166260) (411996424918794213609987579) := by simp only [q11EdgeS005G014082E0LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G014082E0LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G014082E0LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4161580049684790036464521 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (45777380546532690401109731 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (25289951010598220006281 : Int) * (1 : Int) * (45777380546532690401109731 : Int) = (25289951010598220006281 : Int) * 4161580049684790036464521 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G014082E0LogY ^ 2) * q11EdgeS005G014082E0LogH5) = N3.frac (25289951010598220006281) (45777380546532690401109731) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (45777380546532690401109731 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (411996424918794213609987579 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 45777380546532690401109731 + (25289951010598220006281 : Int) * 9) * (411996424918794213609987579 : Int) = (46004990105628074381166260 : Int) * 9 * 45777380546532690401109731 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G014082E0LogY ^ 2) * q11EdgeS005G014082E0LogH5)) = N3.frac (46004990105628074381166260) (411996424918794213609987579) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (411996424918794213609987579 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (411996424918794213609987579 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (46004990105628074381166260 : Int) * 411996424918794213609987579 = (46004990105628074381166260 : Int) * 411996424918794213609987579 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G014082E0LogY ^ 2) * q11EdgeS005G014082E0LogH5)) = q11EdgeS005G014082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G014082E0LogY ^ 2) 4 1 q11EdgeS005G014082E0LogH5 q11EdgeS005G014082E0LogH4 q11EdgeS005G014082E0LogH5_exact hBridge32
theorem q11EdgeS005G014082E0LogH3_exact : hsum (q11EdgeS005G014082E0LogY ^ 2) 3 3 = q11EdgeS005G014082E0LogH3 := by
  have hBridge1 : q11EdgeS005G014082E0LogY = N3.frac (-159028145341) (2039995110211) := by simp only [q11EdgeS005G014082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2039995110211 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2039995110211 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4161580049684790036464521 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-159028145341 : Int) * (-159028145341 : Int) * (4161580049684790036464521 : Int) = (25289951010598220006281 : Int) * 2039995110211 * 2039995110211 := by decide +kernel
  have hBridge6 : (q11EdgeS005G014082E0LogY * q11EdgeS005G014082E0LogY) = N3.frac (25289951010598220006281) (4161580049684790036464521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082E0LogY ^ 2) = (q11EdgeS005G014082E0LogY * q11EdgeS005G014082E0LogY) := pow_two q11EdgeS005G014082E0LogY
  have hBridge8 : (q11EdgeS005G014082E0LogY ^ 2) = N3.frac (25289951010598220006281) (4161580049684790036464521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G014082E0LogH3 = N3.frac (1722700350105612220162313892479512378790005021138079) (12001892717384580439375533676729427634583015189292613) := by simp only [q11EdgeS005G014082E0LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G014082E0LogH4 = N3.frac (46004990105628074381166260) (411996424918794213609987579) := by simp only [q11EdgeS005G014082E0LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4161580049684790036464521 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (411996424918794213609987579 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1714556102483511491339361953818489662083287884184659 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (25289951010598220006281 : Int) * (46004990105628074381166260 : Int) * (1714556102483511491339361953818489662083287884184659 : Int) = (1163463946014389831850276951574673815245305279060 : Int) * 4161580049684790036464521 * 411996424918794213609987579 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G014082E0LogY ^ 2) * q11EdgeS005G014082E0LogH4) = N3.frac (1163463946014389831850276951574673815245305279060) (1714556102483511491339361953818489662083287884184659) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1714556102483511491339361953818489662083287884184659 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (12001892717384580439375533676729427634583015189292613 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1714556102483511491339361953818489662083287884184659 + (1163463946014389831850276951574673815245305279060 : Int) * 7) * (12001892717384580439375533676729427634583015189292613 : Int) = (1722700350105612220162313892479512378790005021138079 : Int) * 7 * 1714556102483511491339361953818489662083287884184659 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G014082E0LogY ^ 2) * q11EdgeS005G014082E0LogH4)) = N3.frac (1722700350105612220162313892479512378790005021138079) (12001892717384580439375533676729427634583015189292613) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (12001892717384580439375533676729427634583015189292613 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (12001892717384580439375533676729427634583015189292613 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1722700350105612220162313892479512378790005021138079 : Int) * 12001892717384580439375533676729427634583015189292613 = (1722700350105612220162313892479512378790005021138079 : Int) * 12001892717384580439375533676729427634583015189292613 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G014082E0LogY ^ 2) * q11EdgeS005G014082E0LogH4)) = q11EdgeS005G014082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G014082E0LogY ^ 2) 3 2 q11EdgeS005G014082E0LogH4 q11EdgeS005G014082E0LogH3 q11EdgeS005G014082E0LogH4_exact hBridge32
theorem q11EdgeS005G014082E0LogH2_exact : hsum (q11EdgeS005G014082E0LogY ^ 2) 2 4 = q11EdgeS005G014082E0LogH2 := by
  have hBridge1 : q11EdgeS005G014082E0LogY = N3.frac (-159028145341) (2039995110211) := by simp only [q11EdgeS005G014082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2039995110211 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2039995110211 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4161580049684790036464521 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-159028145341 : Int) * (-159028145341 : Int) * (4161580049684790036464521 : Int) = (25289951010598220006281 : Int) * 2039995110211 * 2039995110211 := by decide +kernel
  have hBridge6 : (q11EdgeS005G014082E0LogY * q11EdgeS005G014082E0LogY) = N3.frac (25289951010598220006281) (4161580049684790036464521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082E0LogY ^ 2) = (q11EdgeS005G014082E0LogY * q11EdgeS005G014082E0LogY) := pow_two q11EdgeS005G014082E0LogY
  have hBridge8 : (q11EdgeS005G014082E0LogY ^ 2) = N3.frac (25289951010598220006281) (4161580049684790036464521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G014082E0LogH2 = N3.frac (50164672328425398644263044403853912455855289724798322986638584235335203254368) (249734186455624209841609654198509359147779289186088124772932045347747309416865) := by simp only [q11EdgeS005G014082E0LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G014082E0LogH3 = N3.frac (1722700350105612220162313892479512378790005021138079) (12001892717384580439375533676729427634583015189292613) := by simp only [q11EdgeS005G014082E0LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4161580049684790036464521 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (12001892717384580439375533676729427634583015189292613 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (49946837291124841968321930839701871829555857837217624954586409069549461883373 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (25289951010598220006281 : Int) * (1722700350105612220162313892479512378790005021138079 : Int) * (49946837291124841968321930839701871829555857837217624954586409069549461883373 : Int) = (43567007460111335188222712830408125259886377516139606410435033157148274199 : Int) * 4161580049684790036464521 * 12001892717384580439375533676729427634583015189292613 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G014082E0LogY ^ 2) * q11EdgeS005G014082E0LogH3) = N3.frac (43567007460111335188222712830408125259886377516139606410435033157148274199) (49946837291124841968321930839701871829555857837217624954586409069549461883373) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (49946837291124841968321930839701871829555857837217624954586409069549461883373 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (249734186455624209841609654198509359147779289186088124772932045347747309416865 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 49946837291124841968321930839701871829555857837217624954586409069549461883373 + (43567007460111335188222712830408125259886377516139606410435033157148274199 : Int) * 5) * (249734186455624209841609654198509359147779289186088124772932045347747309416865 : Int) = (50164672328425398644263044403853912455855289724798322986638584235335203254368 : Int) * 5 * 49946837291124841968321930839701871829555857837217624954586409069549461883373 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G014082E0LogY ^ 2) * q11EdgeS005G014082E0LogH3)) = N3.frac (50164672328425398644263044403853912455855289724798322986638584235335203254368) (249734186455624209841609654198509359147779289186088124772932045347747309416865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (249734186455624209841609654198509359147779289186088124772932045347747309416865 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (249734186455624209841609654198509359147779289186088124772932045347747309416865 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (50164672328425398644263044403853912455855289724798322986638584235335203254368 : Int) * 249734186455624209841609654198509359147779289186088124772932045347747309416865 = (50164672328425398644263044403853912455855289724798322986638584235335203254368 : Int) * 249734186455624209841609654198509359147779289186088124772932045347747309416865 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G014082E0LogY ^ 2) * q11EdgeS005G014082E0LogH3)) = q11EdgeS005G014082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G014082E0LogY ^ 2) 2 3 q11EdgeS005G014082E0LogH3 q11EdgeS005G014082E0LogH2 q11EdgeS005G014082E0LogH3_exact hBridge32
theorem q11EdgeS005G014082E0LogH1_exact : hsum (q11EdgeS005G014082E0LogY ^ 2) 1 5 = q11EdgeS005G014082E0LogH1 := by
  have hBridge1 : q11EdgeS005G014082E0LogY = N3.frac (-159028145341) (2039995110211) := by simp only [q11EdgeS005G014082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2039995110211 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2039995110211 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4161580049684790036464521 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-159028145341 : Int) * (-159028145341 : Int) * (4161580049684790036464521 : Int) = (25289951010598220006281 : Int) * 2039995110211 * 2039995110211 := by decide +kernel
  have hBridge6 : (q11EdgeS005G014082E0LogY * q11EdgeS005G014082E0LogY) = N3.frac (25289951010598220006281) (4161580049684790036464521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082E0LogY ^ 2) = (q11EdgeS005G014082E0LogY * q11EdgeS005G014082E0LogY) := pow_two q11EdgeS005G014082E0LogY
  have hBridge8 : (q11EdgeS005G014082E0LogY ^ 2) = N3.frac (25289951010598220006281) (4161580049684790036464521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G014082E0LogH1 = N3.frac (347698264798310996528620719774320756917030987369971541877129287942888557111618327560665998528191200963) (1039288808077987218167616576044766077545553065907316263193337936006387938929539887297844050274771546665) := by simp only [q11EdgeS005G014082E0LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G014082E0LogH2 = N3.frac (50164672328425398644263044403853912455855289724798322986638584235335203254368) (249734186455624209841609654198509359147779289186088124772932045347747309416865) := by simp only [q11EdgeS005G014082E0LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4161580049684790036464521 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (249734186455624209841609654198509359147779289186088124772932045347747309416865 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1039288808077987218167616576044766077545553065907316263193337936006387938929539887297844050274771546665 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (25289951010598220006281 : Int) * (50164672328425398644263044403853912455855289724798322986638584235335203254368 : Int) * (1039288808077987218167616576044766077545553065907316263193337936006387938929539887297844050274771546665 : Int) = (1268662105648590472748527759398731068513298734199454146016642607425910801771698461384648436600685408 : Int) * 4161580049684790036464521 * 249734186455624209841609654198509359147779289186088124772932045347747309416865 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G014082E0LogY ^ 2) * q11EdgeS005G014082E0LogH2) = N3.frac (1268662105648590472748527759398731068513298734199454146016642607425910801771698461384648436600685408) (1039288808077987218167616576044766077545553065907316263193337936006387938929539887297844050274771546665) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1039288808077987218167616576044766077545553065907316263193337936006387938929539887297844050274771546665 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1039288808077987218167616576044766077545553065907316263193337936006387938929539887297844050274771546665 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1039288808077987218167616576044766077545553065907316263193337936006387938929539887297844050274771546665 + (1268662105648590472748527759398731068513298734199454146016642607425910801771698461384648436600685408 : Int) * 3) * (1039288808077987218167616576044766077545553065907316263193337936006387938929539887297844050274771546665 : Int) = (347698264798310996528620719774320756917030987369971541877129287942888557111618327560665998528191200963 : Int) * 3 * 1039288808077987218167616576044766077545553065907316263193337936006387938929539887297844050274771546665 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G014082E0LogY ^ 2) * q11EdgeS005G014082E0LogH2)) = N3.frac (347698264798310996528620719774320756917030987369971541877129287942888557111618327560665998528191200963) (1039288808077987218167616576044766077545553065907316263193337936006387938929539887297844050274771546665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1039288808077987218167616576044766077545553065907316263193337936006387938929539887297844050274771546665 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1039288808077987218167616576044766077545553065907316263193337936006387938929539887297844050274771546665 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (347698264798310996528620719774320756917030987369971541877129287942888557111618327560665998528191200963 : Int) * 1039288808077987218167616576044766077545553065907316263193337936006387938929539887297844050274771546665 = (347698264798310996528620719774320756917030987369971541877129287942888557111618327560665998528191200963 : Int) * 1039288808077987218167616576044766077545553065907316263193337936006387938929539887297844050274771546665 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G014082E0LogY ^ 2) * q11EdgeS005G014082E0LogH2)) = q11EdgeS005G014082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G014082E0LogY ^ 2) 1 4 q11EdgeS005G014082E0LogH2 q11EdgeS005G014082E0LogH1 q11EdgeS005G014082E0LogH2_exact hBridge32
theorem q11EdgeS005G014082E0LogH0_exact : hsum (q11EdgeS005G014082E0LogY ^ 2) 0 6 = q11EdgeS005G014082E0LogH0 := by
  have hBridge1 : q11EdgeS005G014082E0LogY = N3.frac (-159028145341) (2039995110211) := by simp only [q11EdgeS005G014082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2039995110211 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2039995110211 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4161580049684790036464521 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-159028145341 : Int) * (-159028145341 : Int) * (4161580049684790036464521 : Int) = (25289951010598220006281 : Int) * 2039995110211 * 2039995110211 := by decide +kernel
  have hBridge6 : (q11EdgeS005G014082E0LogY * q11EdgeS005G014082E0LogY) = N3.frac (25289951010598220006281) (4161580049684790036464521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082E0LogY ^ 2) = (q11EdgeS005G014082E0LogY * q11EdgeS005G014082E0LogY) := pow_two q11EdgeS005G014082E0LogY
  have hBridge8 : (q11EdgeS005G014082E0LogY ^ 2) = N3.frac (25289951010598220006281) (4161580049684790036464521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G014082E0LogH0 = N3.frac (4333876841641255556675361551574831601954529540334902226779374615601870964080622094485597044251339708436780332494813838361621068) (4325083569558036263984256915103326548899892047125558302788747516462906601256216236029565073002457604531464919995188183568372465) := by simp only [q11EdgeS005G014082E0LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G014082E0LogH1 = N3.frac (347698264798310996528620719774320756917030987369971541877129287942888557111618327560665998528191200963) (1039288808077987218167616576044766077545553065907316263193337936006387938929539887297844050274771546665) := by simp only [q11EdgeS005G014082E0LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4161580049684790036464521 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1039288808077987218167616576044766077545553065907316263193337936006387938929539887297844050274771546665 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (4325083569558036263984256915103326548899892047125558302788747516462906601256216236029565073002457604531464919995188183568372465 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (25289951010598220006281 : Int) * (347698264798310996528620719774320756917030987369971541877129287942888557111618327560665998528191200963 : Int) * (4325083569558036263984256915103326548899892047125558302788747516462906601256216236029565073002457604531464919995188183568372465 : Int) = (8793272083219292691104636471505053054637493209343923990627099138964362824405858456031971248882103905315412499625654793248603 : Int) * 4161580049684790036464521 * 1039288808077987218167616576044766077545553065907316263193337936006387938929539887297844050274771546665 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G014082E0LogY ^ 2) * q11EdgeS005G014082E0LogH1) = N3.frac (8793272083219292691104636471505053054637493209343923990627099138964362824405858456031971248882103905315412499625654793248603) (4325083569558036263984256915103326548899892047125558302788747516462906601256216236029565073002457604531464919995188183568372465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (4325083569558036263984256915103326548899892047125558302788747516462906601256216236029565073002457604531464919995188183568372465 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (4325083569558036263984256915103326548899892047125558302788747516462906601256216236029565073002457604531464919995188183568372465 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 4325083569558036263984256915103326548899892047125558302788747516462906601256216236029565073002457604531464919995188183568372465 + (8793272083219292691104636471505053054637493209343923990627099138964362824405858456031971248882103905315412499625654793248603 : Int) * 1) * (4325083569558036263984256915103326548899892047125558302788747516462906601256216236029565073002457604531464919995188183568372465 : Int) = (4333876841641255556675361551574831601954529540334902226779374615601870964080622094485597044251339708436780332494813838361621068 : Int) * 1 * 4325083569558036263984256915103326548899892047125558302788747516462906601256216236029565073002457604531464919995188183568372465 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G014082E0LogY ^ 2) * q11EdgeS005G014082E0LogH1)) = N3.frac (4333876841641255556675361551574831601954529540334902226779374615601870964080622094485597044251339708436780332494813838361621068) (4325083569558036263984256915103326548899892047125558302788747516462906601256216236029565073002457604531464919995188183568372465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4325083569558036263984256915103326548899892047125558302788747516462906601256216236029565073002457604531464919995188183568372465 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (4325083569558036263984256915103326548899892047125558302788747516462906601256216236029565073002457604531464919995188183568372465 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (4333876841641255556675361551574831601954529540334902226779374615601870964080622094485597044251339708436780332494813838361621068 : Int) * 4325083569558036263984256915103326548899892047125558302788747516462906601256216236029565073002457604531464919995188183568372465 = (4333876841641255556675361551574831601954529540334902226779374615601870964080622094485597044251339708436780332494813838361621068 : Int) * 4325083569558036263984256915103326548899892047125558302788747516462906601256216236029565073002457604531464919995188183568372465 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G014082E0LogY ^ 2) * q11EdgeS005G014082E0LogH1)) = q11EdgeS005G014082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G014082E0LogY ^ 2) 0 5 q11EdgeS005G014082E0LogH1 q11EdgeS005G014082E0LogH0 q11EdgeS005G014082E0LogH1_exact hBridge32
theorem q11EdgeS005G014082E0LogP0_exact : (q11EdgeS005G014082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G014082E0LogP0 := by
  have hBridge1 : q11EdgeS005G014082E0LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G014082E0LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G014082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G014082E0LogP1_exact : (q11EdgeS005G014082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G014082E0LogP1 := by
  have hBridge1 : q11EdgeS005G014082E0LogP1 = N3.frac (25289951010598220006281) (4161580049684790036464521) := by simp only [q11EdgeS005G014082E0LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G014082E0LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G014082E0LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G014082E0LogY = N3.frac (-159028145341) (2039995110211) := by simp only [q11EdgeS005G014082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2039995110211 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2039995110211 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4161580049684790036464521 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-159028145341 : Int) * (-159028145341 : Int) * (4161580049684790036464521 : Int) = (25289951010598220006281 : Int) * 2039995110211 * 2039995110211 := by decide +kernel
  have hBridge8 : (q11EdgeS005G014082E0LogY * q11EdgeS005G014082E0LogY) = N3.frac (25289951010598220006281) (4161580049684790036464521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G014082E0LogY ^ 2) = (q11EdgeS005G014082E0LogY * q11EdgeS005G014082E0LogY) := pow_two q11EdgeS005G014082E0LogY
  have hBridge10 : (q11EdgeS005G014082E0LogY ^ 2) = N3.frac (25289951010598220006281) (4161580049684790036464521) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4161580049684790036464521 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4161580049684790036464521 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (25289951010598220006281 : Int) * (4161580049684790036464521 : Int) = (25289951010598220006281 : Int) * 1 * 4161580049684790036464521 := by decide +kernel
  have hBridge15 : (q11EdgeS005G014082E0LogP0 * (q11EdgeS005G014082E0LogY ^ 2)) = N3.frac (25289951010598220006281) (4161580049684790036464521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4161580049684790036464521 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4161580049684790036464521 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (25289951010598220006281 : Int) * 4161580049684790036464521 = (25289951010598220006281 : Int) * 4161580049684790036464521 := by decide +kernel
  have hBridge19 : (q11EdgeS005G014082E0LogP0 * (q11EdgeS005G014082E0LogY ^ 2)) = q11EdgeS005G014082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G014082E0LogY ^ 2) 0 q11EdgeS005G014082E0LogP0 q11EdgeS005G014082E0LogP1 q11EdgeS005G014082E0LogP0_exact hBridge19
theorem q11EdgeS005G014082E0LogP2_exact : (q11EdgeS005G014082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G014082E0LogP2 := by
  have hBridge1 : q11EdgeS005G014082E0LogP2 = N3.frac (639581622118457929404454631763534839679450961) (17318748509934459508478403573924138000841291759441) := by simp only [q11EdgeS005G014082E0LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G014082E0LogP1 = N3.frac (25289951010598220006281) (4161580049684790036464521) := by simp only [q11EdgeS005G014082E0LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G014082E0LogY = N3.frac (-159028145341) (2039995110211) := by simp only [q11EdgeS005G014082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2039995110211 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2039995110211 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4161580049684790036464521 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-159028145341 : Int) * (-159028145341 : Int) * (4161580049684790036464521 : Int) = (25289951010598220006281 : Int) * 2039995110211 * 2039995110211 := by decide +kernel
  have hBridge8 : (q11EdgeS005G014082E0LogY * q11EdgeS005G014082E0LogY) = N3.frac (25289951010598220006281) (4161580049684790036464521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G014082E0LogY ^ 2) = (q11EdgeS005G014082E0LogY * q11EdgeS005G014082E0LogY) := pow_two q11EdgeS005G014082E0LogY
  have hBridge10 : (q11EdgeS005G014082E0LogY ^ 2) = N3.frac (25289951010598220006281) (4161580049684790036464521) := hBridge9.trans hBridge8
  have hInt11 : (4161580049684790036464521 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4161580049684790036464521 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (17318748509934459508478403573924138000841291759441 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (25289951010598220006281 : Int) * (25289951010598220006281 : Int) * (17318748509934459508478403573924138000841291759441 : Int) = (639581622118457929404454631763534839679450961 : Int) * 4161580049684790036464521 * 4161580049684790036464521 := by decide +kernel
  have hBridge15 : (q11EdgeS005G014082E0LogP1 * (q11EdgeS005G014082E0LogY ^ 2)) = N3.frac (639581622118457929404454631763534839679450961) (17318748509934459508478403573924138000841291759441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (17318748509934459508478403573924138000841291759441 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (17318748509934459508478403573924138000841291759441 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (639581622118457929404454631763534839679450961 : Int) * 17318748509934459508478403573924138000841291759441 = (639581622118457929404454631763534839679450961 : Int) * 17318748509934459508478403573924138000841291759441 := by decide +kernel
  have hBridge19 : (q11EdgeS005G014082E0LogP1 * (q11EdgeS005G014082E0LogY ^ 2)) = q11EdgeS005G014082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G014082E0LogY ^ 2) 1 q11EdgeS005G014082E0LogP1 q11EdgeS005G014082E0LogP2 q11EdgeS005G014082E0LogP1_exact hBridge19
theorem q11EdgeS005G014082E0LogP3_exact : (q11EdgeS005G014082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G014082E0LogP3 := by
  have hBridge1 : q11EdgeS005G014082E0LogP3 = N3.frac (16174987890654743973385612184121753104324480261287224091916051486041) (72073358284451431411719957921647722697771800630905663715131903419263292761) := by simp only [q11EdgeS005G014082E0LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G014082E0LogP2 = N3.frac (639581622118457929404454631763534839679450961) (17318748509934459508478403573924138000841291759441) := by simp only [q11EdgeS005G014082E0LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G014082E0LogY = N3.frac (-159028145341) (2039995110211) := by simp only [q11EdgeS005G014082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2039995110211 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2039995110211 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4161580049684790036464521 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-159028145341 : Int) * (-159028145341 : Int) * (4161580049684790036464521 : Int) = (25289951010598220006281 : Int) * 2039995110211 * 2039995110211 := by decide +kernel
  have hBridge8 : (q11EdgeS005G014082E0LogY * q11EdgeS005G014082E0LogY) = N3.frac (25289951010598220006281) (4161580049684790036464521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G014082E0LogY ^ 2) = (q11EdgeS005G014082E0LogY * q11EdgeS005G014082E0LogY) := pow_two q11EdgeS005G014082E0LogY
  have hBridge10 : (q11EdgeS005G014082E0LogY ^ 2) = N3.frac (25289951010598220006281) (4161580049684790036464521) := hBridge9.trans hBridge8
  have hInt11 : (17318748509934459508478403573924138000841291759441 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4161580049684790036464521 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (72073358284451431411719957921647722697771800630905663715131903419263292761 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (639581622118457929404454631763534839679450961 : Int) * (25289951010598220006281 : Int) * (72073358284451431411719957921647722697771800630905663715131903419263292761 : Int) = (16174987890654743973385612184121753104324480261287224091916051486041 : Int) * 17318748509934459508478403573924138000841291759441 * 4161580049684790036464521 := by decide +kernel
  have hBridge15 : (q11EdgeS005G014082E0LogP2 * (q11EdgeS005G014082E0LogY ^ 2)) = N3.frac (16174987890654743973385612184121753104324480261287224091916051486041) (72073358284451431411719957921647722697771800630905663715131903419263292761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (72073358284451431411719957921647722697771800630905663715131903419263292761 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (72073358284451431411719957921647722697771800630905663715131903419263292761 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (16174987890654743973385612184121753104324480261287224091916051486041 : Int) * 72073358284451431411719957921647722697771800630905663715131903419263292761 = (16174987890654743973385612184121753104324480261287224091916051486041 : Int) * 72073358284451431411719957921647722697771800630905663715131903419263292761 := by decide +kernel
  have hBridge19 : (q11EdgeS005G014082E0LogP2 * (q11EdgeS005G014082E0LogY ^ 2)) = q11EdgeS005G014082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G014082E0LogY ^ 2) 2 q11EdgeS005G014082E0LogP2 q11EdgeS005G014082E0LogP3 q11EdgeS005G014082E0LogP2_exact hBridge19
theorem q11EdgeS005G014082E0LogP4_exact : (q11EdgeS005G014082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G014082E0LogP4 := by
  have hBridge1 : q11EdgeS005G014082E0LogP4 = N3.frac (409064651351677913268557455856259423701301870222203618653617982832025663692714166403823521) (299939049950357061520235664082183572163218778039629513187110515441959001134066345540503333412632481) := by simp only [q11EdgeS005G014082E0LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G014082E0LogP3 = N3.frac (16174987890654743973385612184121753104324480261287224091916051486041) (72073358284451431411719957921647722697771800630905663715131903419263292761) := by simp only [q11EdgeS005G014082E0LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G014082E0LogY = N3.frac (-159028145341) (2039995110211) := by simp only [q11EdgeS005G014082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2039995110211 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2039995110211 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4161580049684790036464521 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-159028145341 : Int) * (-159028145341 : Int) * (4161580049684790036464521 : Int) = (25289951010598220006281 : Int) * 2039995110211 * 2039995110211 := by decide +kernel
  have hBridge8 : (q11EdgeS005G014082E0LogY * q11EdgeS005G014082E0LogY) = N3.frac (25289951010598220006281) (4161580049684790036464521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G014082E0LogY ^ 2) = (q11EdgeS005G014082E0LogY * q11EdgeS005G014082E0LogY) := pow_two q11EdgeS005G014082E0LogY
  have hBridge10 : (q11EdgeS005G014082E0LogY ^ 2) = N3.frac (25289951010598220006281) (4161580049684790036464521) := hBridge9.trans hBridge8
  have hInt11 : (72073358284451431411719957921647722697771800630905663715131903419263292761 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4161580049684790036464521 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (299939049950357061520235664082183572163218778039629513187110515441959001134066345540503333412632481 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (16174987890654743973385612184121753104324480261287224091916051486041 : Int) * (25289951010598220006281 : Int) * (299939049950357061520235664082183572163218778039629513187110515441959001134066345540503333412632481 : Int) = (409064651351677913268557455856259423701301870222203618653617982832025663692714166403823521 : Int) * 72073358284451431411719957921647722697771800630905663715131903419263292761 * 4161580049684790036464521 := by decide +kernel
  have hBridge15 : (q11EdgeS005G014082E0LogP3 * (q11EdgeS005G014082E0LogY ^ 2)) = N3.frac (409064651351677913268557455856259423701301870222203618653617982832025663692714166403823521) (299939049950357061520235664082183572163218778039629513187110515441959001134066345540503333412632481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (299939049950357061520235664082183572163218778039629513187110515441959001134066345540503333412632481 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (299939049950357061520235664082183572163218778039629513187110515441959001134066345540503333412632481 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (409064651351677913268557455856259423701301870222203618653617982832025663692714166403823521 : Int) * 299939049950357061520235664082183572163218778039629513187110515441959001134066345540503333412632481 = (409064651351677913268557455856259423701301870222203618653617982832025663692714166403823521 : Int) * 299939049950357061520235664082183572163218778039629513187110515441959001134066345540503333412632481 := by decide +kernel
  have hBridge19 : (q11EdgeS005G014082E0LogP3 * (q11EdgeS005G014082E0LogY ^ 2)) = q11EdgeS005G014082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G014082E0LogY ^ 2) 3 q11EdgeS005G014082E0LogP3 q11EdgeS005G014082E0LogP4 q11EdgeS005G014082E0LogP3_exact hBridge19
theorem q11EdgeS005G014082E0LogP5_exact : (q11EdgeS005G014082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G014082E0LogP5 := by
  have hBridge1 : q11EdgeS005G014082E0LogP5 = N3.frac (10345224992851375366161782868390443841738898063820665575066924640693578372304625904987893385055739195915035535401) (1248220366394815660601517147215967257979766824567260693445525978777173622296166301884434364502873767541548317458928768706601) := by simp only [q11EdgeS005G014082E0LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G014082E0LogP4 = N3.frac (409064651351677913268557455856259423701301870222203618653617982832025663692714166403823521) (299939049950357061520235664082183572163218778039629513187110515441959001134066345540503333412632481) := by simp only [q11EdgeS005G014082E0LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G014082E0LogY = N3.frac (-159028145341) (2039995110211) := by simp only [q11EdgeS005G014082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2039995110211 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2039995110211 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4161580049684790036464521 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-159028145341 : Int) * (-159028145341 : Int) * (4161580049684790036464521 : Int) = (25289951010598220006281 : Int) * 2039995110211 * 2039995110211 := by decide +kernel
  have hBridge8 : (q11EdgeS005G014082E0LogY * q11EdgeS005G014082E0LogY) = N3.frac (25289951010598220006281) (4161580049684790036464521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G014082E0LogY ^ 2) = (q11EdgeS005G014082E0LogY * q11EdgeS005G014082E0LogY) := pow_two q11EdgeS005G014082E0LogY
  have hBridge10 : (q11EdgeS005G014082E0LogY ^ 2) = N3.frac (25289951010598220006281) (4161580049684790036464521) := hBridge9.trans hBridge8
  have hInt11 : (299939049950357061520235664082183572163218778039629513187110515441959001134066345540503333412632481 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4161580049684790036464521 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1248220366394815660601517147215967257979766824567260693445525978777173622296166301884434364502873767541548317458928768706601 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (409064651351677913268557455856259423701301870222203618653617982832025663692714166403823521 : Int) * (25289951010598220006281 : Int) * (1248220366394815660601517147215967257979766824567260693445525978777173622296166301884434364502873767541548317458928768706601 : Int) = (10345224992851375366161782868390443841738898063820665575066924640693578372304625904987893385055739195915035535401 : Int) * 299939049950357061520235664082183572163218778039629513187110515441959001134066345540503333412632481 * 4161580049684790036464521 := by decide +kernel
  have hBridge15 : (q11EdgeS005G014082E0LogP4 * (q11EdgeS005G014082E0LogY ^ 2)) = N3.frac (10345224992851375366161782868390443841738898063820665575066924640693578372304625904987893385055739195915035535401) (1248220366394815660601517147215967257979766824567260693445525978777173622296166301884434364502873767541548317458928768706601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1248220366394815660601517147215967257979766824567260693445525978777173622296166301884434364502873767541548317458928768706601 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1248220366394815660601517147215967257979766824567260693445525978777173622296166301884434364502873767541548317458928768706601 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (10345224992851375366161782868390443841738898063820665575066924640693578372304625904987893385055739195915035535401 : Int) * 1248220366394815660601517147215967257979766824567260693445525978777173622296166301884434364502873767541548317458928768706601 = (10345224992851375366161782868390443841738898063820665575066924640693578372304625904987893385055739195915035535401 : Int) * 1248220366394815660601517147215967257979766824567260693445525978777173622296166301884434364502873767541548317458928768706601 := by decide +kernel
  have hBridge19 : (q11EdgeS005G014082E0LogP4 * (q11EdgeS005G014082E0LogY ^ 2)) = q11EdgeS005G014082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G014082E0LogY ^ 2) 4 q11EdgeS005G014082E0LogP4 q11EdgeS005G014082E0LogP5 q11EdgeS005G014082E0LogP4_exact hBridge19
theorem q11EdgeS005G014082E0LogP6_exact : (q11EdgeS005G014082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G014082E0LogP6 := by
  have hBridge1 : q11EdgeS005G014082E0LogP6 = N3.frac (261630233262827603781554208427496392732123614756773907188736818933676585592730596055597177416489923274065043466015801152539924417853681) (5194568974398903780411292678240128109420750527899889298135845381391038366782552385086366747697219417191590641318068269942133082221817022795995003121) := by simp only [q11EdgeS005G014082E0LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G014082E0LogP5 = N3.frac (10345224992851375366161782868390443841738898063820665575066924640693578372304625904987893385055739195915035535401) (1248220366394815660601517147215967257979766824567260693445525978777173622296166301884434364502873767541548317458928768706601) := by simp only [q11EdgeS005G014082E0LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G014082E0LogY = N3.frac (-159028145341) (2039995110211) := by simp only [q11EdgeS005G014082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2039995110211 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2039995110211 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4161580049684790036464521 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-159028145341 : Int) * (-159028145341 : Int) * (4161580049684790036464521 : Int) = (25289951010598220006281 : Int) * 2039995110211 * 2039995110211 := by decide +kernel
  have hBridge8 : (q11EdgeS005G014082E0LogY * q11EdgeS005G014082E0LogY) = N3.frac (25289951010598220006281) (4161580049684790036464521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G014082E0LogY ^ 2) = (q11EdgeS005G014082E0LogY * q11EdgeS005G014082E0LogY) := pow_two q11EdgeS005G014082E0LogY
  have hBridge10 : (q11EdgeS005G014082E0LogY ^ 2) = N3.frac (25289951010598220006281) (4161580049684790036464521) := hBridge9.trans hBridge8
  have hInt11 : (1248220366394815660601517147215967257979766824567260693445525978777173622296166301884434364502873767541548317458928768706601 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4161580049684790036464521 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (5194568974398903780411292678240128109420750527899889298135845381391038366782552385086366747697219417191590641318068269942133082221817022795995003121 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (10345224992851375366161782868390443841738898063820665575066924640693578372304625904987893385055739195915035535401 : Int) * (25289951010598220006281 : Int) * (5194568974398903780411292678240128109420750527899889298135845381391038366782552385086366747697219417191590641318068269942133082221817022795995003121 : Int) = (261630233262827603781554208427496392732123614756773907188736818933676585592730596055597177416489923274065043466015801152539924417853681 : Int) * 1248220366394815660601517147215967257979766824567260693445525978777173622296166301884434364502873767541548317458928768706601 * 4161580049684790036464521 := by decide +kernel
  have hBridge15 : (q11EdgeS005G014082E0LogP5 * (q11EdgeS005G014082E0LogY ^ 2)) = N3.frac (261630233262827603781554208427496392732123614756773907188736818933676585592730596055597177416489923274065043466015801152539924417853681) (5194568974398903780411292678240128109420750527899889298135845381391038366782552385086366747697219417191590641318068269942133082221817022795995003121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5194568974398903780411292678240128109420750527899889298135845381391038366782552385086366747697219417191590641318068269942133082221817022795995003121 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (5194568974398903780411292678240128109420750527899889298135845381391038366782552385086366747697219417191590641318068269942133082221817022795995003121 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (261630233262827603781554208427496392732123614756773907188736818933676585592730596055597177416489923274065043466015801152539924417853681 : Int) * 5194568974398903780411292678240128109420750527899889298135845381391038366782552385086366747697219417191590641318068269942133082221817022795995003121 = (261630233262827603781554208427496392732123614756773907188736818933676585592730596055597177416489923274065043466015801152539924417853681 : Int) * 5194568974398903780411292678240128109420750527899889298135845381391038366782552385086366747697219417191590641318068269942133082221817022795995003121 := by decide +kernel
  have hBridge19 : (q11EdgeS005G014082E0LogP5 * (q11EdgeS005G014082E0LogY ^ 2)) = q11EdgeS005G014082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G014082E0LogY ^ 2) 5 q11EdgeS005G014082E0LogP5 q11EdgeS005G014082E0LogP6 q11EdgeS005G014082E0LogP5_exact hBridge19
def q11EdgeS005G014082E0LogPositive : QI := ⟨((295174826259 : Rat) / 549755813888), ((590349652521 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G014082E0LogPositive_exact : logPos q11EdgeS005G014082E0LogArgument q11EdgeS005G014082E0LogK = q11EdgeS005G014082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G014082E0LogArgument q11EdgeS005G014082E0LogK q11EdgeS005G014082E0LogDown q11EdgeS005G014082E0LogUp q11EdgeS005G014082E0LogY q11EdgeS005G014082E0LogH0 q11EdgeS005G014082E0LogP6 q11EdgeS005G014082E0LogPositive
    q11EdgeS005G014082E0LogDown_exact q11EdgeS005G014082E0LogUp_exact q11EdgeS005G014082E0LogY_exact q11EdgeS005G014082E0LogH0_exact q11EdgeS005G014082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G014082E0LogDown = N3.frac (940483482435) (1099511627776) := by simp only [q11EdgeS005G014082E0LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G014082E0LogUp = N3.frac (235120870609) (274877906944) := by simp only [q11EdgeS005G014082E0LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G014082E0LogY = N3.frac (-159028145341) (2039995110211) := by simp only [q11EdgeS005G014082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G014082E0LogH0 = N3.frac (4333876841641255556675361551574831601954529540334902226779374615601870964080622094485597044251339708436780332494813838361621068) (4325083569558036263984256915103326548899892047125558302788747516462906601256216236029565073002457604531464919995188183568372465) := by simp only [q11EdgeS005G014082E0LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G014082E0LogP6 = N3.frac (261630233262827603781554208427496392732123614756773907188736818933676585592730596055597177416489923274065043466015801152539924417853681) (5194568974398903780411292678240128109420750527899889298135845381391038366782552385086366747697219417191590641318068269942133082221817022795995003121) := by simp only [q11EdgeS005G014082E0LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (940483482435 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G014082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2039995110211 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-159028145341 : Int) * 1 < (0 : Int) * 2039995110211 := by decide +kernel
  have hBridge16 : q11EdgeS005G014082E0LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G014082E0LogY) = N3.frac (159028145341) (2039995110211) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-159028145341) (2039995110211))
  have hInt18 : (2039995110211 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4325083569558036263984256915103326548899892047125558302788747516462906601256216236029565073002457604531464919995188183568372465 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (8823149333152331472907298875495149513575757557481905715652437098497399688923074271467980190154044761630020832482864216128246885991572740115 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-159028145341 : Int) * (4333876841641255556675361551574831601954529540334902226779374615601870964080622094485597044251339708436780332494813838361621068 : Int) * (8823149333152331472907298875495149513575757557481905715652437098497399688923074271467980190154044761630020832482864216128246885991572740115 : Int) = (-689208396262519629648693259577565587433224783413656753135294928711020341867340960883551361384362059687248866626075560215709956518271644188 : Int) * 2039995110211 * 4325083569558036263984256915103326548899892047125558302788747516462906601256216236029565073002457604531464919995188183568372465 := by decide +kernel
  have hBridge22 : (q11EdgeS005G014082E0LogY * q11EdgeS005G014082E0LogH0) = N3.frac (-689208396262519629648693259577565587433224783413656753135294928711020341867340960883551361384362059687248866626075560215709956518271644188) (8823149333152331472907298875495149513575757557481905715652437098497399688923074271467980190154044761630020832482864216128246885991572740115) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (8823149333152331472907298875495149513575757557481905715652437098497399688923074271467980190154044761630020832482864216128246885991572740115 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (8823149333152331472907298875495149513575757557481905715652437098497399688923074271467980190154044761630020832482864216128246885991572740115 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-689208396262519629648693259577565587433224783413656753135294928711020341867340960883551361384362059687248866626075560215709956518271644188 : Int) * (8823149333152331472907298875495149513575757557481905715652437098497399688923074271467980190154044761630020832482864216128246885991572740115 : Int) = (-1378416792525039259297386519155131174866449566827313506270589857422040683734681921767102722768724119374497733252151120431419913036543288376 : Int) * 1 * 8823149333152331472907298875495149513575757557481905715652437098497399688923074271467980190154044761630020832482864216128246885991572740115 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G014082E0LogY * q11EdgeS005G014082E0LogH0)) = N3.frac (-1378416792525039259297386519155131174866449566827313506270589857422040683734681921767102722768724119374497733252151120431419913036543288376) (8823149333152331472907298875495149513575757557481905715652437098497399688923074271467980190154044761630020832482864216128246885991572740115) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2039995110211 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (5194568974398903780411292678240128109420750527899889298135845381391038366782552385086366747697219417191590641318068269942133082221817022795995003121 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (10596895307427532954997719550055447504100543040533471099125333335660466641532302394286143646222154755432008138438048850646223875659524742167391725761229683968531 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (159028145341 : Int) * (261630233262827603781554208427496392732123614756773907188736818933676585592730596055597177416489923274065043466015801152539924417853681 : Int) * (10596895307427532954997719550055447504100543040533471099125333335660466641532302394286143646222154755432008138438048850646223875659524742167391725761229683968531 : Int) = (41606570760920680826799763872678103404157370287118533276686883559582720693129387862587069246738922408489954308201043219888674411627589997339850221 : Int) * 2039995110211 * 5194568974398903780411292678240128109420750527899889298135845381391038366782552385086366747697219417191590641318068269942133082221817022795995003121 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G014082E0LogY) * q11EdgeS005G014082E0LogP6) = N3.frac (41606570760920680826799763872678103404157370287118533276686883559582720693129387862587069246738922408489954308201043219888674411627589997339850221) (10596895307427532954997719550055447504100543040533471099125333335660466641532302394286143646222154755432008138438048850646223875659524742167391725761229683968531) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2039995110211 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (2039995110211 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (4161580049684790036464521 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-159028145341 : Int) * (-159028145341 : Int) * (4161580049684790036464521 : Int) = (25289951010598220006281 : Int) * 2039995110211 * 2039995110211 := by decide +kernel
  have hBridge37 : (q11EdgeS005G014082E0LogY * q11EdgeS005G014082E0LogY) = N3.frac (25289951010598220006281) (4161580049684790036464521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G014082E0LogY ^ 2) = (q11EdgeS005G014082E0LogY * q11EdgeS005G014082E0LogY) := pow_two q11EdgeS005G014082E0LogY
  have hBridge39 : (q11EdgeS005G014082E0LogY ^ 2) = N3.frac (25289951010598220006281) (4161580049684790036464521) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (4161580049684790036464521 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (4161580049684790036464521 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 4161580049684790036464521 - (25289951010598220006281 : Int) * 1) * (4161580049684790036464521 : Int) = (4136290098674191816458240 : Int) * 1 * 4161580049684790036464521 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G014082E0LogY ^ 2)) = N3.frac (4136290098674191816458240) (4161580049684790036464521) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (10596895307427532954997719550055447504100543040533471099125333335660466641532302394286143646222154755432008138438048850646223875659524742167391725761229683968531 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (4161580049684790036464521 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (10532497900675840367330590164910295175383202292732215405534829646406825304312582377015844544135733491078930305586553635956304257909421123159022545645312032112640 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (4136290098674191816458240 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (41606570760920680826799763872678103404157370287118533276686883559582720693129387862587069246738922408489954308201043219888674411627589997339850221 : Int) * 4161580049684790036464521 * (10532497900675840367330590164910295175383202292732215405534829646406825304312582377015844544135733491078930305586553635956304257909421123159022545645312032112640 : Int) = (41606570760920680826799763872678103404157370287118533276686883559582720693129387862587069246738922408489954308201043219888674411627589997339850221 : Int) * 10596895307427532954997719550055447504100543040533471099125333335660466641532302394286143646222154755432008138438048850646223875659524742167391725761229683968531 * (4136290098674191816458240 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G014082E0LogY) * q11EdgeS005G014082E0LogP6) / ((1 : Rat) - (q11EdgeS005G014082E0LogY ^ 2))) = N3.frac (41606570760920680826799763872678103404157370287118533276686883559582720693129387862587069246738922408489954308201043219888674411627589997339850221) (10532497900675840367330590164910295175383202292732215405534829646406825304312582377015844544135733491078930305586553635956304257909421123159022545645312032112640) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (10532497900675840367330590164910295175383202292732215405534829646406825304312582377015844544135733491078930305586553635956304257909421123159022545645312032112640 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (5266248950337920183665295082455147587691601146366107702767414823203412652156291188507922272067866745539465152793276817978152128954710561579511272822656016056320 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (41606570760920680826799763872678103404157370287118533276686883559582720693129387862587069246738922408489954308201043219888674411627589997339850221 : Int) * (5266248950337920183665295082455147587691601146366107702767414823203412652156291188507922272067866745539465152793276817978152128954710561579511272822656016056320 : Int) = (41606570760920680826799763872678103404157370287118533276686883559582720693129387862587069246738922408489954308201043219888674411627589997339850221 : Int) * 1 * 10532497900675840367330590164910295175383202292732215405534829646406825304312582377015844544135733491078930305586553635956304257909421123159022545645312032112640 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G014082E0LogY) * q11EdgeS005G014082E0LogP6) / ((1 : Rat) - (q11EdgeS005G014082E0LogY ^ 2)))) = N3.frac (41606570760920680826799763872678103404157370287118533276686883559582720693129387862587069246738922408489954308201043219888674411627589997339850221) (5266248950337920183665295082455147587691601146366107702767414823203412652156291188507922272067866745539465152793276817978152128954710561579511272822656016056320) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS005G014082E0LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS005G014082E0LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS005G014082E0LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G014082E0LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((235120870609 : Int) * 1099511627776 - (940483482435 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := by decide +kernel
  have hBridge71 : (q11EdgeS005G014082E0LogUp - q11EdgeS005G014082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (940483482435 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (940483482435 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 1099511627776 * (940483482435 : Int) = (1 : Int) * 1099511627776 * (940483482435 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G014082E0LogUp - q11EdgeS005G014082E0LogDown) / q11EdgeS005G014082E0LogDown) = N3.frac (1) (940483482435) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (8823149333152331472907298875495149513575757557481905715652437098497399688923074271467980190154044761630020832482864216128246885991572740115 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (5266248950337920183665295082455147587691601146366107702767414823203412652156291188507922272067866745539465152793276817978152128954710561579511272822656016056320 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (19309579484572374006772748635668874488202537536675728243480521018412513057906401024529048330915511400311372226908681665919891139500605392458208000349738725539840 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-1378416792525039259297386519155131174866449566827313506270589857422040683734681921767102722768724119374497733252151120431419913036543288376 : Int) * 5266248950337920183665295082455147587691601146366107702767414823203412652156291188507922272067866745539465152793276817978152128954710561579511272822656016056320 - (41606570760920680826799763872678103404157370287118533276686883559582720693129387862587069246738922408489954308201043219888674411627589997339850221 : Int) * 8823149333152331472907298875495149513575757557481905715652437098497399688923074271467980190154044761630020832482864216128246885991572740115) * (19309579484572374006772748635668874488202537536675728243480521018412513057906401024529048330915511400311372226908681665919891139500605392458208000349738725539840 : Int) = (-3016683455432722730167938958456010591766344204222153144448313845506069117284637134231388270332335452383562244567324022939028941099549401284043880925594863726693 : Int) * 8823149333152331472907298875495149513575757557481905715652437098497399688923074271467980190154044761630020832482864216128246885991572740115 * 5266248950337920183665295082455147587691601146366107702767414823203412652156291188507922272067866745539465152793276817978152128954710561579511272822656016056320 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G014082E0LogY * q11EdgeS005G014082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS005G014082E0LogY) * q11EdgeS005G014082E0LogP6) / ((1 : Rat) - (q11EdgeS005G014082E0LogY ^ 2))))) = N3.frac (-3016683455432722730167938958456010591766344204222153144448313845506069117284637134231388270332335452383562244567324022939028941099549401284043880925594863726693) (19309579484572374006772748635668874488202537536675728243480521018412513057906401024529048330915511400311372226908681665919891139500605392458208000349738725539840) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G014082E0LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (19309579484572374006772748635668874488202537536675728243480521018412513057906401024529048330915511400311372226908681665919891139500605392458208000349738725539840 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (1841505001504170799901270736281287621326688531558583092067768194047213846007003881886391480533171787291657660189502874938954462003765620466061401400541184000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-3016683455432722730167938958456010591766344204222153144448313845506069117284637134231388270332335452383562244567324022939028941099549401284043880925594863726693 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 19309579484572374006772748635668874488202537536675728243480521018412513057906401024529048330915511400311372226908681665919891139500605392458208000349738725539840) * (1841505001504170799901270736281287621326688531558583092067768194047213846007003881886391480533171787291657660189502874938954462003765620466061401400541184000000000000000000000 : Int) = (988740646562269237302105522190030285063587235090397058401585609457664360063908387968443390677477061019816396176995378785256175706801443370225854845914415799638783315535826603 : Int) * 19309579484572374006772748635668874488202537536675728243480521018412513057906401024529048330915511400311372226908681665919891139500605392458208000349738725539840 * 1000000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G014082E0LogY * q11EdgeS005G014082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS005G014082E0LogY) * q11EdgeS005G014082E0LogP6) / ((1 : Rat) - (q11EdgeS005G014082E0LogY ^ 2))))) + ((q11EdgeS005G014082E0LogK : Rat) * L2.lo)) = N3.frac (988740646562269237302105522190030285063587235090397058401585609457664360063908387968443390677477061019816396176995378785256175706801443370225854845914415799638783315535826603) (1841505001504170799901270736281287621326688531558583092067768194047213846007003881886391480533171787291657660189502874938954462003765620466061401400541184000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (8823149333152331472907298875495149513575757557481905715652437098497399688923074271467980190154044761630020832482864216128246885991572740115 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (5266248950337920183665295082455147587691601146366107702767414823203412652156291188507922272067866745539465152793276817978152128954710561579511272822656016056320 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (57928738453717122020318245907006623464607612610027184730441563055237539173719203073587144992746534200934116680726044997759673418501816177374624001049216176619520 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-1378416792525039259297386519155131174866449566827313506270589857422040683734681921767102722768724119374497733252151120431419913036543288376 : Int) * 5266248950337920183665295082455147587691601146366107702767414823203412652156291188507922272067866745539465152793276817978152128954710561579511272822656016056320 + (41606570760920680826799763872678103404157370287118533276686883559582720693129387862587069246738922408489954308201043219888674411627589997339850221 : Int) * 8823149333152331472907298875495149513575757557481905715652437098497399688923074271467980190154044761630020832482864216128246885991572740115) * (57928738453717122020318245907006623464607612610027184730441563055237539173719203073587144992746534200934116680726044997759673418501816177374624001049216176619520 : Int) = (-9050050366297252845947076620389842180493833694391567971198624928786120240415600582838915964464029441627258477408985289822306400347810653015075835796843114475217 : Int) * 8823149333152331472907298875495149513575757557481905715652437098497399688923074271467980190154044761630020832482864216128246885991572740115 * 5266248950337920183665295082455147587691601146366107702767414823203412652156291188507922272067866745539465152793276817978152128954710561579511272822656016056320 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G014082E0LogY * q11EdgeS005G014082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS005G014082E0LogY) * q11EdgeS005G014082E0LogP6) / ((1 : Rat) - (q11EdgeS005G014082E0LogY ^ 2))))) = N3.frac (-9050050366297252845947076620389842180493833694391567971198624928786120240415600582838915964464029441627258477408985289822306400347810653015075835796843114475217) (57928738453717122020318245907006623464607612610027184730441563055237539173719203073587144992746534200934116680726044997759673418501816177374624001049216176619520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (57928738453717122020318245907006623464607612610027184730441563055237539173719203073587144992746534200934116680726044997759673418501816177374624001049216176619520 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (940483482435 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (11585747690743424404063649181401324692921522522005436946088312611047507834743840614717428998549306840186823336145208999551934683700363235474924800209843235323904 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-9050050366297252845947076620389842180493833694391567971198624928786120240415600582838915964464029441627258477408985289822306400347810653015075835796843114475217 : Int) * 940483482435 + (1 : Int) * 57928738453717122020318245907006623464607612610027184730441563055237539173719203073587144992746534200934116680726044997759673418501816177374624001049216176619520) * (11585747690743424404063649181401324692921522522005436946088312611047507834743840614717428998549306840186823336145208999551934683700363235474924800209843235323904 : Int) = (-1810010073247131641842869230237783268060992762751755910681224333006641737840541924344708798697672041707116208797288880043709502736353303928742408765334143830365 : Int) * 57928738453717122020318245907006623464607612610027184730441563055237539173719203073587144992746534200934116680726044997759673418501816177374624001049216176619520 * 940483482435 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G014082E0LogY * q11EdgeS005G014082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS005G014082E0LogY) * q11EdgeS005G014082E0LogP6) / ((1 : Rat) - (q11EdgeS005G014082E0LogY ^ 2))))) + ((q11EdgeS005G014082E0LogUp - q11EdgeS005G014082E0LogDown) / q11EdgeS005G014082E0LogDown)) = N3.frac (-1810010073247131641842869230237783268060992762751755910681224333006641737840541924344708798697672041707116208797288880043709502736353303928742408765334143830365) (11585747690743424404063649181401324692921522522005436946088312611047507834743840614717428998549306840186823336145208999551934683700363235474924800209843235323904) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G014082E0LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (11585747690743424404063649181401324692921522522005436946088312611047507834743840614717428998549306840186823336145208999551934683700363235474924800209843235323904 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (5524515004512512399703812208843862863980065594675749276203304582141641538021011645659174441599515361874972980568508624816863386011296861398184204201623552000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-1810010073247131641842869230237783268060992762751755910681224333006641737840541924344708798697672041707116208797288880043709502736353303928742408765334143830365 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 11585747690743424404063649181401324692921522522005436946088312611047507834743840614717428998549306840186823336145208999551934683700363235474924800209843235323904) * (5524515004512512399703812208843862863980065594675749276203304582141641538021011645659174441599515361874972980568508624816863386011296861398184204201623552000000000000000000000 : Int) = (2966221939692769128279321428652842373155543184612191398689123005368749787133486499662190748345675559403051639350790728755315477107587684412719502591696006970528576814383322111 : Int) * 11585747690743424404063649181401324692921522522005436946088312611047507834743840614717428998549306840186823336145208999551934683700363235474924800209843235323904 * 500000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G014082E0LogY * q11EdgeS005G014082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS005G014082E0LogY) * q11EdgeS005G014082E0LogP6) / ((1 : Rat) - (q11EdgeS005G014082E0LogY ^ 2))))) + ((q11EdgeS005G014082E0LogUp - q11EdgeS005G014082E0LogDown) / q11EdgeS005G014082E0LogDown)) + ((q11EdgeS005G014082E0LogK : Rat) * L2.hi)) = N3.frac (2966221939692769128279321428652842373155543184612191398689123005368749787133486499662190748345675559403051639350790728755315477107587684412719502591696006970528576814383322111) (5524515004512512399703812208843862863980065594675749276203304582141641538021011645659174441599515361874972980568508624816863386011296861398184204201623552000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1841505001504170799901270736281287621326688531558583092067768194047213846007003881886391480533171787291657660189502874938954462003765620466061401400541184000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (590349652518 : Int) * 1841505001504170799901270736281287621326688531558583092067768194047213846007003881886391480533171787291657660189502874938954462003765620466061401400541184000000000000000000000 ≤ (988740646562269237302105522190030285063587235090397058401585609457664360063908387968443390677477061019816396176995378785256175706801443370225854845914415799638783315535826603 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (988740646562269237302105522190030285063587235090397058401585609457664360063908387968443390677477061019816396176995378785256175706801443370225854845914415799638783315535826603 : Int) * 1099511627776 < ((590349652518 : Int)+1) * 1841505001504170799901270736281287621326688531558583092067768194047213846007003881886391480533171787291657660189502874938954462003765620466061401400541184000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G014082E0LogY * q11EdgeS005G014082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS005G014082E0LogY) * q11EdgeS005G014082E0LogP6) / ((1 : Rat) - (q11EdgeS005G014082E0LogY ^ 2))))) + ((q11EdgeS005G014082E0LogK : Rat) * L2.lo))) = N3.frac (590349652518) 1099511627776 := root129_rdn_cert (590349652518 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (5524515004512512399703812208843862863980065594675749276203304582141641538021011645659174441599515361874972980568508624816863386011296861398184204201623552000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((590349652521 : Int)-1) * 5524515004512512399703812208843862863980065594675749276203304582141641538021011645659174441599515361874972980568508624816863386011296861398184204201623552000000000000000000000 < (2966221939692769128279321428652842373155543184612191398689123005368749787133486499662190748345675559403051639350790728755315477107587684412719502591696006970528576814383322111 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (2966221939692769128279321428652842373155543184612191398689123005368749787133486499662190748345675559403051639350790728755315477107587684412719502591696006970528576814383322111 : Int) * 1099511627776 ≤ (590349652521 : Int) * 5524515004512512399703812208843862863980065594675749276203304582141641538021011645659174441599515361874972980568508624816863386011296861398184204201623552000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G014082E0LogY * q11EdgeS005G014082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS005G014082E0LogY) * q11EdgeS005G014082E0LogP6) / ((1 : Rat) - (q11EdgeS005G014082E0LogY ^ 2))))) + ((q11EdgeS005G014082E0LogUp - q11EdgeS005G014082E0LogDown) / q11EdgeS005G014082E0LogDown)) + ((q11EdgeS005G014082E0LogK : Rat) * L2.hi))) = N3.frac (590349652521) 1099511627776 := root129_rup_cert (590349652521 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G014082E0LogPositive.lo = N3.frac (295174826259) (549755813888) := by simp only [q11EdgeS005G014082E0LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G014082E0LogPositive.hi = N3.frac (590349652521) (1099511627776) := by simp only [q11EdgeS005G014082E0LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (590349652518 : Int) * 549755813888 = (295174826259 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G014082E0LogY * q11EdgeS005G014082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS005G014082E0LogY) * q11EdgeS005G014082E0LogP6) / ((1 : Rat) - (q11EdgeS005G014082E0LogY ^ 2))))) + ((q11EdgeS005G014082E0LogK : Rat) * L2.lo))) = q11EdgeS005G014082E0LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (590349652521 : Int) * 1099511627776 = (590349652521 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G014082E0LogY * q11EdgeS005G014082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS005G014082E0LogY) * q11EdgeS005G014082E0LogP6) / ((1 : Rat) - (q11EdgeS005G014082E0LogY ^ 2))))) + ((q11EdgeS005G014082E0LogUp - q11EdgeS005G014082E0LogDown) / q11EdgeS005G014082E0LogDown)) + ((q11EdgeS005G014082E0LogK : Rat) * L2.hi))) = q11EdgeS005G014082E0LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G014082E0LogValue : QI := ⟨((295174826259 : Rat) / 549755813888), ((590349652521 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G014082E0LogValue_exact : logI q11EdgeS005G014082E0LogArgument = q11EdgeS005G014082E0LogValue := by
  refine q11LogI082_exact q11EdgeS005G014082E0LogArgument q11EdgeS005G014082E0LogK q11EdgeS005G014082E0LogPositive q11EdgeS005G014082E0LogValue q11EdgeS005G014082E0LogK_exact q11EdgeS005G014082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G014082E0LogArgument = N3.frac (88668688917585057050245806642489115444001) (51830923299199166392004419872000025000000) := by simp only [q11EdgeS005G014082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (51830923299199166392004419872000025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 51830923299199166392004419872000025000000 < (88668688917585057050245806642489115444001 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G014082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G014082E0LogPositive.lo = N3.frac (295174826259) (549755813888) := by simp only [q11EdgeS005G014082E0LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G014082E0LogPositive.hi = N3.frac (590349652521) (1099511627776) := by simp only [q11EdgeS005G014082E0LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G014082E0LogValue.lo = N3.frac (295174826259) (549755813888) := by simp only [q11EdgeS005G014082E0LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G014082E0LogValue.hi = N3.frac (590349652521) (1099511627776) := by simp only [q11EdgeS005G014082E0LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (295174826259 : Int) * 549755813888 = (295174826259 : Int) * 549755813888 := by decide +kernel
  have hBridge16 : q11EdgeS005G014082E0LogPositive.lo = q11EdgeS005G014082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (590349652521 : Int) * 1099511627776 = (590349652521 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G014082E0LogPositive.hi = q11EdgeS005G014082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G014082E0AtanMagnitude : Rat := ((165539233490322559249 : Rat) / 247518587368750000000)
def q11EdgeS005G014082E0AtanReduced : Rat := ((165539233490322559249 : Rat) / 247518587368750000000)
def q11EdgeS005G014082E0AtanRatio : Rat := ((-80398828144959763004 : Rat) / 1486692049945967677747)
def q11EdgeS005G014082E0AtanDown : Rat := ((-59460495809 : Rat) / 1099511627776)
def q11EdgeS005G014082E0AtanUp : Rat := ((-929070247 : Rat) / 17179869184)
def q11EdgeS005G014082E0AtanIndex : Nat := 3
theorem q11EdgeS005G014082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G014082E0AtanArgument = q11EdgeS005G014082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS005G014082E0AtanArgument = N3.frac (165539233490322559249) (247518587368750000000) := by simp only [q11EdgeS005G014082E0AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (247518587368750000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 247518587368750000000 ≤ (165539233490322559249 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G014082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G014082E0AtanMagnitude = N3.frac (165539233490322559249) (247518587368750000000) := by simp only [q11EdgeS005G014082E0AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (247518587368750000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (247518587368750000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (165539233490322559249 : Int) * 247518587368750000000 = (165539233490322559249 : Int) * 247518587368750000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G014082E0AtanArgument = q11EdgeS005G014082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G014082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS005G014082E0AtanMagnitude = q11EdgeS005G014082E0AtanReduced := by
  have hBridge1 : q11EdgeS005G014082E0AtanMagnitude = N3.frac (165539233490322559249) (247518587368750000000) := by simp only [q11EdgeS005G014082E0AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (247518587368750000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (165539233490322559249 : Int) * 1 ≤ (1 : Int) * 247518587368750000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G014082E0AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G014082E0AtanReduced = N3.frac (165539233490322559249) (247518587368750000000) := by simp only [q11EdgeS005G014082E0AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (247518587368750000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (247518587368750000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (165539233490322559249 : Int) * 247518587368750000000 = (165539233490322559249 : Int) * 247518587368750000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G014082E0AtanMagnitude = q11EdgeS005G014082E0AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G014082E0AtanIndex_exact : atIdx q11EdgeS005G014082E0AtanReduced = q11EdgeS005G014082E0AtanIndex := by
  have hBridge1 : q11EdgeS005G014082E0AtanReduced = N3.frac (165539233490322559249) (247518587368750000000) := by simp only [q11EdgeS005G014082E0AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (247518587368750000000 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 247518587368750000000 ≤ (165539233490322559249 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G014082E0AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (247518587368750000000 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 247518587368750000000 ≤ (165539233490322559249 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G014082E0AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := by decide +kernel
  have hInt35 : 0 < (247518587368750000000 : Int) := by decide +kernel
  have hInt36 : (5 : Int) * 247518587368750000000 ≤ (165539233490322559249 : Int) * 8 := by decide +kernel
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS005G014082E0AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS005G014082E0AtanIndex]
theorem q11EdgeS005G014082E0AtanRatio_exact : (q11EdgeS005G014082E0AtanReduced - (q11EdgeS005G014082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS005G014082E0AtanReduced * ((q11EdgeS005G014082E0AtanIndex : Rat) / 4)) = q11EdgeS005G014082E0AtanRatio := by
  have hBridge1 : q11EdgeS005G014082E0AtanReduced = N3.frac (165539233490322559249) (247518587368750000000) := by simp only [q11EdgeS005G014082E0AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS005G014082E0AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS005G014082E0AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G014082E0AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G014082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (247518587368750000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (247518587368750000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((165539233490322559249 : Int) * 4 - (3 : Int) * 247518587368750000000) * (247518587368750000000 : Int) = (-20099707036239940751 : Int) * 247518587368750000000 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G014082E0AtanReduced - ((q11EdgeS005G014082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (-20099707036239940751) (247518587368750000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (247518587368750000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (990074349475000000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (165539233490322559249 : Int) * (3 : Int) * (990074349475000000000 : Int) = (496617700470967677747 : Int) * 247518587368750000000 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G014082E0AtanReduced * ((q11EdgeS005G014082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (496617700470967677747) (990074349475000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (990074349475000000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (990074349475000000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 990074349475000000000 + (496617700470967677747 : Int) * 1) * (990074349475000000000 : Int) = (1486692049945967677747 : Int) * 1 * 990074349475000000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G014082E0AtanReduced * ((q11EdgeS005G014082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1486692049945967677747) (990074349475000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (247518587368750000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (990074349475000000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1486692049945967677747 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1486692049945967677747 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-20099707036239940751 : Int) * 990074349475000000000 * (1486692049945967677747 : Int) = (-80398828144959763004 : Int) * 247518587368750000000 * (1486692049945967677747 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G014082E0AtanReduced - ((q11EdgeS005G014082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G014082E0AtanReduced * ((q11EdgeS005G014082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-80398828144959763004) (1486692049945967677747) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G014082E0AtanRatio = N3.frac (-80398828144959763004) (1486692049945967677747) := by simp only [q11EdgeS005G014082E0AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (1486692049945967677747 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (1486692049945967677747 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-80398828144959763004 : Int) * 1486692049945967677747 = (-80398828144959763004 : Int) * 1486692049945967677747 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G014082E0AtanReduced - ((q11EdgeS005G014082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G014082E0AtanReduced * ((q11EdgeS005G014082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G014082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G014082E0AtanDown_exact : rdn q11EdgeS005G014082E0AtanRatio = q11EdgeS005G014082E0AtanDown := by
  have hBridge1 : q11EdgeS005G014082E0AtanRatio = N3.frac (-80398828144959763004) (1486692049945967677747) := by simp only [q11EdgeS005G014082E0AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1486692049945967677747 : Nat) := by decide +kernel
  have hInt3 : (-59460495809 : Int) * 1486692049945967677747 ≤ (-80398828144959763004 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-80398828144959763004 : Int) * 1099511627776 < ((-59460495809 : Int)+1) * 1486692049945967677747 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G014082E0AtanRatio) = N3.frac (-59460495809) 1099511627776 := root129_rdn_cert (-59460495809 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G014082E0AtanDown = N3.frac (-59460495809) (1099511627776) := by simp only [q11EdgeS005G014082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-59460495809 : Int) * 1099511627776 = (-59460495809 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G014082E0AtanRatio) = q11EdgeS005G014082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G014082E0AtanUp_exact : rup q11EdgeS005G014082E0AtanRatio = q11EdgeS005G014082E0AtanUp := by
  have hBridge1 : q11EdgeS005G014082E0AtanRatio = N3.frac (-80398828144959763004) (1486692049945967677747) := by simp only [q11EdgeS005G014082E0AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1486692049945967677747 : Nat) := by decide +kernel
  have hInt3 : ((-59460495808 : Int)-1) * 1486692049945967677747 < (-80398828144959763004 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-80398828144959763004 : Int) * 1099511627776 ≤ (-59460495808 : Int) * 1486692049945967677747 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G014082E0AtanRatio) = N3.frac (-59460495808) 1099511627776 := root129_rup_cert (-59460495808 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G014082E0AtanUp = N3.frac (-929070247) (17179869184) := by simp only [q11EdgeS005G014082E0AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-59460495808 : Int) * 17179869184 = (-929070247 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G014082E0AtanRatio) = q11EdgeS005G014082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G014082E0AtanH0 : Rat := ((812617151635239722960499994168411128088021129627284657959366090489317635966719247812926870169484374203567479164580613285103 : Rat) / (315 * 2 ^ 400))
def q11EdgeS005G014082E0AtanH1 : Rat := ((223885912049245935182813734401670435604964246735267027379723113506810840059829398178222041492799377 : Rat) / (315 * 2 ^ 320))
def q11EdgeS005G014082E0AtanH2 : Rat := ((111079368143413749327552105932306218651255226853852470730802480923194874863 : Rat) / (315 * 2 ^ 240))
def q11EdgeS005G014082E0AtanH3 : Rat := ((13123666799036316938024726676202057553594171467805 : Rat) / (63 * 2 ^ 160))
def q11EdgeS005G014082E0AtanH4 : Rat := ((1206033096427659269335237 : Rat) / (9 * 2 ^ 80))
def q11EdgeS005G014082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G014082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G014082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G014082E0AtanP1 : Rat := ((3535550561852106564481 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G014082E0AtanP2 : Rat := ((12500117775412746405891250044913612610799361 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G014082E0AtanP3 : Rat := ((44194798424078039975114378472986471717318230832210281460900096641 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G014082E0AtanP4 : Rat := ((156252944399189707994867518402364539201217189713382267354076868735455392679723398008321 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G014082E0AtanP5 : Rat := ((552440185361601139688714292527837910585946820299721932051350235800511356786630246646489495244302805161046401 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G014082E0AtanP6 : Rat := ((1953180207744890805714393956153079946463070530271068471732317133231863981879104710925043846814383449932689949496431325683139482881 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G014082E0AtanH6_exact : hsum (-q11EdgeS005G014082E0AtanDown ^ 2) 6 0 = q11EdgeS005G014082E0AtanH6 := by
  have hBridge1 : q11EdgeS005G014082E0AtanDown = N3.frac (-59460495809) (1099511627776) := by simp only [q11EdgeS005G014082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-59460495809 : Int) * (-59460495809 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3535550561852106564481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G014082E0AtanDown * q11EdgeS005G014082E0AtanDown) = N3.frac (3535550561852106564481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082E0AtanDown ^ 2) = (q11EdgeS005G014082E0AtanDown * q11EdgeS005G014082E0AtanDown) := pow_two q11EdgeS005G014082E0AtanDown
  have hBridge8 : (q11EdgeS005G014082E0AtanDown ^ 2) = N3.frac (3535550561852106564481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G014082E0AtanDown ^ 2)) = N3.frac (-3535550561852106564481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3535550561852106564481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G014082E0AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G014082E0AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G014082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G014082E0AtanH5_exact : hsum (-q11EdgeS005G014082E0AtanDown ^ 2) 5 1 = q11EdgeS005G014082E0AtanH5 := by
  have hBridge1 : q11EdgeS005G014082E0AtanDown = N3.frac (-59460495809) (1099511627776) := by simp only [q11EdgeS005G014082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-59460495809 : Int) * (-59460495809 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3535550561852106564481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G014082E0AtanDown * q11EdgeS005G014082E0AtanDown) = N3.frac (3535550561852106564481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082E0AtanDown ^ 2) = (q11EdgeS005G014082E0AtanDown * q11EdgeS005G014082E0AtanDown) := pow_two q11EdgeS005G014082E0AtanDown
  have hBridge8 : (q11EdgeS005G014082E0AtanDown ^ 2) = N3.frac (3535550561852106564481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G014082E0AtanDown ^ 2)) = N3.frac (-3535550561852106564481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3535550561852106564481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G014082E0AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G014082E0AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G014082E0AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G014082E0AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-3535550561852106564481 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G014082E0AtanDown ^ 2)) * q11EdgeS005G014082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G014082E0AtanDown ^ 2)) * q11EdgeS005G014082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G014082E0AtanDown ^ 2)) * q11EdgeS005G014082E0AtanH6)) = q11EdgeS005G014082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G014082E0AtanDown ^ 2) 5 0 q11EdgeS005G014082E0AtanH6 q11EdgeS005G014082E0AtanH5 q11EdgeS005G014082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_27d7e9da0043575d : q11EdgeS005G014082E0AtanH4 = N3.frac (1206033096427659269335237) (((9 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G014082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082E0AtanH4_exact : hsum (-q11EdgeS005G014082E0AtanDown ^ 2) 4 2 = q11EdgeS005G014082E0AtanH4 := by
  have hBridge1 : q11EdgeS005G014082E0AtanDown = N3.frac (-59460495809) (1099511627776) := by simp only [q11EdgeS005G014082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-59460495809 : Int) * (-59460495809 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3535550561852106564481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G014082E0AtanDown * q11EdgeS005G014082E0AtanDown) = N3.frac (3535550561852106564481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082E0AtanDown ^ 2) = (q11EdgeS005G014082E0AtanDown * q11EdgeS005G014082E0AtanDown) := pow_two q11EdgeS005G014082E0AtanDown
  have hBridge8 : (q11EdgeS005G014082E0AtanDown ^ 2) = N3.frac (3535550561852106564481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G014082E0AtanDown ^ 2)) = N3.frac (-3535550561852106564481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3535550561852106564481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G014082E0AtanH4 = N3.frac (1206033096427659269335237) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_27d7e9da0043575d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G014082E0AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G014082E0AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-3535550561852106564481 : Int) * (1 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (-321413687441100596771 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G014082E0AtanDown ^ 2)) * q11EdgeS005G014082E0AtanH5) = N3.frac (-321413687441100596771) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 80 : Nat) : Int) + (-321413687441100596771 : Int) * 9) * (((9 * 2 ^ 80 : Nat) : Int) : Int) = (1206033096427659269335237 : Int) * 9 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G014082E0AtanDown ^ 2)) * q11EdgeS005G014082E0AtanH5)) = N3.frac (1206033096427659269335237) (((9 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (1206033096427659269335237 : Int) * ((9 * 2 ^ 80 : Nat) : Int) = (1206033096427659269335237 : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G014082E0AtanDown ^ 2)) * q11EdgeS005G014082E0AtanH5)) = q11EdgeS005G014082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G014082E0AtanDown ^ 2) 4 1 q11EdgeS005G014082E0AtanH5 q11EdgeS005G014082E0AtanH4 q11EdgeS005G014082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_40f92d6dc77a7b8b : q11EdgeS005G014082E0AtanH3 = N3.frac (13123666799036316938024726676202057553594171467805) (((63 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G014082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082E0AtanH3_exact : hsum (-q11EdgeS005G014082E0AtanDown ^ 2) 3 3 = q11EdgeS005G014082E0AtanH3 := by
  have hBridge1 : q11EdgeS005G014082E0AtanDown = N3.frac (-59460495809) (1099511627776) := by simp only [q11EdgeS005G014082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-59460495809 : Int) * (-59460495809 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3535550561852106564481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G014082E0AtanDown * q11EdgeS005G014082E0AtanDown) = N3.frac (3535550561852106564481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082E0AtanDown ^ 2) = (q11EdgeS005G014082E0AtanDown * q11EdgeS005G014082E0AtanDown) := pow_two q11EdgeS005G014082E0AtanDown
  have hBridge8 : (q11EdgeS005G014082E0AtanDown ^ 2) = N3.frac (3535550561852106564481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G014082E0AtanDown ^ 2)) = N3.frac (-3535550561852106564481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3535550561852106564481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G014082E0AtanH3 = N3.frac (13123666799036316938024726676202057553594171467805) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_40f92d6dc77a7b8b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G014082E0AtanH4 = N3.frac (1206033096427659269335237) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_27d7e9da0043575d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-3535550561852106564481 : Int) * (1206033096427659269335237 : Int) * (((9 * 2 ^ 160 : Nat) : Int) : Int) = (-4263990991687046544062402606355660472745916997 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G014082E0AtanDown ^ 2)) * q11EdgeS005G014082E0AtanH4) = N3.frac (-4263990991687046544062402606355660472745916997) (((9 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 160 : Nat) : Int) + (-4263990991687046544062402606355660472745916997 : Int) * 7) * (((63 * 2 ^ 160 : Nat) : Int) : Int) = (13123666799036316938024726676202057553594171467805 : Int) * 7 * ((9 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G014082E0AtanDown ^ 2)) * q11EdgeS005G014082E0AtanH4)) = N3.frac (13123666799036316938024726676202057553594171467805) (((63 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (13123666799036316938024726676202057553594171467805 : Int) * ((63 * 2 ^ 160 : Nat) : Int) = (13123666799036316938024726676202057553594171467805 : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G014082E0AtanDown ^ 2)) * q11EdgeS005G014082E0AtanH4)) = q11EdgeS005G014082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G014082E0AtanDown ^ 2) 3 2 q11EdgeS005G014082E0AtanH4 q11EdgeS005G014082E0AtanH3 q11EdgeS005G014082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_dc2b6f8995fb4fc1 : q11EdgeS005G014082E0AtanH2 = N3.frac (111079368143413749327552105932306218651255226853852470730802480923194874863) (((315 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G014082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082E0AtanH2_exact : hsum (-q11EdgeS005G014082E0AtanDown ^ 2) 2 4 = q11EdgeS005G014082E0AtanH2 := by
  have hBridge1 : q11EdgeS005G014082E0AtanDown = N3.frac (-59460495809) (1099511627776) := by simp only [q11EdgeS005G014082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-59460495809 : Int) * (-59460495809 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3535550561852106564481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G014082E0AtanDown * q11EdgeS005G014082E0AtanDown) = N3.frac (3535550561852106564481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082E0AtanDown ^ 2) = (q11EdgeS005G014082E0AtanDown * q11EdgeS005G014082E0AtanDown) := pow_two q11EdgeS005G014082E0AtanDown
  have hBridge8 : (q11EdgeS005G014082E0AtanDown ^ 2) = N3.frac (3535550561852106564481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G014082E0AtanDown ^ 2)) = N3.frac (-3535550561852106564481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3535550561852106564481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G014082E0AtanH2 = N3.frac (111079368143413749327552105932306218651255226853852470730802480923194874863) (((315 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_dc2b6f8995fb4fc1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G014082E0AtanH3 = N3.frac (13123666799036316938024726676202057553594171467805) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_40f92d6dc77a7b8b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-3535550561852106564481 : Int) * (13123666799036316938024726676202057553594171467805 : Int) * (((63 * 2 ^ 240 : Nat) : Int) : Int) = (-46399387524892687239127322899529569175251729862304726171741951648034205 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G014082E0AtanDown ^ 2)) * q11EdgeS005G014082E0AtanH3) = N3.frac (-46399387524892687239127322899529569175251729862304726171741951648034205) (((63 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((63 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 240 : Nat) : Int) + (-46399387524892687239127322899529569175251729862304726171741951648034205 : Int) * 5) * (((315 * 2 ^ 240 : Nat) : Int) : Int) = (111079368143413749327552105932306218651255226853852470730802480923194874863 : Int) * 5 * ((63 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G014082E0AtanDown ^ 2)) * q11EdgeS005G014082E0AtanH3)) = N3.frac (111079368143413749327552105932306218651255226853852470730802480923194874863) (((315 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (111079368143413749327552105932306218651255226853852470730802480923194874863 : Int) * ((315 * 2 ^ 240 : Nat) : Int) = (111079368143413749327552105932306218651255226853852470730802480923194874863 : Int) * ((315 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G014082E0AtanDown ^ 2)) * q11EdgeS005G014082E0AtanH3)) = q11EdgeS005G014082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G014082E0AtanDown ^ 2) 2 3 q11EdgeS005G014082E0AtanH3 q11EdgeS005G014082E0AtanH2 q11EdgeS005G014082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_36ac950b80732b3f : q11EdgeS005G014082E0AtanH1 = N3.frac (223885912049245935182813734401670435604964246735267027379723113506810840059829398178222041492799377) (((315 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G014082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082E0AtanH1_exact : hsum (-q11EdgeS005G014082E0AtanDown ^ 2) 1 5 = q11EdgeS005G014082E0AtanH1 := by
  have hBridge1 : q11EdgeS005G014082E0AtanDown = N3.frac (-59460495809) (1099511627776) := by simp only [q11EdgeS005G014082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-59460495809 : Int) * (-59460495809 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3535550561852106564481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G014082E0AtanDown * q11EdgeS005G014082E0AtanDown) = N3.frac (3535550561852106564481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082E0AtanDown ^ 2) = (q11EdgeS005G014082E0AtanDown * q11EdgeS005G014082E0AtanDown) := pow_two q11EdgeS005G014082E0AtanDown
  have hBridge8 : (q11EdgeS005G014082E0AtanDown ^ 2) = N3.frac (3535550561852106564481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G014082E0AtanDown ^ 2)) = N3.frac (-3535550561852106564481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3535550561852106564481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G014082E0AtanH1 = N3.frac (223885912049245935182813734401670435604964246735267027379723113506810840059829398178222041492799377) (((315 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_36ac950b80732b3f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G014082E0AtanH2 = N3.frac (111079368143413749327552105932306218651255226853852470730802480923194874863) (((315 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_dc2b6f8995fb4fc1
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-3535550561852106564481 : Int) * (111079368143413749327552105932306218651255226853852470730802480923194874863 : Int) * (((315 * 2 ^ 320 : Nat) : Int) : Int) = (-392726722449623468663544746132536428319728112181513464716255314522231147137859574188977635541103 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((315 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G014082E0AtanDown ^ 2)) * q11EdgeS005G014082E0AtanH2) = N3.frac (-392726722449623468663544746132536428319728112181513464716255314522231147137859574188977635541103) (((315 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 320 : Nat) : Int) + (-392726722449623468663544746132536428319728112181513464716255314522231147137859574188977635541103 : Int) * 3) * (((315 * 2 ^ 320 : Nat) : Int) : Int) = (223885912049245935182813734401670435604964246735267027379723113506810840059829398178222041492799377 : Int) * 3 * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G014082E0AtanDown ^ 2)) * q11EdgeS005G014082E0AtanH2)) = N3.frac (223885912049245935182813734401670435604964246735267027379723113506810840059829398178222041492799377) (((315 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (223885912049245935182813734401670435604964246735267027379723113506810840059829398178222041492799377 : Int) * ((315 * 2 ^ 320 : Nat) : Int) = (223885912049245935182813734401670435604964246735267027379723113506810840059829398178222041492799377 : Int) * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G014082E0AtanDown ^ 2)) * q11EdgeS005G014082E0AtanH2)) = q11EdgeS005G014082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G014082E0AtanDown ^ 2) 1 4 q11EdgeS005G014082E0AtanH2 q11EdgeS005G014082E0AtanH1 q11EdgeS005G014082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_c648ac123617dfc1 : q11EdgeS005G014082E0AtanH0 = N3.frac (812617151635239722960499994168411128088021129627284657959366090489317635966719247812926870169484374203567479164580613285103) (((315 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G014082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082E0AtanH0_exact : hsum (-q11EdgeS005G014082E0AtanDown ^ 2) 0 6 = q11EdgeS005G014082E0AtanH0 := by
  have hBridge1 : q11EdgeS005G014082E0AtanDown = N3.frac (-59460495809) (1099511627776) := by simp only [q11EdgeS005G014082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-59460495809 : Int) * (-59460495809 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3535550561852106564481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G014082E0AtanDown * q11EdgeS005G014082E0AtanDown) = N3.frac (3535550561852106564481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082E0AtanDown ^ 2) = (q11EdgeS005G014082E0AtanDown * q11EdgeS005G014082E0AtanDown) := pow_two q11EdgeS005G014082E0AtanDown
  have hBridge8 : (q11EdgeS005G014082E0AtanDown ^ 2) = N3.frac (3535550561852106564481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G014082E0AtanDown ^ 2)) = N3.frac (-3535550561852106564481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3535550561852106564481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G014082E0AtanH0 = N3.frac (812617151635239722960499994168411128088021129627284657959366090489317635966719247812926870169484374203567479164580613285103) (((315 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c648ac123617dfc1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G014082E0AtanH1 = N3.frac (223885912049245935182813734401670435604964246735267027379723113506810840059829398178222041492799377) (((315 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_36ac950b80732b3f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-3535550561852106564481 : Int) * (223885912049245935182813734401670435604964246735267027379723113506810840059829398178222041492799377 : Int) * (((315 * 2 ^ 400 : Nat) : Int) : Int) = (-791559962136482781114545012537612325836195113920748582291606820986364968585728495411416113759042698742020006834847128337 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G014082E0AtanDown ^ 2)) * q11EdgeS005G014082E0AtanH1) = N3.frac (-791559962136482781114545012537612325836195113920748582291606820986364968585728495411416113759042698742020006834847128337) (((315 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 400 : Nat) : Int) + (-791559962136482781114545012537612325836195113920748582291606820986364968585728495411416113759042698742020006834847128337 : Int) * 1) * (((315 * 2 ^ 400 : Nat) : Int) : Int) = (812617151635239722960499994168411128088021129627284657959366090489317635966719247812926870169484374203567479164580613285103 : Int) * 1 * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G014082E0AtanDown ^ 2)) * q11EdgeS005G014082E0AtanH1)) = N3.frac (812617151635239722960499994168411128088021129627284657959366090489317635966719247812926870169484374203567479164580613285103) (((315 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (812617151635239722960499994168411128088021129627284657959366090489317635966719247812926870169484374203567479164580613285103 : Int) * ((315 * 2 ^ 400 : Nat) : Int) = (812617151635239722960499994168411128088021129627284657959366090489317635966719247812926870169484374203567479164580613285103 : Int) * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G014082E0AtanDown ^ 2)) * q11EdgeS005G014082E0AtanH1)) = q11EdgeS005G014082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G014082E0AtanDown ^ 2) 0 5 q11EdgeS005G014082E0AtanH1 q11EdgeS005G014082E0AtanH0 q11EdgeS005G014082E0AtanH1_exact hBridge33
theorem q11EdgeS005G014082E0AtanP0_exact : (q11EdgeS005G014082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G014082E0AtanP0 := by
  have hBridge1 : q11EdgeS005G014082E0AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G014082E0AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G014082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_d762bf01dc078605 : q11EdgeS005G014082E0AtanP1 = N3.frac (3535550561852106564481) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G014082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082E0AtanP1_exact : (q11EdgeS005G014082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G014082E0AtanP1 := by
  have hBridge1 : q11EdgeS005G014082E0AtanP1 = N3.frac (3535550561852106564481) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d762bf01dc078605
  have hBridge2 : q11EdgeS005G014082E0AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G014082E0AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G014082E0AtanDown = N3.frac (-59460495809) (1099511627776) := by simp only [q11EdgeS005G014082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-59460495809 : Int) * (-59460495809 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3535550561852106564481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G014082E0AtanDown * q11EdgeS005G014082E0AtanDown) = N3.frac (3535550561852106564481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G014082E0AtanDown ^ 2) = (q11EdgeS005G014082E0AtanDown * q11EdgeS005G014082E0AtanDown) := pow_two q11EdgeS005G014082E0AtanDown
  have hBridge10 : (q11EdgeS005G014082E0AtanDown ^ 2) = N3.frac (3535550561852106564481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3535550561852106564481 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3535550561852106564481 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G014082E0AtanP0 * (q11EdgeS005G014082E0AtanDown ^ 2)) = N3.frac (3535550561852106564481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3535550561852106564481 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (3535550561852106564481 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G014082E0AtanP0 * (q11EdgeS005G014082E0AtanDown ^ 2)) = q11EdgeS005G014082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G014082E0AtanDown ^ 2) 0 q11EdgeS005G014082E0AtanP0 q11EdgeS005G014082E0AtanP1 q11EdgeS005G014082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_27d54ec926cf7583 : q11EdgeS005G014082E0AtanP2 = N3.frac (12500117775412746405891250044913612610799361) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G014082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082E0AtanP2_exact : (q11EdgeS005G014082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G014082E0AtanP2 := by
  have hBridge1 : q11EdgeS005G014082E0AtanP2 = N3.frac (12500117775412746405891250044913612610799361) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_27d54ec926cf7583
  have hBridge2 : q11EdgeS005G014082E0AtanP1 = N3.frac (3535550561852106564481) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d762bf01dc078605
  have hBridge3 : q11EdgeS005G014082E0AtanDown = N3.frac (-59460495809) (1099511627776) := by simp only [q11EdgeS005G014082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-59460495809 : Int) * (-59460495809 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3535550561852106564481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G014082E0AtanDown * q11EdgeS005G014082E0AtanDown) = N3.frac (3535550561852106564481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G014082E0AtanDown ^ 2) = (q11EdgeS005G014082E0AtanDown * q11EdgeS005G014082E0AtanDown) := pow_two q11EdgeS005G014082E0AtanDown
  have hBridge10 : (q11EdgeS005G014082E0AtanDown ^ 2) = N3.frac (3535550561852106564481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3535550561852106564481 : Int) * (3535550561852106564481 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (12500117775412746405891250044913612610799361 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G014082E0AtanP1 * (q11EdgeS005G014082E0AtanDown ^ 2)) = N3.frac (12500117775412746405891250044913612610799361) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12500117775412746405891250044913612610799361 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (12500117775412746405891250044913612610799361 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G014082E0AtanP1 * (q11EdgeS005G014082E0AtanDown ^ 2)) = q11EdgeS005G014082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G014082E0AtanDown ^ 2) 1 q11EdgeS005G014082E0AtanP1 q11EdgeS005G014082E0AtanP2 q11EdgeS005G014082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_54245510c768a780 : q11EdgeS005G014082E0AtanP3 = N3.frac (44194798424078039975114378472986471717318230832210281460900096641) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G014082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082E0AtanP3_exact : (q11EdgeS005G014082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G014082E0AtanP3 := by
  have hBridge1 : q11EdgeS005G014082E0AtanP3 = N3.frac (44194798424078039975114378472986471717318230832210281460900096641) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_54245510c768a780
  have hBridge2 : q11EdgeS005G014082E0AtanP2 = N3.frac (12500117775412746405891250044913612610799361) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_27d54ec926cf7583
  have hBridge3 : q11EdgeS005G014082E0AtanDown = N3.frac (-59460495809) (1099511627776) := by simp only [q11EdgeS005G014082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-59460495809 : Int) * (-59460495809 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3535550561852106564481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G014082E0AtanDown * q11EdgeS005G014082E0AtanDown) = N3.frac (3535550561852106564481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G014082E0AtanDown ^ 2) = (q11EdgeS005G014082E0AtanDown * q11EdgeS005G014082E0AtanDown) := pow_two q11EdgeS005G014082E0AtanDown
  have hBridge10 : (q11EdgeS005G014082E0AtanDown ^ 2) = N3.frac (3535550561852106564481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12500117775412746405891250044913612610799361 : Int) * (3535550561852106564481 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (44194798424078039975114378472986471717318230832210281460900096641 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G014082E0AtanP2 * (q11EdgeS005G014082E0AtanDown ^ 2)) = N3.frac (44194798424078039975114378472986471717318230832210281460900096641) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (44194798424078039975114378472986471717318230832210281460900096641 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (44194798424078039975114378472986471717318230832210281460900096641 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G014082E0AtanP2 * (q11EdgeS005G014082E0AtanDown ^ 2)) = q11EdgeS005G014082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G014082E0AtanDown ^ 2) 2 q11EdgeS005G014082E0AtanP2 q11EdgeS005G014082E0AtanP3 q11EdgeS005G014082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_ef94acd5467554ab : q11EdgeS005G014082E0AtanP4 = N3.frac (156252944399189707994867518402364539201217189713382267354076868735455392679723398008321) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G014082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082E0AtanP4_exact : (q11EdgeS005G014082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G014082E0AtanP4 := by
  have hBridge1 : q11EdgeS005G014082E0AtanP4 = N3.frac (156252944399189707994867518402364539201217189713382267354076868735455392679723398008321) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ef94acd5467554ab
  have hBridge2 : q11EdgeS005G014082E0AtanP3 = N3.frac (44194798424078039975114378472986471717318230832210281460900096641) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_54245510c768a780
  have hBridge3 : q11EdgeS005G014082E0AtanDown = N3.frac (-59460495809) (1099511627776) := by simp only [q11EdgeS005G014082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-59460495809 : Int) * (-59460495809 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3535550561852106564481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G014082E0AtanDown * q11EdgeS005G014082E0AtanDown) = N3.frac (3535550561852106564481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G014082E0AtanDown ^ 2) = (q11EdgeS005G014082E0AtanDown * q11EdgeS005G014082E0AtanDown) := pow_two q11EdgeS005G014082E0AtanDown
  have hBridge10 : (q11EdgeS005G014082E0AtanDown ^ 2) = N3.frac (3535550561852106564481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (44194798424078039975114378472986471717318230832210281460900096641 : Int) * (3535550561852106564481 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (156252944399189707994867518402364539201217189713382267354076868735455392679723398008321 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G014082E0AtanP3 * (q11EdgeS005G014082E0AtanDown ^ 2)) = N3.frac (156252944399189707994867518402364539201217189713382267354076868735455392679723398008321) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (156252944399189707994867518402364539201217189713382267354076868735455392679723398008321 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (156252944399189707994867518402364539201217189713382267354076868735455392679723398008321 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G014082E0AtanP3 * (q11EdgeS005G014082E0AtanDown ^ 2)) = q11EdgeS005G014082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G014082E0AtanDown ^ 2) 3 q11EdgeS005G014082E0AtanP3 q11EdgeS005G014082E0AtanP4 q11EdgeS005G014082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_f34bab6365450a8d : q11EdgeS005G014082E0AtanP5 = N3.frac (552440185361601139688714292527837910585946820299721932051350235800511356786630246646489495244302805161046401) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G014082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082E0AtanP5_exact : (q11EdgeS005G014082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G014082E0AtanP5 := by
  have hBridge1 : q11EdgeS005G014082E0AtanP5 = N3.frac (552440185361601139688714292527837910585946820299721932051350235800511356786630246646489495244302805161046401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f34bab6365450a8d
  have hBridge2 : q11EdgeS005G014082E0AtanP4 = N3.frac (156252944399189707994867518402364539201217189713382267354076868735455392679723398008321) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ef94acd5467554ab
  have hBridge3 : q11EdgeS005G014082E0AtanDown = N3.frac (-59460495809) (1099511627776) := by simp only [q11EdgeS005G014082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-59460495809 : Int) * (-59460495809 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3535550561852106564481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G014082E0AtanDown * q11EdgeS005G014082E0AtanDown) = N3.frac (3535550561852106564481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G014082E0AtanDown ^ 2) = (q11EdgeS005G014082E0AtanDown * q11EdgeS005G014082E0AtanDown) := pow_two q11EdgeS005G014082E0AtanDown
  have hBridge10 : (q11EdgeS005G014082E0AtanDown ^ 2) = N3.frac (3535550561852106564481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (156252944399189707994867518402364539201217189713382267354076868735455392679723398008321 : Int) * (3535550561852106564481 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (552440185361601139688714292527837910585946820299721932051350235800511356786630246646489495244302805161046401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G014082E0AtanP4 * (q11EdgeS005G014082E0AtanDown ^ 2)) = N3.frac (552440185361601139688714292527837910585946820299721932051350235800511356786630246646489495244302805161046401) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (552440185361601139688714292527837910585946820299721932051350235800511356786630246646489495244302805161046401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (552440185361601139688714292527837910585946820299721932051350235800511356786630246646489495244302805161046401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G014082E0AtanP4 * (q11EdgeS005G014082E0AtanDown ^ 2)) = q11EdgeS005G014082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G014082E0AtanDown ^ 2) 4 q11EdgeS005G014082E0AtanP4 q11EdgeS005G014082E0AtanP5 q11EdgeS005G014082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_1c4704e1d6aa6b85 : q11EdgeS005G014082E0AtanP6 = N3.frac (1953180207744890805714393956153079946463070530271068471732317133231863981879104710925043846814383449932689949496431325683139482881) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G014082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082E0AtanP6_exact : (q11EdgeS005G014082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G014082E0AtanP6 := by
  have hBridge1 : q11EdgeS005G014082E0AtanP6 = N3.frac (1953180207744890805714393956153079946463070530271068471732317133231863981879104710925043846814383449932689949496431325683139482881) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_1c4704e1d6aa6b85
  have hBridge2 : q11EdgeS005G014082E0AtanP5 = N3.frac (552440185361601139688714292527837910585946820299721932051350235800511356786630246646489495244302805161046401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f34bab6365450a8d
  have hBridge3 : q11EdgeS005G014082E0AtanDown = N3.frac (-59460495809) (1099511627776) := by simp only [q11EdgeS005G014082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-59460495809 : Int) * (-59460495809 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3535550561852106564481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G014082E0AtanDown * q11EdgeS005G014082E0AtanDown) = N3.frac (3535550561852106564481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G014082E0AtanDown ^ 2) = (q11EdgeS005G014082E0AtanDown * q11EdgeS005G014082E0AtanDown) := pow_two q11EdgeS005G014082E0AtanDown
  have hBridge10 : (q11EdgeS005G014082E0AtanDown ^ 2) = N3.frac (3535550561852106564481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (552440185361601139688714292527837910585946820299721932051350235800511356786630246646489495244302805161046401 : Int) * (3535550561852106564481 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (1953180207744890805714393956153079946463070530271068471732317133231863981879104710925043846814383449932689949496431325683139482881 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G014082E0AtanP5 * (q11EdgeS005G014082E0AtanDown ^ 2)) = N3.frac (1953180207744890805714393956153079946463070530271068471732317133231863981879104710925043846814383449932689949496431325683139482881) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1953180207744890805714393956153079946463070530271068471732317133231863981879104710925043846814383449932689949496431325683139482881 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (1953180207744890805714393956153079946463070530271068471732317133231863981879104710925043846814383449932689949496431325683139482881 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G014082E0AtanP5 * (q11EdgeS005G014082E0AtanDown ^ 2)) = q11EdgeS005G014082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G014082E0AtanDown ^ 2) 5 q11EdgeS005G014082E0AtanP5 q11EdgeS005G014082E0AtanP6 q11EdgeS005G014082E0AtanP5_exact hBridge19
def q11EdgeS005G014082E0AtanSeries : QI := ⟨((-58413625761847933321339449707988550331917246926807264724257248568955430224398796376501468877861289111671762107285479257889176695446640893081036715705777089447 : Rat) / (315 * 2 ^ 520)), ((-58413625760864576899809139785318552632508268700993521767864684792881493216222107482846316595080985501717724829588008455027979247599559720716180228978874160217 : Rat) / (315 * 2 ^ 520))⟩
def q11EdgeS005G014082E0AtanShifted : QI := ⟨((60781802837658666640751115634511626779785256661203454116172032270174295137338373987986050186841420794584332649842448087242381598752296385401514025158314181577358852825205513 : Rat) / (30040740966796875 * 2 ^ 520)), ((60781802837752446817162888892162056384269683884568194715624289410891468485780100375818393797048543066900630221129760584883956612570201754922245302608576089215000798612239607 : Rat) / (30040740966796875 * 2 ^ 520))⟩
def q11EdgeS005G014082E0AtanPositive : QI := ⟨((60781802837658666640751115634511626779785256661203454116172032270174295137338373987986050186841420794584332649842448087242381598752296385401514025158314181577358852825205513 : Rat) / (30040740966796875 * 2 ^ 520)), ((60781802837752446817162888892162056384269683884568194715624289410891468485780100375818393797048543066900630221129760584883956612570201754922245302608576089215000798612239607 : Rat) / (30040740966796875 * 2 ^ 520))⟩
def q11EdgeS005G014082E0AtanValue : QI := ⟨((648134319139 : Rat) / 1099511627776), ((648134319141 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_27087f9a84826f20 : q11EdgeS005G014082E0AtanSeries.lo = N3.frac (-58413625761847933321339449707988550331917246926807264724257248568955430224398796376501468877861289111671762107285479257889176695446640893081036715705777089447) (((315 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G014082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_86a5f7099a236fc9 : q11EdgeS005G014082E0AtanSeries.hi = N3.frac (-58413625760864576899809139785318552632508268700993521767864684792881493216222107482846316595080985501717724829588008455027979247599559720716180228978874160217) (((315 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G014082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082E0AtanSeries_exact : atser q11EdgeS005G014082E0AtanRatio = q11EdgeS005G014082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G014082E0AtanRatio q11EdgeS005G014082E0AtanDown q11EdgeS005G014082E0AtanUp q11EdgeS005G014082E0AtanH0 q11EdgeS005G014082E0AtanP6 q11EdgeS005G014082E0AtanSeries
    q11EdgeS005G014082E0AtanDown_exact q11EdgeS005G014082E0AtanUp_exact q11EdgeS005G014082E0AtanH0_exact q11EdgeS005G014082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G014082E0AtanDown = N3.frac (-59460495809) (1099511627776) := by simp only [q11EdgeS005G014082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G014082E0AtanUp = N3.frac (-929070247) (17179869184) := by simp only [q11EdgeS005G014082E0AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G014082E0AtanH0 = N3.frac (812617151635239722960499994168411128088021129627284657959366090489317635966719247812926870169484374203567479164580613285103) (((315 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c648ac123617dfc1
  have hBridge7 : q11EdgeS005G014082E0AtanP6 = N3.frac (1953180207744890805714393956153079946463070530271068471732317133231863981879104710925043846814383449932689949496431325683139482881) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_1c4704e1d6aa6b85
  have hInt8 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-59460495809 : Int) * 1 < (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge11 : q11EdgeS005G014082E0AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt14 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt15 : (-59460495809 : Int) * (812617151635239722960499994168411128088021129627284657959366090489317635966719247812926870169484374203567479164580613285103 : Int) * (((315 * 2 ^ 440 : Nat) : Int) : Int) = (-48318618739128689043803130975795334321866742561306605136642885915836786052668897498060170579736112752022211807714240377481516653633327 : Int) * 1099511627776 * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G014082E0AtanDown * q11EdgeS005G014082E0AtanH0) = N3.frac (-48318618739128689043803130975795334321866742561306605136642885915836786052668897498060170579736112752022211807714240377481516653633327) (((315 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G014082E0AtanDown) = N3.frac (59460495809) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-59460495809) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (59460495809 : Int) * (1953180207744890805714393956153079946463070530271068471732317133231863981879104710925043846814383449932689949496431325683139482881 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (116137063556836829094343355080815139919109349638454274497391477870392142919780557608630726166647885125641672074128976501238629283808127745729 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G014082E0AtanDown) * q11EdgeS005G014082E0AtanP6) = N3.frac (116137063556836829094343355080815139919109349638454274497391477870392142919780557608630726166647885125641672074128976501238629283808127745729) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (116137063556836829094343355080815139919109349638454274497391477870392142919780557608630726166647885125641672074128976501238629283808127745729 : Int) * 1 * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (8933620273602833007257181160062703070700719202958021115183959836184010993829273662202363551280606548126282467240690500095279175677548288133 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G014082E0AtanDown) * q11EdgeS005G014082E0AtanP6) / (13 : Rat)) = N3.frac (8933620273602833007257181160062703070700719202958021115183959836184010993829273662202363551280606548126282467240690500095279175677548288133) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt32 : (((315 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt33 : ((-48318618739128689043803130975795334321866742561306605136642885915836786052668897498060170579736112752022211807714240377481516653633327 : Int) * ((1 * 2 ^ 520 : Nat) : Int) - (8933620273602833007257181160062703070700719202958021115183959836184010993829273662202363551280606548126282467240690500095279175677548288133 : Int) * ((315 * 2 ^ 440 : Nat) : Int)) * (((315 * 2 ^ 520 : Nat) : Int) : Int) = (-58413625761847933321339449707988550331917246926807264724257248568955430224398796376501468877861289111671762107285479257889176695446640893081036715705777089447 : Int) * ((315 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G014082E0AtanDown * q11EdgeS005G014082E0AtanH0) - (((-q11EdgeS005G014082E0AtanDown) * q11EdgeS005G014082E0AtanP6) / (13 : Rat))) = N3.frac (-58413625761847933321339449707988550331917246926807264724257248568955430224398796376501468877861289111671762107285479257889176695446640893081036715705777089447) (((315 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt36 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt37 : (((315 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt38 : ((-48318618739128689043803130975795334321866742561306605136642885915836786052668897498060170579736112752022211807714240377481516653633327 : Int) * ((1 * 2 ^ 520 : Nat) : Int) + (8933620273602833007257181160062703070700719202958021115183959836184010993829273662202363551280606548126282467240690500095279175677548288133 : Int) * ((315 * 2 ^ 440 : Nat) : Int)) * (((315 * 2 ^ 520 : Nat) : Int) : Int) = (-58413625761847927693158677338203755759893116087304330182804150705402127658504099580574542765418881924182724800503353938331222333811625833055156038850355565657 : Int) * ((315 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G014082E0AtanDown * q11EdgeS005G014082E0AtanH0) + (((-q11EdgeS005G014082E0AtanDown) * q11EdgeS005G014082E0AtanP6) / (13 : Rat))) = N3.frac (-58413625761847927693158677338203755759893116087304330182804150705402127658504099580574542765418881924182724800503353938331222333811625833055156038850355565657) (((315 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-929070247 : Int) * 1099511627776 - (-59460495809 : Int) * 17179869184) * (1099511627776 : Int) = (1 : Int) * 17179869184 * 1099511627776 := by decide +kernel
  have hBridge44 : (q11EdgeS005G014082E0AtanUp - q11EdgeS005G014082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((315 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((315 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt48 : ((-58413625761847927693158677338203755759893116087304330182804150705402127658504099580574542765418881924182724800503353938331222333811625833055156038850355565657 : Int) * 1099511627776 + (1 : Int) * ((315 * 2 ^ 520 : Nat) : Int)) * (((315 * 2 ^ 520 : Nat) : Int) : Int) = (-58413625760864576899809139785318552632508268700993521767864684792881493216222107482846316595080985501717724829588008455027979247599559720716180228978874160217 : Int) * ((315 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G014082E0AtanDown * q11EdgeS005G014082E0AtanH0) + (((-q11EdgeS005G014082E0AtanDown) * q11EdgeS005G014082E0AtanP6) / (13 : Rat))) + (q11EdgeS005G014082E0AtanUp - q11EdgeS005G014082E0AtanDown)) = N3.frac (-58413625760864576899809139785318552632508268700993521767864684792881493216222107482846316595080985501717724829588008455027979247599559720716180228978874160217) (((315 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G014082E0AtanSeries.lo = N3.frac (-58413625761847933321339449707988550331917246926807264724257248568955430224398796376501468877861289111671762107285479257889176695446640893081036715705777089447) (((315 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_27087f9a84826f20
  have hBridge53 : q11EdgeS005G014082E0AtanSeries.hi = N3.frac (-58413625760864576899809139785318552632508268700993521767864684792881493216222107482846316595080985501717724829588008455027979247599559720716180228978874160217) (((315 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_86a5f7099a236fc9
  have hInt54 : (((315 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt55 : (((315 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt56 : (-58413625761847933321339449707988550331917246926807264724257248568955430224398796376501468877861289111671762107285479257889176695446640893081036715705777089447 : Int) * ((315 * 2 ^ 520 : Nat) : Int) = (-58413625761847933321339449707988550331917246926807264724257248568955430224398796376501468877861289111671762107285479257889176695446640893081036715705777089447 : Int) * ((315 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G014082E0AtanDown * q11EdgeS005G014082E0AtanH0) - (((-q11EdgeS005G014082E0AtanDown) * q11EdgeS005G014082E0AtanP6) / (13 : Rat))) = q11EdgeS005G014082E0AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((315 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt59 : (((315 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt60 : (-58413625760864576899809139785318552632508268700993521767864684792881493216222107482846316595080985501717724829588008455027979247599559720716180228978874160217 : Int) * ((315 * 2 ^ 520 : Nat) : Int) = (-58413625760864576899809139785318552632508268700993521767864684792881493216222107482846316595080985501717724829588008455027979247599559720716180228978874160217 : Int) * ((315 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G014082E0AtanDown * q11EdgeS005G014082E0AtanH0) + (((-q11EdgeS005G014082E0AtanDown) * q11EdgeS005G014082E0AtanP6) / (13 : Rat))) + (q11EdgeS005G014082E0AtanUp - q11EdgeS005G014082E0AtanDown)) = q11EdgeS005G014082E0AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_49d55c183a41992f : q11EdgeS005G014082E0AtanShifted.lo = N3.frac (60781802837658666640751115634511626779785256661203454116172032270174295137338373987986050186841420794584332649842448087242381598752296385401514025158314181577358852825205513) (((30040740966796875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G014082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_fb6e7f522e2a35b9 : q11EdgeS005G014082E0AtanShifted.hi = N3.frac (60781802837752446817162888892162056384269683884568194715624289410891468485780100375818393797048543066900630221129760584883956612570201754922245302608576089215000798612239607) (((30040740966796875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G014082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082E0AtanShifted_exact : atanS q11EdgeS005G014082E0AtanReduced = q11EdgeS005G014082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G014082E0AtanReduced q11EdgeS005G014082E0AtanRatio q11EdgeS005G014082E0AtanIndex q11EdgeS005G014082E0AtanSeries q11EdgeS005G014082E0AtanShifted
    q11EdgeS005G014082E0AtanIndex_exact q11EdgeS005G014082E0AtanRatio_exact q11EdgeS005G014082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G014082E0AtanSeries.lo = N3.frac (-58413625761847933321339449707988550331917246926807264724257248568955430224398796376501468877861289111671762107285479257889176695446640893081036715705777089447) (((315 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_27087f9a84826f20
  have hBridge9 : q11EdgeS005G014082E0AtanSeries.hi = N3.frac (-58413625760864576899809139785318552632508268700993521767864684792881493216222107482846316595080985501717724829588008455027979247599559720716180228978874160217) (((315 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_86a5f7099a236fc9
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((315 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt12 : (((30040740966796875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 30040740966796875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 30040740966796874)
  have hInt13 : ((643501108793284386802 : Int) * ((315 * 2 ^ 520 : Nat) : Int) + (-58413625761847933321339449707988550331917246926807264724257248568955430224398796376501468877861289111671762107285479257889176695446640893081036715705777089447 : Int) * 1000000000000000000000) * (((30040740966796875 * 2 ^ 520 : Nat) : Int) : Int) = (60781802837658666640751115634511626779785256661203454116172032270174295137338373987986050186841420794584332649842448087242381598752296385401514025158314181577358852825205513 : Int) * 1000000000000000000000 * ((315 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS005G014082E0AtanSeries.lo) = N3.frac (60781802837658666640751115634511626779785256661203454116172032270174295137338373987986050186841420794584332649842448087242381598752296385401514025158314181577358852825205513) (((30040740966796875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((315 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt17 : (((30040740966796875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 30040740966796875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 30040740966796874)
  have hInt18 : ((643501108793284386803 : Int) * ((315 * 2 ^ 520 : Nat) : Int) + (-58413625760864576899809139785318552632508268700993521767864684792881493216222107482846316595080985501717724829588008455027979247599559720716180228978874160217 : Int) * 1000000000000000000000) * (((30040740966796875 * 2 ^ 520 : Nat) : Int) : Int) = (60781802837752446817162888892162056384269683884568194715624289410891468485780100375818393797048543066900630221129760584883956612570201754922245302608576089215000798612239607 : Int) * 1000000000000000000000 * ((315 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS005G014082E0AtanSeries.hi) = N3.frac (60781802837752446817162888892162056384269683884568194715624289410891468485780100375818393797048543066900630221129760584883956612570201754922245302608576089215000798612239607) (((30040740966796875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G014082E0AtanShifted.lo = N3.frac (60781802837658666640751115634511626779785256661203454116172032270174295137338373987986050186841420794584332649842448087242381598752296385401514025158314181577358852825205513) (((30040740966796875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_49d55c183a41992f
  have hBridge21 : q11EdgeS005G014082E0AtanShifted.hi = N3.frac (60781802837752446817162888892162056384269683884568194715624289410891468485780100375818393797048543066900630221129760584883956612570201754922245302608576089215000798612239607) (((30040740966796875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fb6e7f522e2a35b9
  have hInt22 : (((30040740966796875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 30040740966796875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 30040740966796874)
  have hInt23 : (((30040740966796875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 30040740966796875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 30040740966796874)
  have hInt24 : (60781802837658666640751115634511626779785256661203454116172032270174295137338373987986050186841420794584332649842448087242381598752296385401514025158314181577358852825205513 : Int) * ((30040740966796875 * 2 ^ 520 : Nat) : Int) = (60781802837658666640751115634511626779785256661203454116172032270174295137338373987986050186841420794584332649842448087242381598752296385401514025158314181577358852825205513 : Int) * ((30040740966796875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS005G014082E0AtanSeries.lo) = q11EdgeS005G014082E0AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((30040740966796875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 30040740966796875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 30040740966796874)
  have hInt27 : (((30040740966796875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 30040740966796875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 30040740966796874)
  have hInt28 : (60781802837752446817162888892162056384269683884568194715624289410891468485780100375818393797048543066900630221129760584883956612570201754922245302608576089215000798612239607 : Int) * ((30040740966796875 * 2 ^ 520 : Nat) : Int) = (60781802837752446817162888892162056384269683884568194715624289410891468485780100375818393797048543066900630221129760584883956612570201754922245302608576089215000798612239607 : Int) * ((30040740966796875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS005G014082E0AtanSeries.hi) = q11EdgeS005G014082E0AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G014082E0AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_dd10ff568d9da54c : q11EdgeS005G014082E0AtanPositive.lo = N3.frac (60781802837658666640751115634511626779785256661203454116172032270174295137338373987986050186841420794584332649842448087242381598752296385401514025158314181577358852825205513) (((30040740966796875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G014082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c8582515bb77718f : q11EdgeS005G014082E0AtanPositive.hi = N3.frac (60781802837752446817162888892162056384269683884568194715624289410891468485780100375818393797048543066900630221129760584883956612570201754922245302608576089215000798612239607) (((30040740966796875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G014082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082E0AtanPositive_exact : atanP q11EdgeS005G014082E0AtanMagnitude = q11EdgeS005G014082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G014082E0AtanMagnitude q11EdgeS005G014082E0AtanReduced q11EdgeS005G014082E0AtanShifted q11EdgeS005G014082E0AtanPositive
    q11EdgeS005G014082E0AtanReduced_exact q11EdgeS005G014082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G014082E0AtanMagnitude = N3.frac (165539233490322559249) (247518587368750000000) := by simp only [q11EdgeS005G014082E0AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (247518587368750000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (165539233490322559249 : Int) * 1 ≤ (1 : Int) * 247518587368750000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G014082E0AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G014082E0AtanShifted.lo = N3.frac (60781802837658666640751115634511626779785256661203454116172032270174295137338373987986050186841420794584332649842448087242381598752296385401514025158314181577358852825205513) (((30040740966796875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_49d55c183a41992f
  have hBridge10 : q11EdgeS005G014082E0AtanShifted.hi = N3.frac (60781802837752446817162888892162056384269683884568194715624289410891468485780100375818393797048543066900630221129760584883956612570201754922245302608576089215000798612239607) (((30040740966796875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fb6e7f522e2a35b9
  have hBridge11 : q11EdgeS005G014082E0AtanPositive.lo = N3.frac (60781802837658666640751115634511626779785256661203454116172032270174295137338373987986050186841420794584332649842448087242381598752296385401514025158314181577358852825205513) (((30040740966796875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dd10ff568d9da54c
  have hBridge12 : q11EdgeS005G014082E0AtanPositive.hi = N3.frac (60781802837752446817162888892162056384269683884568194715624289410891468485780100375818393797048543066900630221129760584883956612570201754922245302608576089215000798612239607) (((30040740966796875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c8582515bb77718f
  have hInt13 : (((30040740966796875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 30040740966796875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 30040740966796874)
  have hInt14 : (((30040740966796875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 30040740966796875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 30040740966796874)
  have hInt15 : (60781802837658666640751115634511626779785256661203454116172032270174295137338373987986050186841420794584332649842448087242381598752296385401514025158314181577358852825205513 : Int) * ((30040740966796875 * 2 ^ 520 : Nat) : Int) = (60781802837658666640751115634511626779785256661203454116172032270174295137338373987986050186841420794584332649842448087242381598752296385401514025158314181577358852825205513 : Int) * ((30040740966796875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G014082E0AtanShifted.lo = q11EdgeS005G014082E0AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((30040740966796875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 30040740966796875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 30040740966796874)
  have hInt18 : (((30040740966796875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 30040740966796875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 30040740966796874)
  have hInt19 : (60781802837752446817162888892162056384269683884568194715624289410891468485780100375818393797048543066900630221129760584883956612570201754922245302608576089215000798612239607 : Int) * ((30040740966796875 * 2 ^ 520 : Nat) : Int) = (60781802837752446817162888892162056384269683884568194715624289410891468485780100375818393797048543066900630221129760584883956612570201754922245302608576089215000798612239607 : Int) * ((30040740966796875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G014082E0AtanShifted.hi = q11EdgeS005G014082E0AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G014082E0AtanValue_exact : atanI q11EdgeS005G014082E0AtanArgument = q11EdgeS005G014082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G014082E0AtanArgument q11EdgeS005G014082E0AtanMagnitude q11EdgeS005G014082E0AtanPositive q11EdgeS005G014082E0AtanValue
    q11EdgeS005G014082E0AtanMagnitude_exact q11EdgeS005G014082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G014082E0AtanArgument = N3.frac (165539233490322559249) (247518587368750000000) := by simp only [q11EdgeS005G014082E0AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (247518587368750000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 247518587368750000000 ≤ (165539233490322559249 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G014082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G014082E0AtanPositive.lo = N3.frac (60781802837658666640751115634511626779785256661203454116172032270174295137338373987986050186841420794584332649842448087242381598752296385401514025158314181577358852825205513) (((30040740966796875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dd10ff568d9da54c
  have hBridge10 : q11EdgeS005G014082E0AtanPositive.hi = N3.frac (60781802837752446817162888892162056384269683884568194715624289410891468485780100375818393797048543066900630221129760584883956612570201754922245302608576089215000798612239607) (((30040740966796875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c8582515bb77718f
  have hInt11 : 0 < ((30040740966796875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 30040740966796875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 30040740966796874)
  have hInt12 : (648134319139 : Int) * ((30040740966796875 * 2 ^ 520 : Nat) : Int) ≤ (60781802837658666640751115634511626779785256661203454116172032270174295137338373987986050186841420794584332649842448087242381598752296385401514025158314181577358852825205513 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 63934744248617195845198992682152816470203660640589925376419459512140914135995018202855380525867545259472123604880797011133704966668434411705733895328247536725730000359129088 rfl
  have hInt13 : (60781802837658666640751115634511626779785256661203454116172032270174295137338373987986050186841420794584332649842448087242381598752296385401514025158314181577358852825205513 : Int) * 1099511627776 < ((648134319139 : Int)+1) * ((30040740966796875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 39177059900111273060216482767916556824620563809766615492304218582887300450752230275967627382398435690780806945137345225656638614526955469474114723737096463274269999640870911 rfl
  have hBridge14 : (rdn q11EdgeS005G014082E0AtanPositive.lo) = N3.frac (648134319139) 1099511627776 := root129_rdn_cert (648134319139 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((30040740966796875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 30040740966796875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 30040740966796874)
  have hInt16 : ((648134319141 : Int)-1) * ((30040740966796875 * 2 ^ 520 : Nat) : Int) < (60781802837752446817162888892162056384269683884568194715624289410891468485780100375818393797048543066900630221129760584883956612570201754922245302608576089215000798612239607 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 63935334519517980309633616844455888780153312457978647294954537799839713314400572763817830760757848848927557113138959229678186681943068377739238220453566119283532129508524031 rfl
  have hInt17 : (60781802837752446817162888892162056384269683884568194715624289410891468485780100375818393797048543066900630221129760584883956612570201754922245302608576089215000798612239607 : Int) * 1099511627776 ≤ (648134319141 : Int) * ((30040740966796875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 39176469629210488595781858605613484514670911992377893573769140295188501272346675715005177147508132101325373436879183007112156899252321503440610398611777880716467870491475968 rfl
  have hBridge18 : (rup q11EdgeS005G014082E0AtanPositive.hi) = N3.frac (648134319141) 1099511627776 := root129_rup_cert (648134319141 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G014082E0AtanValue.lo = N3.frac (648134319139) (1099511627776) := by simp only [q11EdgeS005G014082E0AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G014082E0AtanValue.hi = N3.frac (648134319141) (1099511627776) := by simp only [q11EdgeS005G014082E0AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (648134319139 : Int) * 1099511627776 = (648134319139 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G014082E0AtanPositive.lo) = q11EdgeS005G014082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (648134319141 : Int) * 1099511627776 = (648134319141 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G014082E0AtanPositive.hi) = q11EdgeS005G014082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G014082E0 : EV := ⟨⟨((59904039637 : Rat) / 549755813888), ((59904039639 : Rat) / 549755813888)⟩, ⟨((295174826259 : Rat) / 1099511627776), ((590349652521 : Rat) / 2199023255552)⟩, ⟨((648134319139 : Rat) / 1099511627776), ((648134319141 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G014082E0AtU_exact : edge q11EdgeS005G014082E0U q11EdgeS005G014082Y = q11EdgeS005G014082E0 := by
  refine q11Edge082_exact q11EdgeS005G014082E0U q11EdgeS005G014082Y q11EdgeS005G014082E0LogArgument q11EdgeS005G014082E0AtanArgument q11EdgeS005G014082E0LogValue q11EdgeS005G014082E0AtanValue q11EdgeS005G014082E0
    q11EdgeS005G014082E0LogArgument_exact q11EdgeS005G014082E0AtanArgument_exact q11EdgeS005G014082E0LogValue_exact q11EdgeS005G014082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G014082E0U = N3.frac (165539233490322559249) (227664057987200005000) := by simp only [q11EdgeS005G014082E0U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G014082Y = N3.frac (49503717473750000) (45532811597440001) := by simp only [q11EdgeS005G014082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt17 : 0 < (227664057987200005000 : Int) := by decide +kernel
  have hInt18 : (0 : Int) * 227664057987200005000 ≤ (165539233490322559249 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G014082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (45532811597440001 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 45532811597440001 ≤ (49503717473750000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G014082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G014082E0LogValue.lo = N3.frac (295174826259) (549755813888) := by simp only [q11EdgeS005G014082E0LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G014082E0LogValue.hi = N3.frac (590349652521) (1099511627776) := by simp only [q11EdgeS005G014082E0LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (295174826259 : Int) * (1099511627776 : Int) = (295174826259 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082E0LogValue.lo) = N3.frac (295174826259) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (590349652521 : Int) * (2199023255552 : Int) = (590349652521 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082E0LogValue.hi) = N3.frac (590349652521) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G014082E0AtanValue.lo = N3.frac (648134319139) (1099511627776) := by simp only [q11EdgeS005G014082E0AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G014082E0AtanValue.hi = N3.frac (648134319141) (1099511627776) := by simp only [q11EdgeS005G014082E0AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((295174826259 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-804336801517 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082E0LogValue.lo) - (1 : Rat)) = N3.frac (-804336801517) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (227664057987200005000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (14724663469623290098236784640000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (165539233490322559249 : Int) * (-804336801517 : Int) * (14724663469623290098236784640000 : Int) = (-7832311623010699734057081504749 : Int) * 227664057987200005000 * 1099511627776 := by decide +kernel
  have hBridge47 : (q11EdgeS005G014082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082E0LogValue.lo) - (1 : Rat))) = N3.frac (-7832311623010699734057081504749) (14724663469623290098236784640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (45532811597440001 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (3128990987294949145875316736 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (49503717473750000 : Int) * (648134319139 : Int) * (3128990987294949145875316736 : Int) = (2005316138731148334693828125 : Int) * 45532811597440001 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G014082Y * q11EdgeS005G014082E0AtanValue.lo) = N3.frac (2005316138731148334693828125) (3128990987294949145875316736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (14724663469623290098236784640000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (3128990987294949145875316736 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (250319278983595931670025338880000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-7832311623010699734057081504749 : Int) * 3128990987294949145875316736 + (2005316138731148334693828125 : Int) * 14724663469623290098236784640000) * (250319278983595931670025338880000 : Int) = (27275993507309971296535864419267 : Int) * 14724663469623290098236784640000 * 3128990987294949145875316736 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G014082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS005G014082Y * q11EdgeS005G014082E0AtanValue.lo)) = N3.frac (27275993507309971296535864419267) (250319278983595931670025338880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((590349652521 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1608673603031 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082E0LogValue.hi) - (1 : Rat)) = N3.frac (-1608673603031) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (227664057987200005000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (500638557967191863340050677760000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (165539233490322559249 : Int) * (-1608673603031 : Int) * (500638557967191863340050677760000 : Int) = (-266298595181867173257469803483719 : Int) * 227664057987200005000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G014082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082E0LogValue.hi) - (1 : Rat))) = N3.frac (-266298595181867173257469803483719) (500638557967191863340050677760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (45532811597440001 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (3128990987294949145875316736 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (49503717473750000 : Int) * (648134319141 : Int) * (3128990987294949145875316736 : Int) = (2005316138737336299378046875 : Int) * 45532811597440001 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G014082Y * q11EdgeS005G014082E0AtanValue.hi) = N3.frac (2005316138737336299378046875) (3128990987294949145875316736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (500638557967191863340050677760000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (3128990987294949145875316736 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (500638557967191863340050677760000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-266298595181867173257469803483719 : Int) * 3128990987294949145875316736 + (2005316138737336299378046875 : Int) * 500638557967191863340050677760000) * (500638557967191863340050677760000 : Int) = (54551987016106634643017696516281 : Int) * 500638557967191863340050677760000 * 3128990987294949145875316736 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G014082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS005G014082Y * q11EdgeS005G014082E0AtanValue.hi)) = N3.frac (54551987016106634643017696516281) (500638557967191863340050677760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (250319278983595931670025338880000 : Nat) := by decide +kernel
  have hInt79 : (119808079274 : Int) * 250319278983595931670025338880000 ≤ (27275993507309971296535864419267 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (27275993507309971296535864419267 : Int) * 1099511627776 < ((119808079274 : Int)+1) * 250319278983595931670025338880000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G014082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS005G014082Y * q11EdgeS005G014082E0AtanValue.lo))) = N3.frac (119808079274) 1099511627776 := root129_rdn_cert (119808079274 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (500638557967191863340050677760000 : Nat) := by decide +kernel
  have hInt83 : ((119808079278 : Int)-1) * 500638557967191863340050677760000 < (54551987016106634643017696516281 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (54551987016106634643017696516281 : Int) * 1099511627776 ≤ (119808079278 : Int) * 500638557967191863340050677760000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G014082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS005G014082Y * q11EdgeS005G014082E0AtanValue.hi))) = N3.frac (119808079278) 1099511627776 := root129_rup_cert (119808079278 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G014082E0.g.lo = N3.frac (59904039637) (549755813888) := by simp only [q11EdgeS005G014082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (119808079274 : Int) * 549755813888 = (59904039637 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G014082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS005G014082Y * q11EdgeS005G014082E0AtanValue.lo))) = q11EdgeS005G014082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G014082E0.g.hi = N3.frac (59904039639) (549755813888) := by simp only [q11EdgeS005G014082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (119808079278 : Int) * 549755813888 = (59904039639 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G014082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS005G014082Y * q11EdgeS005G014082E0AtanValue.hi))) = q11EdgeS005G014082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G014082E0.l.lo = N3.frac (295174826259) (1099511627776) := by simp only [q11EdgeS005G014082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (295174826259 : Int) * 1099511627776 = (295174826259 : Int) * 1099511627776 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082E0LogValue.lo) = q11EdgeS005G014082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G014082E0.l.hi = N3.frac (590349652521) (2199023255552) := by simp only [q11EdgeS005G014082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (590349652521 : Int) * 2199023255552 = (590349652521 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082E0LogValue.hi) = q11EdgeS005G014082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G014082E0.a.lo = N3.frac (648134319139) (1099511627776) := by simp only [q11EdgeS005G014082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (648134319139 : Int) * 1099511627776 = (648134319139 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G014082E0AtanValue.lo = q11EdgeS005G014082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G014082E0.a.hi = N3.frac (648134319141) (1099511627776) := by simp only [q11EdgeS005G014082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (648134319141 : Int) * 1099511627776 = (648134319141 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G014082E0AtanValue.hi = q11EdgeS005G014082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G014082E0_exact : edge (q11EdgeS005G014082X) q11EdgeS005G014082Y = q11EdgeS005G014082E0 := by
  rw [q11EdgeS005G014082E0U_exact]
  exact q11EdgeS005G014082E0AtU_exact

end Li2Lean.P0.Q11Data
end
