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

def q11EdgeS005G014082E2U : Rat := ((-289788882484077450751 : Rat) / 227664057987200005000)
def q11EdgeS005G014082E2LogArgument : Rat := ((145243047504391977791892241589586830464001 : Rat) / 51830923299199166392004419872000025000000)
def q11EdgeS005G014082E2AtanArgument : Rat := ((-289788882484077450751 : Rat) / 247518587368750000000)
theorem q11EdgeS005G014082E2U_exact : q11EdgeS005G014082X - 2 = q11EdgeS005G014082E2U := by
  have hBridge1 : q11EdgeS005G014082X = N3.frac (165539233490322559249) (227664057987200005000) := by simp only [q11EdgeS005G014082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (227664057987200005000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (227664057987200005000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((165539233490322559249 : Int) * 1 - (2 : Int) * 227664057987200005000) * (227664057987200005000 : Int) = (-289788882484077450751 : Int) * 227664057987200005000 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G014082X - (2 : Rat)) = N3.frac (-289788882484077450751) (227664057987200005000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G014082E2U = N3.frac (-289788882484077450751) (227664057987200005000) := by simp only [q11EdgeS005G014082E2U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (227664057987200005000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (227664057987200005000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-289788882484077450751 : Int) * 227664057987200005000 = (-289788882484077450751 : Int) * 227664057987200005000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G014082X - (2 : Rat)) = q11EdgeS005G014082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G014082E2LogArgument_exact : q11EdgeS005G014082E2U ^ 2 + q11EdgeS005G014082Y ^ 2 = q11EdgeS005G014082E2LogArgument := by
  have hBridge1 : q11EdgeS005G014082E2U = N3.frac (-289788882484077450751) (227664057987200005000) := by simp only [q11EdgeS005G014082E2U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (227664057987200005000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (227664057987200005000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (51830923299199166392004419872000025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-289788882484077450751 : Int) * (-289788882484077450751 : Int) * (51830923299199166392004419872000025000000 : Int) = (83977596411370450743415679089586830464001 : Int) * 227664057987200005000 * 227664057987200005000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G014082E2U * q11EdgeS005G014082E2U) = N3.frac (83977596411370450743415679089586830464001) (51830923299199166392004419872000025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082E2U ^ 2) = (q11EdgeS005G014082E2U * q11EdgeS005G014082E2U) := pow_two q11EdgeS005G014082E2U
  have hBridge8 : (q11EdgeS005G014082E2U ^ 2) = N3.frac (83977596411370450743415679089586830464001) (51830923299199166392004419872000025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((83977596411370450743415679089586830464001 : Int) * 2073236931967966655680176794880001 + (2450618043720861081939062500000000 : Int) * 51830923299199166392004419872000025000000) * (51830923299199166392004419872000025000000 : Int) = (145243047504391977791892241589586830464001 : Int) * 51830923299199166392004419872000025000000 * 2073236931967966655680176794880001 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G014082E2U ^ 2) + (q11EdgeS005G014082Y ^ 2)) = N3.frac (145243047504391977791892241589586830464001) (51830923299199166392004419872000025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G014082E2LogArgument = N3.frac (145243047504391977791892241589586830464001) (51830923299199166392004419872000025000000) := by simp only [q11EdgeS005G014082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (51830923299199166392004419872000025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (51830923299199166392004419872000025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (145243047504391977791892241589586830464001 : Int) * 51830923299199166392004419872000025000000 = (145243047504391977791892241589586830464001 : Int) * 51830923299199166392004419872000025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G014082E2U ^ 2) + (q11EdgeS005G014082Y ^ 2)) = q11EdgeS005G014082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G014082E2AtanArgument_exact : q11EdgeS005G014082E2U / q11EdgeS005G014082Y = q11EdgeS005G014082E2AtanArgument := by
  have hBridge1 : q11EdgeS005G014082E2U = N3.frac (-289788882484077450751) (227664057987200005000) := by simp only [q11EdgeS005G014082E2U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G014082Y = N3.frac (49503717473750000) (45532811597440001) := by simp only [q11EdgeS005G014082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (227664057987200005000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (45532811597440001 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (247518587368750000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (49503717473750000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-289788882484077450751 : Int) * 45532811597440001 * (247518587368750000000 : Int) = (-289788882484077450751 : Int) * 227664057987200005000 * (49503717473750000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G014082E2U / q11EdgeS005G014082Y) = N3.frac (-289788882484077450751) (247518587368750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G014082E2AtanArgument = N3.frac (-289788882484077450751) (247518587368750000000) := by simp only [q11EdgeS005G014082E2AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (247518587368750000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (247518587368750000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-289788882484077450751 : Int) * 247518587368750000000 = (-289788882484077450751 : Int) * 247518587368750000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G014082E2U / q11EdgeS005G014082Y) = q11EdgeS005G014082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G014082E2LogK : Int := 2
def q11EdgeS005G014082E2LogDown : Rat := ((385137890229 : Rat) / 549755813888)
def q11EdgeS005G014082E2LogUp : Rat := ((770275780459 : Rat) / 1099511627776)
def q11EdgeS005G014082E2LogY : Rat := ((-164617923659 : Rat) / 934893704117)
theorem q11EdgeS005G014082E2LogK_exact : logRed q11EdgeS005G014082E2LogArgument = q11EdgeS005G014082E2LogK := by
  have hBridge1 : q11EdgeS005G014082E2LogArgument = N3.frac (145243047504391977791892241589586830464001) (51830923299199166392004419872000025000000) := by simp only [q11EdgeS005G014082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (51830923299199166392004419872000025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (16225971038466506073509082901130415536001 : Int) * 145243047504391977791892241589586830464001 + (-45469178095488266542096371957239218336238 : Int) * 51830923299199166392004419872000025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G014082E2LogArgument.num = (145243047504391977791892241589586830464001 : Int) ∧ q11EdgeS005G014082E2LogArgument.den = (51830923299199166392004419872000025000000 : Nat) := N3.canonical hInt2 (16225971038466506073509082901130415536001) (-45469178095488266542096371957239218336238) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 136 ≤ 145243047504391977791892241589586830464001 := by decide +kernel
  have hInt6 : (145243047504391977791892241589586830464001 : Nat) < 2 ^ (136 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 145243047504391977791892241589586830464001 = 136 := N3.log2 hInt5 hInt6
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
  have hInt21 : (145243047504391977791892241589586830464001 : Int) * 1 * (103661846598398332784008839744000050000000 : Int) = (145243047504391977791892241589586830464001 : Int) * 51830923299199166392004419872000025000000 * (2 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G014082E2LogArgument / pow2z (1 : Int)) = N3.frac (145243047504391977791892241589586830464001) (103661846598398332784008839744000050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (103661846598398332784008839744000050000000 : Int) := by decide +kernel
  have hInt41 : (4 : Int) * 103661846598398332784008839744000050000000 < (145243047504391977791892241589586830464001 : Int) * 3 := by decide +kernel
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS005G014082E2LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (136 : Int) - 135 = 1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G014082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G014082E2LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 145243047504391977791892241589586830464001 : Int) - (Nat.log2 51830923299199166392004419872000025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS005G014082E2LogArgument (1) he hBridge42
theorem q11EdgeS005G014082E2LogDown_exact : rdn (q11EdgeS005G014082E2LogArgument / pow2z q11EdgeS005G014082E2LogK) = q11EdgeS005G014082E2LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G014082E2LogK = pow2z (2 : Int) := by simp only [q11EdgeS005G014082E2LogK]
  have hBridge8 : pow2z q11EdgeS005G014082E2LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G014082E2LogArgument = N3.frac (145243047504391977791892241589586830464001) (51830923299199166392004419872000025000000) := by simp only [q11EdgeS005G014082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (51830923299199166392004419872000025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (207323693196796665568017679488000100000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (145243047504391977791892241589586830464001 : Int) * 1 * (207323693196796665568017679488000100000000 : Int) = (145243047504391977791892241589586830464001 : Int) * 51830923299199166392004419872000025000000 * (4 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G014082E2LogArgument / pow2z q11EdgeS005G014082E2LogK) = N3.frac (145243047504391977791892241589586830464001) (207323693196796665568017679488000100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (207323693196796665568017679488000100000000 : Nat) := by decide +kernel
  have hInt17 : (770275780458 : Int) * 207323693196796665568017679488000100000000 ≤ (145243047504391977791892241589586830464001 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (145243047504391977791892241589586830464001 : Int) * 1099511627776 < ((770275780458 : Int)+1) * 207323693196796665568017679488000100000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G014082E2LogArgument / pow2z q11EdgeS005G014082E2LogK)) = N3.frac (770275780458) 1099511627776 := root129_rdn_cert (770275780458 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G014082E2LogDown = N3.frac (385137890229) (549755813888) := by simp only [q11EdgeS005G014082E2LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (770275780458 : Int) * 549755813888 = (385137890229 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G014082E2LogArgument / pow2z q11EdgeS005G014082E2LogK)) = q11EdgeS005G014082E2LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G014082E2LogUp_exact : rup (q11EdgeS005G014082E2LogArgument / pow2z q11EdgeS005G014082E2LogK) = q11EdgeS005G014082E2LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G014082E2LogK = pow2z (2 : Int) := by simp only [q11EdgeS005G014082E2LogK]
  have hBridge8 : pow2z q11EdgeS005G014082E2LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G014082E2LogArgument = N3.frac (145243047504391977791892241589586830464001) (51830923299199166392004419872000025000000) := by simp only [q11EdgeS005G014082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (51830923299199166392004419872000025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (207323693196796665568017679488000100000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (145243047504391977791892241589586830464001 : Int) * 1 * (207323693196796665568017679488000100000000 : Int) = (145243047504391977791892241589586830464001 : Int) * 51830923299199166392004419872000025000000 * (4 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G014082E2LogArgument / pow2z q11EdgeS005G014082E2LogK) = N3.frac (145243047504391977791892241589586830464001) (207323693196796665568017679488000100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (207323693196796665568017679488000100000000 : Nat) := by decide +kernel
  have hInt17 : ((770275780459 : Int)-1) * 207323693196796665568017679488000100000000 < (145243047504391977791892241589586830464001 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (145243047504391977791892241589586830464001 : Int) * 1099511627776 ≤ (770275780459 : Int) * 207323693196796665568017679488000100000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G014082E2LogArgument / pow2z q11EdgeS005G014082E2LogK)) = N3.frac (770275780459) 1099511627776 := root129_rup_cert (770275780459 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G014082E2LogUp = N3.frac (770275780459) (1099511627776) := by simp only [q11EdgeS005G014082E2LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (770275780459 : Int) * 1099511627776 = (770275780459 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G014082E2LogArgument / pow2z q11EdgeS005G014082E2LogK)) = q11EdgeS005G014082E2LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G014082E2LogY_exact : logCoordinate q11EdgeS005G014082E2LogDown = q11EdgeS005G014082E2LogY := by
  have hBridge1 : q11EdgeS005G014082E2LogDown = N3.frac (385137890229) (549755813888) := by simp only [q11EdgeS005G014082E2LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((385137890229 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-164617923659 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G014082E2LogDown - (1 : Rat)) = N3.frac (-164617923659) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((385137890229 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (934893704117 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G014082E2LogDown + (1 : Rat)) = N3.frac (934893704117) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (934893704117 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (934893704117 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-164617923659 : Int) * 549755813888 * (934893704117 : Int) = (-164617923659 : Int) * 549755813888 * (934893704117 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G014082E2LogDown - (1 : Rat)) / (q11EdgeS005G014082E2LogDown + (1 : Rat))) = N3.frac (-164617923659) (934893704117) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G014082E2LogDown = ((q11EdgeS005G014082E2LogDown - (1 : Rat)) / (q11EdgeS005G014082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G014082E2LogDown = N3.frac (-164617923659) (934893704117) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G014082E2LogY = N3.frac (-164617923659) (934893704117) := by simp only [q11EdgeS005G014082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (934893704117 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (934893704117 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-164617923659 : Int) * 934893704117 = (-164617923659 : Int) * 934893704117 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G014082E2LogDown = q11EdgeS005G014082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G014082E2LogH0 : Rat := ((255139346434349937286376329661833858239301341349455825143804640801286879110332476647505552605263526413440414980878787938836 : Rat) / 252480330493065626760360413061071258011795051809626225531619217005740120810894712238339473202081534646425075092886245087255)
def q11EdgeS005G014082E2LogH1 : Rat := ((98122070056580009101243395073246992762404158038493012148716372469860986687283979601160289718699301 : Rat) / 288870424612764938229822976348642079962249588924760987864839167549791725490829350349456416706161295)
def q11EdgeS005G014082E2LogH2 : Rat := ((67601181207032998507508674385766397501086199718132938426829746032324957856 : Rat) / 330505437999856228316637039756343236247732625178051067819123608228894035655)
def q11EdgeS005G014082E2LogH3 : Rat := ((77498296571108816121288760782141124221785654202815 : Rat) / 529397852242814206782629250862520603016869150527653)
def q11EdgeS005G014082E2LogH4 : Rat := ((9858180165081855337781108 : Rat) / 86528597561762869532219211)
def q11EdgeS005G014082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G014082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G014082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G014082E2LogP1 : Rat := ((27099060789800351948281 : Rat) / 874026237997604742749689)
def q11EdgeS005G014082E2LogP2 : Rat := ((734359095689294874719763369348535192498854961 : Rat) / 763921864708245608632942641937259167412509596721)
def q11EdgeS005G014082E2LogP3 : Rat := ((19900441775627015399549807347288484936185684540083176173897992272041 : Rat) / 667687753535063087508357656073420679288348737733436500644694158038169769)
def q11EdgeS005G014082E2LogP4 : Rat := ((539283281421598946249815037372816365566107198444524430831095359153661101473431296114311521 : Rat) / 583576615379323107534995911815438545378281997827799975484523570807660051496624950200922053951841)
def q11EdgeS005G014082E2LogP5 : Rat := ((14614070426166920606963228805757513610307209774667529213063452750073019575469142251635052578065338319719314445401 : Rat) / 510061273723364902546182652648628804064232427898234799053776195971192163254332751996645400408245524538232474935123727449)
def q11EdgeS005G014082E2LogP6 : Rat := ((396027582865120917526931752965636001748824341576754115955335962993161798829422987652986003971895820628571284943230280678831357350305681 : Rat) / 445806936220699150509687891821994515531427456663033002510985642808939641228483149210689803057917985635610057465018266970881618174475935265513361)
theorem q11EdgeS005G014082E2LogH6_exact : hsum (q11EdgeS005G014082E2LogY ^ 2) 6 0 = q11EdgeS005G014082E2LogH6 := by
  have hBridge1 : q11EdgeS005G014082E2LogY = N3.frac (-164617923659) (934893704117) := by simp only [q11EdgeS005G014082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (934893704117 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (934893704117 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (874026237997604742749689 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-164617923659 : Int) * (-164617923659 : Int) * (874026237997604742749689 : Int) = (27099060789800351948281 : Int) * 934893704117 * 934893704117 := by decide +kernel
  have hBridge6 : (q11EdgeS005G014082E2LogY * q11EdgeS005G014082E2LogY) = N3.frac (27099060789800351948281) (874026237997604742749689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082E2LogY ^ 2) = (q11EdgeS005G014082E2LogY * q11EdgeS005G014082E2LogY) := pow_two q11EdgeS005G014082E2LogY
  have hBridge8 : (q11EdgeS005G014082E2LogY ^ 2) = N3.frac (27099060789800351948281) (874026237997604742749689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G014082E2LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G014082E2LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G014082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G014082E2LogH5_exact : hsum (q11EdgeS005G014082E2LogY ^ 2) 5 1 = q11EdgeS005G014082E2LogH5 := by
  have hBridge1 : q11EdgeS005G014082E2LogY = N3.frac (-164617923659) (934893704117) := by simp only [q11EdgeS005G014082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (934893704117 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (934893704117 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (874026237997604742749689 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-164617923659 : Int) * (-164617923659 : Int) * (874026237997604742749689 : Int) = (27099060789800351948281 : Int) * 934893704117 * 934893704117 := by decide +kernel
  have hBridge6 : (q11EdgeS005G014082E2LogY * q11EdgeS005G014082E2LogY) = N3.frac (27099060789800351948281) (874026237997604742749689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082E2LogY ^ 2) = (q11EdgeS005G014082E2LogY * q11EdgeS005G014082E2LogY) := pow_two q11EdgeS005G014082E2LogY
  have hBridge8 : (q11EdgeS005G014082E2LogY ^ 2) = N3.frac (27099060789800351948281) (874026237997604742749689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G014082E2LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G014082E2LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G014082E2LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G014082E2LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (874026237997604742749689 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (27099060789800351948281 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 874026237997604742749689 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G014082E2LogY ^ 2) * q11EdgeS005G014082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G014082E2LogY ^ 2) * q11EdgeS005G014082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G014082E2LogY ^ 2) * q11EdgeS005G014082E2LogH6)) = q11EdgeS005G014082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G014082E2LogY ^ 2) 5 0 q11EdgeS005G014082E2LogH6 q11EdgeS005G014082E2LogH5 q11EdgeS005G014082E2LogH6_exact hBridge32
theorem q11EdgeS005G014082E2LogH4_exact : hsum (q11EdgeS005G014082E2LogY ^ 2) 4 2 = q11EdgeS005G014082E2LogH4 := by
  have hBridge1 : q11EdgeS005G014082E2LogY = N3.frac (-164617923659) (934893704117) := by simp only [q11EdgeS005G014082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (934893704117 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (934893704117 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (874026237997604742749689 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-164617923659 : Int) * (-164617923659 : Int) * (874026237997604742749689 : Int) = (27099060789800351948281 : Int) * 934893704117 * 934893704117 := by decide +kernel
  have hBridge6 : (q11EdgeS005G014082E2LogY * q11EdgeS005G014082E2LogY) = N3.frac (27099060789800351948281) (874026237997604742749689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082E2LogY ^ 2) = (q11EdgeS005G014082E2LogY * q11EdgeS005G014082E2LogY) := pow_two q11EdgeS005G014082E2LogY
  have hBridge8 : (q11EdgeS005G014082E2LogY ^ 2) = N3.frac (27099060789800351948281) (874026237997604742749689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G014082E2LogH4 = N3.frac (9858180165081855337781108) (86528597561762869532219211) := by simp only [q11EdgeS005G014082E2LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G014082E2LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G014082E2LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (874026237997604742749689 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (9614288617973652170246579 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (27099060789800351948281 : Int) * (1 : Int) * (9614288617973652170246579 : Int) = (27099060789800351948281 : Int) * 874026237997604742749689 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G014082E2LogY ^ 2) * q11EdgeS005G014082E2LogH5) = N3.frac (27099060789800351948281) (9614288617973652170246579) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (9614288617973652170246579 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (86528597561762869532219211 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 9614288617973652170246579 + (27099060789800351948281 : Int) * 9) * (86528597561762869532219211 : Int) = (9858180165081855337781108 : Int) * 9 * 9614288617973652170246579 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G014082E2LogY ^ 2) * q11EdgeS005G014082E2LogH5)) = N3.frac (9858180165081855337781108) (86528597561762869532219211) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (86528597561762869532219211 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (86528597561762869532219211 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (9858180165081855337781108 : Int) * 86528597561762869532219211 = (9858180165081855337781108 : Int) * 86528597561762869532219211 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G014082E2LogY ^ 2) * q11EdgeS005G014082E2LogH5)) = q11EdgeS005G014082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G014082E2LogY ^ 2) 4 1 q11EdgeS005G014082E2LogH5 q11EdgeS005G014082E2LogH4 q11EdgeS005G014082E2LogH5_exact hBridge32
theorem q11EdgeS005G014082E2LogH3_exact : hsum (q11EdgeS005G014082E2LogY ^ 2) 3 3 = q11EdgeS005G014082E2LogH3 := by
  have hBridge1 : q11EdgeS005G014082E2LogY = N3.frac (-164617923659) (934893704117) := by simp only [q11EdgeS005G014082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (934893704117 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (934893704117 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (874026237997604742749689 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-164617923659 : Int) * (-164617923659 : Int) * (874026237997604742749689 : Int) = (27099060789800351948281 : Int) * 934893704117 * 934893704117 := by decide +kernel
  have hBridge6 : (q11EdgeS005G014082E2LogY * q11EdgeS005G014082E2LogY) = N3.frac (27099060789800351948281) (874026237997604742749689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082E2LogY ^ 2) = (q11EdgeS005G014082E2LogY * q11EdgeS005G014082E2LogY) := pow_two q11EdgeS005G014082E2LogY
  have hBridge8 : (q11EdgeS005G014082E2LogY ^ 2) = N3.frac (27099060789800351948281) (874026237997604742749689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G014082E2LogH3 = N3.frac (77498296571108816121288760782141124221785654202815) (529397852242814206782629250862520603016869150527653) := by simp only [q11EdgeS005G014082E2LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G014082E2LogH4 = N3.frac (9858180165081855337781108) (86528597561762869532219211) := by simp only [q11EdgeS005G014082E2LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (874026237997604742749689 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (86528597561762869532219211 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (75628264606116315254661321551788657573838450075379 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (27099060789800351948281 : Int) * (9858180165081855337781108 : Int) * (75628264606116315254661321551788657573838450075379 : Int) = (267147423570357266661062747193209521135314875348 : Int) * 874026237997604742749689 * 86528597561762869532219211 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G014082E2LogY ^ 2) * q11EdgeS005G014082E2LogH4) = N3.frac (267147423570357266661062747193209521135314875348) (75628264606116315254661321551788657573838450075379) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (75628264606116315254661321551788657573838450075379 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (529397852242814206782629250862520603016869150527653 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 75628264606116315254661321551788657573838450075379 + (267147423570357266661062747193209521135314875348 : Int) * 7) * (529397852242814206782629250862520603016869150527653 : Int) = (77498296571108816121288760782141124221785654202815 : Int) * 7 * 75628264606116315254661321551788657573838450075379 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G014082E2LogY ^ 2) * q11EdgeS005G014082E2LogH4)) = N3.frac (77498296571108816121288760782141124221785654202815) (529397852242814206782629250862520603016869150527653) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (529397852242814206782629250862520603016869150527653 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (529397852242814206782629250862520603016869150527653 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (77498296571108816121288760782141124221785654202815 : Int) * 529397852242814206782629250862520603016869150527653 = (77498296571108816121288760782141124221785654202815 : Int) * 529397852242814206782629250862520603016869150527653 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G014082E2LogY ^ 2) * q11EdgeS005G014082E2LogH4)) = q11EdgeS005G014082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G014082E2LogY ^ 2) 3 2 q11EdgeS005G014082E2LogH4 q11EdgeS005G014082E2LogH3 q11EdgeS005G014082E2LogH4_exact hBridge32
theorem q11EdgeS005G014082E2LogH2_exact : hsum (q11EdgeS005G014082E2LogY ^ 2) 2 4 = q11EdgeS005G014082E2LogH2 := by
  have hBridge1 : q11EdgeS005G014082E2LogY = N3.frac (-164617923659) (934893704117) := by simp only [q11EdgeS005G014082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (934893704117 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (934893704117 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (874026237997604742749689 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-164617923659 : Int) * (-164617923659 : Int) * (874026237997604742749689 : Int) = (27099060789800351948281 : Int) * 934893704117 * 934893704117 := by decide +kernel
  have hBridge6 : (q11EdgeS005G014082E2LogY * q11EdgeS005G014082E2LogY) = N3.frac (27099060789800351948281) (874026237997604742749689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082E2LogY ^ 2) = (q11EdgeS005G014082E2LogY * q11EdgeS005G014082E2LogY) := pow_two q11EdgeS005G014082E2LogY
  have hBridge8 : (q11EdgeS005G014082E2LogY ^ 2) = N3.frac (27099060789800351948281) (874026237997604742749689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G014082E2LogH2 = N3.frac (67601181207032998507508674385766397501086199718132938426829746032324957856) (330505437999856228316637039756343236247732625178051067819123608228894035655) := by simp only [q11EdgeS005G014082E2LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G014082E2LogH3 = N3.frac (77498296571108816121288760782141124221785654202815) (529397852242814206782629250862520603016869150527653) := by simp only [q11EdgeS005G014082E2LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (874026237997604742749689 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (529397852242814206782629250862520603016869150527653 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (66101087599971245663327407951268647249546525035610213563824721645778807131 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (27099060789800351948281 : Int) * (77498296571108816121288760782141124221785654202815 : Int) * (66101087599971245663327407951268647249546525035610213563824721645778807131 : Int) = (300018721412350568836253286899550050307934936504544972601004877309230145 : Int) * 874026237997604742749689 * 529397852242814206782629250862520603016869150527653 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G014082E2LogY ^ 2) * q11EdgeS005G014082E2LogH3) = N3.frac (300018721412350568836253286899550050307934936504544972601004877309230145) (66101087599971245663327407951268647249546525035610213563824721645778807131) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (66101087599971245663327407951268647249546525035610213563824721645778807131 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (330505437999856228316637039756343236247732625178051067819123608228894035655 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 66101087599971245663327407951268647249546525035610213563824721645778807131 + (300018721412350568836253286899550050307934936504544972601004877309230145 : Int) * 5) * (330505437999856228316637039756343236247732625178051067819123608228894035655 : Int) = (67601181207032998507508674385766397501086199718132938426829746032324957856 : Int) * 5 * 66101087599971245663327407951268647249546525035610213563824721645778807131 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G014082E2LogY ^ 2) * q11EdgeS005G014082E2LogH3)) = N3.frac (67601181207032998507508674385766397501086199718132938426829746032324957856) (330505437999856228316637039756343236247732625178051067819123608228894035655) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (330505437999856228316637039756343236247732625178051067819123608228894035655 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (330505437999856228316637039756343236247732625178051067819123608228894035655 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (67601181207032998507508674385766397501086199718132938426829746032324957856 : Int) * 330505437999856228316637039756343236247732625178051067819123608228894035655 = (67601181207032998507508674385766397501086199718132938426829746032324957856 : Int) * 330505437999856228316637039756343236247732625178051067819123608228894035655 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G014082E2LogY ^ 2) * q11EdgeS005G014082E2LogH3)) = q11EdgeS005G014082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G014082E2LogY ^ 2) 2 3 q11EdgeS005G014082E2LogH3 q11EdgeS005G014082E2LogH2 q11EdgeS005G014082E2LogH3_exact hBridge32
theorem q11EdgeS005G014082E2LogH1_exact : hsum (q11EdgeS005G014082E2LogY ^ 2) 1 5 = q11EdgeS005G014082E2LogH1 := by
  have hBridge1 : q11EdgeS005G014082E2LogY = N3.frac (-164617923659) (934893704117) := by simp only [q11EdgeS005G014082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (934893704117 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (934893704117 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (874026237997604742749689 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-164617923659 : Int) * (-164617923659 : Int) * (874026237997604742749689 : Int) = (27099060789800351948281 : Int) * 934893704117 * 934893704117 := by decide +kernel
  have hBridge6 : (q11EdgeS005G014082E2LogY * q11EdgeS005G014082E2LogY) = N3.frac (27099060789800351948281) (874026237997604742749689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082E2LogY ^ 2) = (q11EdgeS005G014082E2LogY * q11EdgeS005G014082E2LogY) := pow_two q11EdgeS005G014082E2LogY
  have hBridge8 : (q11EdgeS005G014082E2LogY ^ 2) = N3.frac (27099060789800351948281) (874026237997604742749689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G014082E2LogH1 = N3.frac (98122070056580009101243395073246992762404158038493012148716372469860986687283979601160289718699301) (288870424612764938229822976348642079962249588924760987864839167549791725490829350349456416706161295) := by simp only [q11EdgeS005G014082E2LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G014082E2LogH2 = N3.frac (67601181207032998507508674385766397501086199718132938426829746032324957856) (330505437999856228316637039756343236247732625178051067819123608228894035655) := by simp only [q11EdgeS005G014082E2LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (874026237997604742749689 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (330505437999856228316637039756343236247732625178051067819123608228894035655 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (288870424612764938229822976348642079962249588924760987864839167549791725490829350349456416706161295 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (27099060789800351948281 : Int) * (67601181207032998507508674385766397501086199718132938426829746032324957856 : Int) * (288870424612764938229822976348642079962249588924760987864839167549791725490829350349456416706161295 : Int) = (1831928518991696357969069623699632774987628396906016193769983286597078190340862818008150816645536 : Int) * 874026237997604742749689 * 330505437999856228316637039756343236247732625178051067819123608228894035655 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G014082E2LogY ^ 2) * q11EdgeS005G014082E2LogH2) = N3.frac (1831928518991696357969069623699632774987628396906016193769983286597078190340862818008150816645536) (288870424612764938229822976348642079962249588924760987864839167549791725490829350349456416706161295) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (288870424612764938229822976348642079962249588924760987864839167549791725490829350349456416706161295 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (288870424612764938229822976348642079962249588924760987864839167549791725490829350349456416706161295 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 288870424612764938229822976348642079962249588924760987864839167549791725490829350349456416706161295 + (1831928518991696357969069623699632774987628396906016193769983286597078190340862818008150816645536 : Int) * 3) * (288870424612764938229822976348642079962249588924760987864839167549791725490829350349456416706161295 : Int) = (98122070056580009101243395073246992762404158038493012148716372469860986687283979601160289718699301 : Int) * 3 * 288870424612764938229822976348642079962249588924760987864839167549791725490829350349456416706161295 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G014082E2LogY ^ 2) * q11EdgeS005G014082E2LogH2)) = N3.frac (98122070056580009101243395073246992762404158038493012148716372469860986687283979601160289718699301) (288870424612764938229822976348642079962249588924760987864839167549791725490829350349456416706161295) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (288870424612764938229822976348642079962249588924760987864839167549791725490829350349456416706161295 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (288870424612764938229822976348642079962249588924760987864839167549791725490829350349456416706161295 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (98122070056580009101243395073246992762404158038493012148716372469860986687283979601160289718699301 : Int) * 288870424612764938229822976348642079962249588924760987864839167549791725490829350349456416706161295 = (98122070056580009101243395073246992762404158038493012148716372469860986687283979601160289718699301 : Int) * 288870424612764938229822976348642079962249588924760987864839167549791725490829350349456416706161295 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G014082E2LogY ^ 2) * q11EdgeS005G014082E2LogH2)) = q11EdgeS005G014082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G014082E2LogY ^ 2) 1 4 q11EdgeS005G014082E2LogH2 q11EdgeS005G014082E2LogH1 q11EdgeS005G014082E2LogH2_exact hBridge32
theorem q11EdgeS005G014082E2LogH0_exact : hsum (q11EdgeS005G014082E2LogY ^ 2) 0 6 = q11EdgeS005G014082E2LogH0 := by
  have hBridge1 : q11EdgeS005G014082E2LogY = N3.frac (-164617923659) (934893704117) := by simp only [q11EdgeS005G014082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (934893704117 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (934893704117 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (874026237997604742749689 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-164617923659 : Int) * (-164617923659 : Int) * (874026237997604742749689 : Int) = (27099060789800351948281 : Int) * 934893704117 * 934893704117 := by decide +kernel
  have hBridge6 : (q11EdgeS005G014082E2LogY * q11EdgeS005G014082E2LogY) = N3.frac (27099060789800351948281) (874026237997604742749689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082E2LogY ^ 2) = (q11EdgeS005G014082E2LogY * q11EdgeS005G014082E2LogY) := pow_two q11EdgeS005G014082E2LogY
  have hBridge8 : (q11EdgeS005G014082E2LogY ^ 2) = N3.frac (27099060789800351948281) (874026237997604742749689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G014082E2LogH0 = N3.frac (255139346434349937286376329661833858239301341349455825143804640801286879110332476647505552605263526413440414980878787938836) (252480330493065626760360413061071258011795051809626225531619217005740120810894712238339473202081534646425075092886245087255) := by simp only [q11EdgeS005G014082E2LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G014082E2LogH1 = N3.frac (98122070056580009101243395073246992762404158038493012148716372469860986687283979601160289718699301) (288870424612764938229822976348642079962249588924760987864839167549791725490829350349456416706161295) := by simp only [q11EdgeS005G014082E2LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (874026237997604742749689 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (288870424612764938229822976348642079962249588924760987864839167549791725490829350349456416706161295 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (252480330493065626760360413061071258011795051809626225531619217005740120810894712238339473202081534646425075092886245087255 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (27099060789800351948281 : Int) * (98122070056580009101243395073246992762404158038493012148716372469860986687283979601160289718699301 : Int) * (252480330493065626760360413061071258011795051809626225531619217005740120810894712238339473202081534646425075092886245087255 : Int) = (2659015941284310526015916600762600227506289539829599612185423795546758299437764409166079403181991767015339887992542851581 : Int) * 874026237997604742749689 * 288870424612764938229822976348642079962249588924760987864839167549791725490829350349456416706161295 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G014082E2LogY ^ 2) * q11EdgeS005G014082E2LogH1) = N3.frac (2659015941284310526015916600762600227506289539829599612185423795546758299437764409166079403181991767015339887992542851581) (252480330493065626760360413061071258011795051809626225531619217005740120810894712238339473202081534646425075092886245087255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (252480330493065626760360413061071258011795051809626225531619217005740120810894712238339473202081534646425075092886245087255 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (252480330493065626760360413061071258011795051809626225531619217005740120810894712238339473202081534646425075092886245087255 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 252480330493065626760360413061071258011795051809626225531619217005740120810894712238339473202081534646425075092886245087255 + (2659015941284310526015916600762600227506289539829599612185423795546758299437764409166079403181991767015339887992542851581 : Int) * 1) * (252480330493065626760360413061071258011795051809626225531619217005740120810894712238339473202081534646425075092886245087255 : Int) = (255139346434349937286376329661833858239301341349455825143804640801286879110332476647505552605263526413440414980878787938836 : Int) * 1 * 252480330493065626760360413061071258011795051809626225531619217005740120810894712238339473202081534646425075092886245087255 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G014082E2LogY ^ 2) * q11EdgeS005G014082E2LogH1)) = N3.frac (255139346434349937286376329661833858239301341349455825143804640801286879110332476647505552605263526413440414980878787938836) (252480330493065626760360413061071258011795051809626225531619217005740120810894712238339473202081534646425075092886245087255) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (252480330493065626760360413061071258011795051809626225531619217005740120810894712238339473202081534646425075092886245087255 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (252480330493065626760360413061071258011795051809626225531619217005740120810894712238339473202081534646425075092886245087255 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (255139346434349937286376329661833858239301341349455825143804640801286879110332476647505552605263526413440414980878787938836 : Int) * 252480330493065626760360413061071258011795051809626225531619217005740120810894712238339473202081534646425075092886245087255 = (255139346434349937286376329661833858239301341349455825143804640801286879110332476647505552605263526413440414980878787938836 : Int) * 252480330493065626760360413061071258011795051809626225531619217005740120810894712238339473202081534646425075092886245087255 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G014082E2LogY ^ 2) * q11EdgeS005G014082E2LogH1)) = q11EdgeS005G014082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G014082E2LogY ^ 2) 0 5 q11EdgeS005G014082E2LogH1 q11EdgeS005G014082E2LogH0 q11EdgeS005G014082E2LogH1_exact hBridge32
theorem q11EdgeS005G014082E2LogP0_exact : (q11EdgeS005G014082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G014082E2LogP0 := by
  have hBridge1 : q11EdgeS005G014082E2LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G014082E2LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G014082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G014082E2LogP1_exact : (q11EdgeS005G014082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G014082E2LogP1 := by
  have hBridge1 : q11EdgeS005G014082E2LogP1 = N3.frac (27099060789800351948281) (874026237997604742749689) := by simp only [q11EdgeS005G014082E2LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G014082E2LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G014082E2LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G014082E2LogY = N3.frac (-164617923659) (934893704117) := by simp only [q11EdgeS005G014082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (934893704117 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (934893704117 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (874026237997604742749689 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-164617923659 : Int) * (-164617923659 : Int) * (874026237997604742749689 : Int) = (27099060789800351948281 : Int) * 934893704117 * 934893704117 := by decide +kernel
  have hBridge8 : (q11EdgeS005G014082E2LogY * q11EdgeS005G014082E2LogY) = N3.frac (27099060789800351948281) (874026237997604742749689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G014082E2LogY ^ 2) = (q11EdgeS005G014082E2LogY * q11EdgeS005G014082E2LogY) := pow_two q11EdgeS005G014082E2LogY
  have hBridge10 : (q11EdgeS005G014082E2LogY ^ 2) = N3.frac (27099060789800351948281) (874026237997604742749689) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (874026237997604742749689 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (874026237997604742749689 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (27099060789800351948281 : Int) * (874026237997604742749689 : Int) = (27099060789800351948281 : Int) * 1 * 874026237997604742749689 := by decide +kernel
  have hBridge15 : (q11EdgeS005G014082E2LogP0 * (q11EdgeS005G014082E2LogY ^ 2)) = N3.frac (27099060789800351948281) (874026237997604742749689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (874026237997604742749689 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (874026237997604742749689 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (27099060789800351948281 : Int) * 874026237997604742749689 = (27099060789800351948281 : Int) * 874026237997604742749689 := by decide +kernel
  have hBridge19 : (q11EdgeS005G014082E2LogP0 * (q11EdgeS005G014082E2LogY ^ 2)) = q11EdgeS005G014082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G014082E2LogY ^ 2) 0 q11EdgeS005G014082E2LogP0 q11EdgeS005G014082E2LogP1 q11EdgeS005G014082E2LogP0_exact hBridge19
theorem q11EdgeS005G014082E2LogP2_exact : (q11EdgeS005G014082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G014082E2LogP2 := by
  have hBridge1 : q11EdgeS005G014082E2LogP2 = N3.frac (734359095689294874719763369348535192498854961) (763921864708245608632942641937259167412509596721) := by simp only [q11EdgeS005G014082E2LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G014082E2LogP1 = N3.frac (27099060789800351948281) (874026237997604742749689) := by simp only [q11EdgeS005G014082E2LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G014082E2LogY = N3.frac (-164617923659) (934893704117) := by simp only [q11EdgeS005G014082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (934893704117 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (934893704117 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (874026237997604742749689 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-164617923659 : Int) * (-164617923659 : Int) * (874026237997604742749689 : Int) = (27099060789800351948281 : Int) * 934893704117 * 934893704117 := by decide +kernel
  have hBridge8 : (q11EdgeS005G014082E2LogY * q11EdgeS005G014082E2LogY) = N3.frac (27099060789800351948281) (874026237997604742749689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G014082E2LogY ^ 2) = (q11EdgeS005G014082E2LogY * q11EdgeS005G014082E2LogY) := pow_two q11EdgeS005G014082E2LogY
  have hBridge10 : (q11EdgeS005G014082E2LogY ^ 2) = N3.frac (27099060789800351948281) (874026237997604742749689) := hBridge9.trans hBridge8
  have hInt11 : (874026237997604742749689 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (874026237997604742749689 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (763921864708245608632942641937259167412509596721 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (27099060789800351948281 : Int) * (27099060789800351948281 : Int) * (763921864708245608632942641937259167412509596721 : Int) = (734359095689294874719763369348535192498854961 : Int) * 874026237997604742749689 * 874026237997604742749689 := by decide +kernel
  have hBridge15 : (q11EdgeS005G014082E2LogP1 * (q11EdgeS005G014082E2LogY ^ 2)) = N3.frac (734359095689294874719763369348535192498854961) (763921864708245608632942641937259167412509596721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (763921864708245608632942641937259167412509596721 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (763921864708245608632942641937259167412509596721 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (734359095689294874719763369348535192498854961 : Int) * 763921864708245608632942641937259167412509596721 = (734359095689294874719763369348535192498854961 : Int) * 763921864708245608632942641937259167412509596721 := by decide +kernel
  have hBridge19 : (q11EdgeS005G014082E2LogP1 * (q11EdgeS005G014082E2LogY ^ 2)) = q11EdgeS005G014082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G014082E2LogY ^ 2) 1 q11EdgeS005G014082E2LogP1 q11EdgeS005G014082E2LogP2 q11EdgeS005G014082E2LogP1_exact hBridge19
theorem q11EdgeS005G014082E2LogP3_exact : (q11EdgeS005G014082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G014082E2LogP3 := by
  have hBridge1 : q11EdgeS005G014082E2LogP3 = N3.frac (19900441775627015399549807347288484936185684540083176173897992272041) (667687753535063087508357656073420679288348737733436500644694158038169769) := by simp only [q11EdgeS005G014082E2LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G014082E2LogP2 = N3.frac (734359095689294874719763369348535192498854961) (763921864708245608632942641937259167412509596721) := by simp only [q11EdgeS005G014082E2LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G014082E2LogY = N3.frac (-164617923659) (934893704117) := by simp only [q11EdgeS005G014082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (934893704117 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (934893704117 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (874026237997604742749689 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-164617923659 : Int) * (-164617923659 : Int) * (874026237997604742749689 : Int) = (27099060789800351948281 : Int) * 934893704117 * 934893704117 := by decide +kernel
  have hBridge8 : (q11EdgeS005G014082E2LogY * q11EdgeS005G014082E2LogY) = N3.frac (27099060789800351948281) (874026237997604742749689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G014082E2LogY ^ 2) = (q11EdgeS005G014082E2LogY * q11EdgeS005G014082E2LogY) := pow_two q11EdgeS005G014082E2LogY
  have hBridge10 : (q11EdgeS005G014082E2LogY ^ 2) = N3.frac (27099060789800351948281) (874026237997604742749689) := hBridge9.trans hBridge8
  have hInt11 : (763921864708245608632942641937259167412509596721 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (874026237997604742749689 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (667687753535063087508357656073420679288348737733436500644694158038169769 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (734359095689294874719763369348535192498854961 : Int) * (27099060789800351948281 : Int) * (667687753535063087508357656073420679288348737733436500644694158038169769 : Int) = (19900441775627015399549807347288484936185684540083176173897992272041 : Int) * 763921864708245608632942641937259167412509596721 * 874026237997604742749689 := by decide +kernel
  have hBridge15 : (q11EdgeS005G014082E2LogP2 * (q11EdgeS005G014082E2LogY ^ 2)) = N3.frac (19900441775627015399549807347288484936185684540083176173897992272041) (667687753535063087508357656073420679288348737733436500644694158038169769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (667687753535063087508357656073420679288348737733436500644694158038169769 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (667687753535063087508357656073420679288348737733436500644694158038169769 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (19900441775627015399549807347288484936185684540083176173897992272041 : Int) * 667687753535063087508357656073420679288348737733436500644694158038169769 = (19900441775627015399549807347288484936185684540083176173897992272041 : Int) * 667687753535063087508357656073420679288348737733436500644694158038169769 := by decide +kernel
  have hBridge19 : (q11EdgeS005G014082E2LogP2 * (q11EdgeS005G014082E2LogY ^ 2)) = q11EdgeS005G014082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G014082E2LogY ^ 2) 2 q11EdgeS005G014082E2LogP2 q11EdgeS005G014082E2LogP3 q11EdgeS005G014082E2LogP2_exact hBridge19
theorem q11EdgeS005G014082E2LogP4_exact : (q11EdgeS005G014082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G014082E2LogP4 := by
  have hBridge1 : q11EdgeS005G014082E2LogP4 = N3.frac (539283281421598946249815037372816365566107198444524430831095359153661101473431296114311521) (583576615379323107534995911815438545378281997827799975484523570807660051496624950200922053951841) := by simp only [q11EdgeS005G014082E2LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G014082E2LogP3 = N3.frac (19900441775627015399549807347288484936185684540083176173897992272041) (667687753535063087508357656073420679288348737733436500644694158038169769) := by simp only [q11EdgeS005G014082E2LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G014082E2LogY = N3.frac (-164617923659) (934893704117) := by simp only [q11EdgeS005G014082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (934893704117 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (934893704117 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (874026237997604742749689 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-164617923659 : Int) * (-164617923659 : Int) * (874026237997604742749689 : Int) = (27099060789800351948281 : Int) * 934893704117 * 934893704117 := by decide +kernel
  have hBridge8 : (q11EdgeS005G014082E2LogY * q11EdgeS005G014082E2LogY) = N3.frac (27099060789800351948281) (874026237997604742749689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G014082E2LogY ^ 2) = (q11EdgeS005G014082E2LogY * q11EdgeS005G014082E2LogY) := pow_two q11EdgeS005G014082E2LogY
  have hBridge10 : (q11EdgeS005G014082E2LogY ^ 2) = N3.frac (27099060789800351948281) (874026237997604742749689) := hBridge9.trans hBridge8
  have hInt11 : (667687753535063087508357656073420679288348737733436500644694158038169769 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (874026237997604742749689 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (583576615379323107534995911815438545378281997827799975484523570807660051496624950200922053951841 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (19900441775627015399549807347288484936185684540083176173897992272041 : Int) * (27099060789800351948281 : Int) * (583576615379323107534995911815438545378281997827799975484523570807660051496624950200922053951841 : Int) = (539283281421598946249815037372816365566107198444524430831095359153661101473431296114311521 : Int) * 667687753535063087508357656073420679288348737733436500644694158038169769 * 874026237997604742749689 := by decide +kernel
  have hBridge15 : (q11EdgeS005G014082E2LogP3 * (q11EdgeS005G014082E2LogY ^ 2)) = N3.frac (539283281421598946249815037372816365566107198444524430831095359153661101473431296114311521) (583576615379323107534995911815438545378281997827799975484523570807660051496624950200922053951841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (583576615379323107534995911815438545378281997827799975484523570807660051496624950200922053951841 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (583576615379323107534995911815438545378281997827799975484523570807660051496624950200922053951841 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (539283281421598946249815037372816365566107198444524430831095359153661101473431296114311521 : Int) * 583576615379323107534995911815438545378281997827799975484523570807660051496624950200922053951841 = (539283281421598946249815037372816365566107198444524430831095359153661101473431296114311521 : Int) * 583576615379323107534995911815438545378281997827799975484523570807660051496624950200922053951841 := by decide +kernel
  have hBridge19 : (q11EdgeS005G014082E2LogP3 * (q11EdgeS005G014082E2LogY ^ 2)) = q11EdgeS005G014082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G014082E2LogY ^ 2) 3 q11EdgeS005G014082E2LogP3 q11EdgeS005G014082E2LogP4 q11EdgeS005G014082E2LogP3_exact hBridge19
theorem q11EdgeS005G014082E2LogP5_exact : (q11EdgeS005G014082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G014082E2LogP5 := by
  have hBridge1 : q11EdgeS005G014082E2LogP5 = N3.frac (14614070426166920606963228805757513610307209774667529213063452750073019575469142251635052578065338319719314445401) (510061273723364902546182652648628804064232427898234799053776195971192163254332751996645400408245524538232474935123727449) := by simp only [q11EdgeS005G014082E2LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G014082E2LogP4 = N3.frac (539283281421598946249815037372816365566107198444524430831095359153661101473431296114311521) (583576615379323107534995911815438545378281997827799975484523570807660051496624950200922053951841) := by simp only [q11EdgeS005G014082E2LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G014082E2LogY = N3.frac (-164617923659) (934893704117) := by simp only [q11EdgeS005G014082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (934893704117 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (934893704117 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (874026237997604742749689 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-164617923659 : Int) * (-164617923659 : Int) * (874026237997604742749689 : Int) = (27099060789800351948281 : Int) * 934893704117 * 934893704117 := by decide +kernel
  have hBridge8 : (q11EdgeS005G014082E2LogY * q11EdgeS005G014082E2LogY) = N3.frac (27099060789800351948281) (874026237997604742749689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G014082E2LogY ^ 2) = (q11EdgeS005G014082E2LogY * q11EdgeS005G014082E2LogY) := pow_two q11EdgeS005G014082E2LogY
  have hBridge10 : (q11EdgeS005G014082E2LogY ^ 2) = N3.frac (27099060789800351948281) (874026237997604742749689) := hBridge9.trans hBridge8
  have hInt11 : (583576615379323107534995911815438545378281997827799975484523570807660051496624950200922053951841 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (874026237997604742749689 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (510061273723364902546182652648628804064232427898234799053776195971192163254332751996645400408245524538232474935123727449 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (539283281421598946249815037372816365566107198444524430831095359153661101473431296114311521 : Int) * (27099060789800351948281 : Int) * (510061273723364902546182652648628804064232427898234799053776195971192163254332751996645400408245524538232474935123727449 : Int) = (14614070426166920606963228805757513610307209774667529213063452750073019575469142251635052578065338319719314445401 : Int) * 583576615379323107534995911815438545378281997827799975484523570807660051496624950200922053951841 * 874026237997604742749689 := by decide +kernel
  have hBridge15 : (q11EdgeS005G014082E2LogP4 * (q11EdgeS005G014082E2LogY ^ 2)) = N3.frac (14614070426166920606963228805757513610307209774667529213063452750073019575469142251635052578065338319719314445401) (510061273723364902546182652648628804064232427898234799053776195971192163254332751996645400408245524538232474935123727449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (510061273723364902546182652648628804064232427898234799053776195971192163254332751996645400408245524538232474935123727449 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (510061273723364902546182652648628804064232427898234799053776195971192163254332751996645400408245524538232474935123727449 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (14614070426166920606963228805757513610307209774667529213063452750073019575469142251635052578065338319719314445401 : Int) * 510061273723364902546182652648628804064232427898234799053776195971192163254332751996645400408245524538232474935123727449 = (14614070426166920606963228805757513610307209774667529213063452750073019575469142251635052578065338319719314445401 : Int) * 510061273723364902546182652648628804064232427898234799053776195971192163254332751996645400408245524538232474935123727449 := by decide +kernel
  have hBridge19 : (q11EdgeS005G014082E2LogP4 * (q11EdgeS005G014082E2LogY ^ 2)) = q11EdgeS005G014082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G014082E2LogY ^ 2) 4 q11EdgeS005G014082E2LogP4 q11EdgeS005G014082E2LogP5 q11EdgeS005G014082E2LogP4_exact hBridge19
theorem q11EdgeS005G014082E2LogP6_exact : (q11EdgeS005G014082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G014082E2LogP6 := by
  have hBridge1 : q11EdgeS005G014082E2LogP6 = N3.frac (396027582865120917526931752965636001748824341576754115955335962993161798829422987652986003971895820628571284943230280678831357350305681) (445806936220699150509687891821994515531427456663033002510985642808939641228483149210689803057917985635610057465018266970881618174475935265513361) := by simp only [q11EdgeS005G014082E2LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G014082E2LogP5 = N3.frac (14614070426166920606963228805757513610307209774667529213063452750073019575469142251635052578065338319719314445401) (510061273723364902546182652648628804064232427898234799053776195971192163254332751996645400408245524538232474935123727449) := by simp only [q11EdgeS005G014082E2LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G014082E2LogY = N3.frac (-164617923659) (934893704117) := by simp only [q11EdgeS005G014082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (934893704117 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (934893704117 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (874026237997604742749689 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-164617923659 : Int) * (-164617923659 : Int) * (874026237997604742749689 : Int) = (27099060789800351948281 : Int) * 934893704117 * 934893704117 := by decide +kernel
  have hBridge8 : (q11EdgeS005G014082E2LogY * q11EdgeS005G014082E2LogY) = N3.frac (27099060789800351948281) (874026237997604742749689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G014082E2LogY ^ 2) = (q11EdgeS005G014082E2LogY * q11EdgeS005G014082E2LogY) := pow_two q11EdgeS005G014082E2LogY
  have hBridge10 : (q11EdgeS005G014082E2LogY ^ 2) = N3.frac (27099060789800351948281) (874026237997604742749689) := hBridge9.trans hBridge8
  have hInt11 : (510061273723364902546182652648628804064232427898234799053776195971192163254332751996645400408245524538232474935123727449 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (874026237997604742749689 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (445806936220699150509687891821994515531427456663033002510985642808939641228483149210689803057917985635610057465018266970881618174475935265513361 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (14614070426166920606963228805757513610307209774667529213063452750073019575469142251635052578065338319719314445401 : Int) * (27099060789800351948281 : Int) * (445806936220699150509687891821994515531427456663033002510985642808939641228483149210689803057917985635610057465018266970881618174475935265513361 : Int) = (396027582865120917526931752965636001748824341576754115955335962993161798829422987652986003971895820628571284943230280678831357350305681 : Int) * 510061273723364902546182652648628804064232427898234799053776195971192163254332751996645400408245524538232474935123727449 * 874026237997604742749689 := by decide +kernel
  have hBridge15 : (q11EdgeS005G014082E2LogP5 * (q11EdgeS005G014082E2LogY ^ 2)) = N3.frac (396027582865120917526931752965636001748824341576754115955335962993161798829422987652986003971895820628571284943230280678831357350305681) (445806936220699150509687891821994515531427456663033002510985642808939641228483149210689803057917985635610057465018266970881618174475935265513361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (445806936220699150509687891821994515531427456663033002510985642808939641228483149210689803057917985635610057465018266970881618174475935265513361 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (445806936220699150509687891821994515531427456663033002510985642808939641228483149210689803057917985635610057465018266970881618174475935265513361 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (396027582865120917526931752965636001748824341576754115955335962993161798829422987652986003971895820628571284943230280678831357350305681 : Int) * 445806936220699150509687891821994515531427456663033002510985642808939641228483149210689803057917985635610057465018266970881618174475935265513361 = (396027582865120917526931752965636001748824341576754115955335962993161798829422987652986003971895820628571284943230280678831357350305681 : Int) * 445806936220699150509687891821994515531427456663033002510985642808939641228483149210689803057917985635610057465018266970881618174475935265513361 := by decide +kernel
  have hBridge19 : (q11EdgeS005G014082E2LogP5 * (q11EdgeS005G014082E2LogY ^ 2)) = q11EdgeS005G014082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G014082E2LogY ^ 2) 5 q11EdgeS005G014082E2LogP5 q11EdgeS005G014082E2LogP6 q11EdgeS005G014082E2LogP5_exact hBridge19
def q11EdgeS005G014082E2LogPositive : QI := ⟨((1132960511507 : Rat) / 1099511627776), ((283240128055 : Rat) / 274877906944)⟩
theorem q11EdgeS005G014082E2LogPositive_exact : logPos q11EdgeS005G014082E2LogArgument q11EdgeS005G014082E2LogK = q11EdgeS005G014082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G014082E2LogArgument q11EdgeS005G014082E2LogK q11EdgeS005G014082E2LogDown q11EdgeS005G014082E2LogUp q11EdgeS005G014082E2LogY q11EdgeS005G014082E2LogH0 q11EdgeS005G014082E2LogP6 q11EdgeS005G014082E2LogPositive
    q11EdgeS005G014082E2LogDown_exact q11EdgeS005G014082E2LogUp_exact q11EdgeS005G014082E2LogY_exact q11EdgeS005G014082E2LogH0_exact q11EdgeS005G014082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G014082E2LogDown = N3.frac (385137890229) (549755813888) := by simp only [q11EdgeS005G014082E2LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G014082E2LogUp = N3.frac (770275780459) (1099511627776) := by simp only [q11EdgeS005G014082E2LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G014082E2LogY = N3.frac (-164617923659) (934893704117) := by simp only [q11EdgeS005G014082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G014082E2LogH0 = N3.frac (255139346434349937286376329661833858239301341349455825143804640801286879110332476647505552605263526413440414980878787938836) (252480330493065626760360413061071258011795051809626225531619217005740120810894712238339473202081534646425075092886245087255) := by simp only [q11EdgeS005G014082E2LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G014082E2LogP6 = N3.frac (396027582865120917526931752965636001748824341576754115955335962993161798829422987652986003971895820628571284943230280678831357350305681) (445806936220699150509687891821994515531427456663033002510985642808939641228483149210689803057917985635610057465018266970881618174475935265513361) := by simp only [q11EdgeS005G014082E2LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 549755813888 < (385137890229 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G014082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (934893704117 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-164617923659 : Int) * 1 < (0 : Int) * 934893704117 := by decide +kernel
  have hBridge16 : q11EdgeS005G014082E2LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G014082E2LogY) = N3.frac (164617923659) (934893704117) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-164617923659) (934893704117))
  have hInt18 : (934893704117 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (252480330493065626760360413061071258011795051809626225531619217005740120810894712238339473202081534646425075092886245087255 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (236042271391346468784763545272597054938732088862553385904521127291275619195976435213390002243188464800244208365698299506143320817728835 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-164617923659 : Int) * (255139346434349937286376329661833858239301341349455825143804640801286879110332476647505552605263526413440414980878787938836 : Int) * (236042271391346468784763545272597054938732088862553385904521127291275619195976435213390002243188464800244208365698299506143320817728835 : Int) = (-42000509453736971831500136257016383361578736363761019064715685056236160054343073478867469311551879752704864304867584257647754609320924 : Int) * 934893704117 * 252480330493065626760360413061071258011795051809626225531619217005740120810894712238339473202081534646425075092886245087255 := by decide +kernel
  have hBridge22 : (q11EdgeS005G014082E2LogY * q11EdgeS005G014082E2LogH0) = N3.frac (-42000509453736971831500136257016383361578736363761019064715685056236160054343073478867469311551879752704864304867584257647754609320924) (236042271391346468784763545272597054938732088862553385904521127291275619195976435213390002243188464800244208365698299506143320817728835) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (236042271391346468784763545272597054938732088862553385904521127291275619195976435213390002243188464800244208365698299506143320817728835 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (236042271391346468784763545272597054938732088862553385904521127291275619195976435213390002243188464800244208365698299506143320817728835 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-42000509453736971831500136257016383361578736363761019064715685056236160054343073478867469311551879752704864304867584257647754609320924 : Int) * (236042271391346468784763545272597054938732088862553385904521127291275619195976435213390002243188464800244208365698299506143320817728835 : Int) = (-84001018907473943663000272514032766723157472727522038129431370112472320108686146957734938623103759505409728609735168515295509218641848 : Int) * 1 * 236042271391346468784763545272597054938732088862553385904521127291275619195976435213390002243188464800244208365698299506143320817728835 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G014082E2LogY * q11EdgeS005G014082E2LogH0)) = N3.frac (-84001018907473943663000272514032766723157472727522038129431370112472320108686146957734938623103759505409728609735168515295509218641848) (236042271391346468784763545272597054938732088862553385904521127291275619195976435213390002243188464800244208365698299506143320817728835) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (934893704117 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (445806936220699150509687891821994515531427456663033002510985642808939641228483149210689803057917985635610057465018266970881618174475935265513361 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (416782097924420601827477401679049244636035101684179416021311529590255865709173659690898994833498179076870685242490154759475513396242674705653693952844207237 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (164617923659 : Int) * (396027582865120917526931752965636001748824341576754115955335962993161798829422987652986003971895820628571284943230280678831357350305681 : Int) * (416782097924420601827477401679049244636035101684179416021311529590255865709173659690898994833498179076870685242490154759475513396242674705653693952844207237 : Int) = (65193238402948771695252486386200114186269955954683048749349529409705558138737068944478949585241016981735305179024218493645003081627969115172006779 : Int) * 934893704117 * 445806936220699150509687891821994515531427456663033002510985642808939641228483149210689803057917985635610057465018266970881618174475935265513361 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G014082E2LogY) * q11EdgeS005G014082E2LogP6) = N3.frac (65193238402948771695252486386200114186269955954683048749349529409705558138737068944478949585241016981735305179024218493645003081627969115172006779) (416782097924420601827477401679049244636035101684179416021311529590255865709173659690898994833498179076870685242490154759475513396242674705653693952844207237) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (934893704117 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (934893704117 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (874026237997604742749689 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-164617923659 : Int) * (-164617923659 : Int) * (874026237997604742749689 : Int) = (27099060789800351948281 : Int) * 934893704117 * 934893704117 := by decide +kernel
  have hBridge37 : (q11EdgeS005G014082E2LogY * q11EdgeS005G014082E2LogY) = N3.frac (27099060789800351948281) (874026237997604742749689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G014082E2LogY ^ 2) = (q11EdgeS005G014082E2LogY * q11EdgeS005G014082E2LogY) := pow_two q11EdgeS005G014082E2LogY
  have hBridge39 : (q11EdgeS005G014082E2LogY ^ 2) = N3.frac (27099060789800351948281) (874026237997604742749689) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (874026237997604742749689 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (874026237997604742749689 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 874026237997604742749689 - (27099060789800351948281 : Int) * 1) * (874026237997604742749689 : Int) = (846927177207804390801408 : Int) * 1 * 874026237997604742749689 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G014082E2LogY ^ 2)) = N3.frac (846927177207804390801408) (874026237997604742749689) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (416782097924420601827477401679049244636035101684179416021311529590255865709173659690898994833498179076870685242490154759475513396242674705653693952844207237 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (874026237997604742749689 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (403859827497356661508399553264445131057057523205730605736880355444732347241255923197855701418887648913073862226911202431392726158410849744990996348444606464 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (846927177207804390801408 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (65193238402948771695252486386200114186269955954683048749349529409705558138737068944478949585241016981735305179024218493645003081627969115172006779 : Int) * 874026237997604742749689 * (403859827497356661508399553264445131057057523205730605736880355444732347241255923197855701418887648913073862226911202431392726158410849744990996348444606464 : Int) = (65193238402948771695252486386200114186269955954683048749349529409705558138737068944478949585241016981735305179024218493645003081627969115172006779 : Int) * 416782097924420601827477401679049244636035101684179416021311529590255865709173659690898994833498179076870685242490154759475513396242674705653693952844207237 * (846927177207804390801408 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G014082E2LogY) * q11EdgeS005G014082E2LogP6) / ((1 : Rat) - (q11EdgeS005G014082E2LogY ^ 2))) = N3.frac (65193238402948771695252486386200114186269955954683048749349529409705558138737068944478949585241016981735305179024218493645003081627969115172006779) (403859827497356661508399553264445131057057523205730605736880355444732347241255923197855701418887648913073862226911202431392726158410849744990996348444606464) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (403859827497356661508399553264445131057057523205730605736880355444732347241255923197855701418887648913073862226911202431392726158410849744990996348444606464 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (201929913748678330754199776632222565528528761602865302868440177722366173620627961598927850709443824456536931113455601215696363079205424872495498174222303232 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (65193238402948771695252486386200114186269955954683048749349529409705558138737068944478949585241016981735305179024218493645003081627969115172006779 : Int) * (201929913748678330754199776632222565528528761602865302868440177722366173620627961598927850709443824456536931113455601215696363079205424872495498174222303232 : Int) = (65193238402948771695252486386200114186269955954683048749349529409705558138737068944478949585241016981735305179024218493645003081627969115172006779 : Int) * 1 * 403859827497356661508399553264445131057057523205730605736880355444732347241255923197855701418887648913073862226911202431392726158410849744990996348444606464 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G014082E2LogY) * q11EdgeS005G014082E2LogP6) / ((1 : Rat) - (q11EdgeS005G014082E2LogY ^ 2)))) = N3.frac (65193238402948771695252486386200114186269955954683048749349529409705558138737068944478949585241016981735305179024218493645003081627969115172006779) (201929913748678330754199776632222565528528761602865302868440177722366173620627961598927850709443824456536931113455601215696363079205424872495498174222303232) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS005G014082E2LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS005G014082E2LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS005G014082E2LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G014082E2LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((770275780459 : Int) * 549755813888 - (385137890229 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge71 : (q11EdgeS005G014082E2LogUp - q11EdgeS005G014082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (770275780458 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (385137890229 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 549755813888 * (770275780458 : Int) = (1 : Int) * 1099511627776 * (385137890229 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G014082E2LogUp - q11EdgeS005G014082E2LogDown) / q11EdgeS005G014082E2LogDown) = N3.frac (1) (770275780458) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (236042271391346468784763545272597054938732088862553385904521127291275619195976435213390002243188464800244208365698299506143320817728835 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (201929913748678330754199776632222565528528761602865302868440177722366173620627961598927850709443824456536931113455601215696363079205424872495498174222303232 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (33318435768531924574442963144316723312207245664472774973292629324190418647403613663823095367058231035328593633720174200589899908068895103961757198746680033280 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-84001018907473943663000272514032766723157472727522038129431370112472320108686146957734938623103759505409728609735168515295509218641848 : Int) * 201929913748678330754199776632222565528528761602865302868440177722366173620627961598927850709443824456536931113455601215696363079205424872495498174222303232 - (65193238402948771695252486386200114186269955954683048749349529409705558138737068944478949585241016981735305179024218493645003081627969115172006779 : Int) * 236042271391346468784763545272597054938732088862553385904521127291275619195976435213390002243188464800244208365698299506143320817728835) * (33318435768531924574442963144316723312207245664472774973292629324190418647403613663823095367058231035328593633720174200589899908068895103961757198746680033280 : Int) = (-11857124315071269647874386998870906828561913311970999226923071069185932853702711918406293953505351078126357139081633527839241298761533340656662454671055472199 : Int) * 236042271391346468784763545272597054938732088862553385904521127291275619195976435213390002243188464800244208365698299506143320817728835 * 201929913748678330754199776632222565528528761602865302868440177722366173620627961598927850709443824456536931113455601215696363079205424872495498174222303232 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G014082E2LogY * q11EdgeS005G014082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS005G014082E2LogY) * q11EdgeS005G014082E2LogP6) / ((1 : Rat) - (q11EdgeS005G014082E2LogY ^ 2))))) = N3.frac (-11857124315071269647874386998870906828561913311970999226923071069185932853702711918406293953505351078126357139081633527839241298761533340656662454671055472199) (33318435768531924574442963144316723312207245664472774973292629324190418647403613663823095367058231035328593633720174200589899908068895103961757198746680033280) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G014082E2LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (33318435768531924574442963144316723312207245664472774973292629324190418647403613663823095367058231035328593633720174200589899908068895103961757198746680033280 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (3177493645528023202366157831603691416950916830489423272446883137148897042026864401228246247011015990765437472698228282984724036032571325679946632265728000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-11857124315071269647874386998870906828561913311970999226923071069185932853702711918406293953505351078126357139081633527839241298761533340656662454671055472199 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 33318435768531924574442963144316723312207245664472774973292629324190418647403613663823095367058231035328593633720174200589899908068895103961757198746680033280) * (3177493645528023202366157831603691416950916830489423272446883137148897042026864401228246247011015990765437472698228282984724036032571325679946632265728000000000000000000000 : Int) = (3274158030717831279852236780656926617561056158449648630690262898034645706145317982908722433560973044075286263880160620275291846451549405030682549812625042060484898803036777 : Int) * 33318435768531924574442963144316723312207245664472774973292629324190418647403613663823095367058231035328593633720174200589899908068895103961757198746680033280 * 500000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G014082E2LogY * q11EdgeS005G014082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS005G014082E2LogY) * q11EdgeS005G014082E2LogP6) / ((1 : Rat) - (q11EdgeS005G014082E2LogY ^ 2))))) + ((q11EdgeS005G014082E2LogK : Rat) * L2.lo)) = N3.frac (3274158030717831279852236780656926617561056158449648630690262898034645706145317982908722433560973044075286263880160620275291846451549405030682549812625042060484898803036777) (3177493645528023202366157831603691416950916830489423272446883137148897042026864401228246247011015990765437472698228282984724036032571325679946632265728000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (236042271391346468784763545272597054938732088862553385904521127291275619195976435213390002243188464800244208365698299506143320817728835 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (201929913748678330754199776632222565528528761602865302868440177722366173620627961598927850709443824456536931113455601215696363079205424872495498174222303232 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (33318435768531924574442963144316723312207245664472774973292629324190418647403613663823095367058231035328593633720174200589899908068895103961757198746680033280 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-84001018907473943663000272514032766723157472727522038129431370112472320108686146957734938623103759505409728609735168515295509218641848 : Int) * 201929913748678330754199776632222565528528761602865302868440177722366173620627961598927850709443824456536931113455601215696363079205424872495498174222303232 + (65193238402948771695252486386200114186269955954683048749349529409705558138737068944478949585241016981735305179024218493645003081627969115172006779 : Int) * 236042271391346468784763545272597054938732088862553385904521127291275619195976435213390002243188464800244208365698299506143320817728835) * (33318435768531924574442963144316723312207245664472774973292629324190418647403613663823095367058231035328593633720174200589899908068895103961757198746680033280 : Int) = (-11857124293557500974901292339437586321115875630501913761877664981900588148499877732623061201827297714996821535108982818761249195858682323719432646664293235129 : Int) * 236042271391346468784763545272597054938732088862553385904521127291275619195976435213390002243188464800244208365698299506143320817728835 * 201929913748678330754199776632222565528528761602865302868440177722366173620627961598927850709443824456536931113455601215696363079205424872495498174222303232 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G014082E2LogY * q11EdgeS005G014082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS005G014082E2LogY) * q11EdgeS005G014082E2LogP6) / ((1 : Rat) - (q11EdgeS005G014082E2LogY ^ 2))))) = N3.frac (-11857124293557500974901292339437586321115875630501913761877664981900588148499877732623061201827297714996821535108982818761249195858682323719432646664293235129) (33318435768531924574442963144316723312207245664472774973292629324190418647403613663823095367058231035328593633720174200589899908068895103961757198746680033280) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (33318435768531924574442963144316723312207245664472774973292629324190418647403613663823095367058231035328593633720174200589899908068895103961757198746680033280 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (770275780458 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (33318435768531924574442963144316723312207245664472774973292629324190418647403613663823095367058231035328593633720174200589899908068895103961757198746680033280 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-11857124293557500974901292339437586321115875630501913761877664981900588148499877732623061201827297714996821535108982818761249195858682323719432646664293235129 : Int) * 770275780458 + (1 : Int) * 33318435768531924574442963144316723312207245664472774973292629324190418647403613663823095367058231035328593633720174200589899908068895103961757198746680033280) * (33318435768531924574442963144316723312207245664472774973292629324190418647403613663823095367058231035328593633720174200589899908068895103961757198746680033280 : Int) = (-11857124293514245771227718387401932164740885987581475592048526522955991428702242240332122808055429007117232795052172320724168286863196520455390776869256214969 : Int) * 33318435768531924574442963144316723312207245664472774973292629324190418647403613663823095367058231035328593633720174200589899908068895103961757198746680033280 * 770275780458 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G014082E2LogY * q11EdgeS005G014082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS005G014082E2LogY) * q11EdgeS005G014082E2LogP6) / ((1 : Rat) - (q11EdgeS005G014082E2LogY ^ 2))))) + ((q11EdgeS005G014082E2LogUp - q11EdgeS005G014082E2LogDown) / q11EdgeS005G014082E2LogDown)) = N3.frac (-11857124293514245771227718387401932164740885987581475592048526522955991428702242240332122808055429007117232795052172320724168286863196520455390776869256214969) (33318435768531924574442963144316723312207245664472774973292629324190418647403613663823095367058231035328593633720174200589899908068895103961757198746680033280) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G014082E2LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (33318435768531924574442963144316723312207245664472774973292629324190418647403613663823095367058231035328593633720174200589899908068895103961757198746680033280 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (3177493645528023202366157831603691416950916830489423272446883137148897042026864401228246247011015990765437472698228282984724036032571325679946632265728000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-11857124293514245771227718387401932164740885987581475592048526522955991428702242240332122808055429007117232795052172320724168286863196520455390776869256214969 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 33318435768531924574442963144316723312207245664472774973292629324190418647403613663823095367058231035328593633720174200589899908068895103961757198746680033280) * (3177493645528023202366157831603691416950916830489423272446883137148897042026864401228246247011015990765437472698228282984724036032571325679946632265728000000000000000000000 : Int) = (3274158032773669280790013869108887993080800387831034155582970630956139901601541941565276844757179069993938849364052838787419741727216325559328206171147175643355717360536983 : Int) * 33318435768531924574442963144316723312207245664472774973292629324190418647403613663823095367058231035328593633720174200589899908068895103961757198746680033280 * 250000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G014082E2LogY * q11EdgeS005G014082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS005G014082E2LogY) * q11EdgeS005G014082E2LogP6) / ((1 : Rat) - (q11EdgeS005G014082E2LogY ^ 2))))) + ((q11EdgeS005G014082E2LogUp - q11EdgeS005G014082E2LogDown) / q11EdgeS005G014082E2LogDown)) + ((q11EdgeS005G014082E2LogK : Rat) * L2.hi)) = N3.frac (3274158032773669280790013869108887993080800387831034155582970630956139901601541941565276844757179069993938849364052838787419741727216325559328206171147175643355717360536983) (3177493645528023202366157831603691416950916830489423272446883137148897042026864401228246247011015990765437472698228282984724036032571325679946632265728000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (3177493645528023202366157831603691416950916830489423272446883137148897042026864401228246247011015990765437472698228282984724036032571325679946632265728000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (1132960511507 : Int) * 3177493645528023202366157831603691416950916830489423272446883137148897042026864401228246247011015990765437472698228282984724036032571325679946632265728000000000000000000000 ≤ (3274158030717831279852236780656926617561056158449648630690262898034645706145317982908722433560973044075286263880160620275291846451549405030682549812625042060484898803036777 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (3274158030717831279852236780656926617561056158449648630690262898034645706145317982908722433560973044075286263880160620275291846451549405030682549812625042060484898803036777 : Int) * 1099511627776 < ((1132960511507 : Int)+1) * 3177493645528023202366157831603691416950916830489423272446883137148897042026864401228246247011015990765437472698228282984724036032571325679946632265728000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G014082E2LogY * q11EdgeS005G014082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS005G014082E2LogY) * q11EdgeS005G014082E2LogP6) / ((1 : Rat) - (q11EdgeS005G014082E2LogY ^ 2))))) + ((q11EdgeS005G014082E2LogK : Rat) * L2.lo))) = N3.frac (1132960511507) 1099511627776 := root129_rdn_cert (1132960511507 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (3177493645528023202366157831603691416950916830489423272446883137148897042026864401228246247011015990765437472698228282984724036032571325679946632265728000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((1132960512220 : Int)-1) * 3177493645528023202366157831603691416950916830489423272446883137148897042026864401228246247011015990765437472698228282984724036032571325679946632265728000000000000000000000 < (3274158032773669280790013869108887993080800387831034155582970630956139901601541941565276844757179069993938849364052838787419741727216325559328206171147175643355717360536983 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (3274158032773669280790013869108887993080800387831034155582970630956139901601541941565276844757179069993938849364052838787419741727216325559328206171147175643355717360536983 : Int) * 1099511627776 ≤ (1132960512220 : Int) * 3177493645528023202366157831603691416950916830489423272446883137148897042026864401228246247011015990765437472698228282984724036032571325679946632265728000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G014082E2LogY * q11EdgeS005G014082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS005G014082E2LogY) * q11EdgeS005G014082E2LogP6) / ((1 : Rat) - (q11EdgeS005G014082E2LogY ^ 2))))) + ((q11EdgeS005G014082E2LogUp - q11EdgeS005G014082E2LogDown) / q11EdgeS005G014082E2LogDown)) + ((q11EdgeS005G014082E2LogK : Rat) * L2.hi))) = N3.frac (1132960512220) 1099511627776 := root129_rup_cert (1132960512220 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G014082E2LogPositive.lo = N3.frac (1132960511507) (1099511627776) := by simp only [q11EdgeS005G014082E2LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G014082E2LogPositive.hi = N3.frac (283240128055) (274877906944) := by simp only [q11EdgeS005G014082E2LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (1132960511507 : Int) * 1099511627776 = (1132960511507 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G014082E2LogY * q11EdgeS005G014082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS005G014082E2LogY) * q11EdgeS005G014082E2LogP6) / ((1 : Rat) - (q11EdgeS005G014082E2LogY ^ 2))))) + ((q11EdgeS005G014082E2LogK : Rat) * L2.lo))) = q11EdgeS005G014082E2LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (1132960512220 : Int) * 274877906944 = (283240128055 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G014082E2LogY * q11EdgeS005G014082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS005G014082E2LogY) * q11EdgeS005G014082E2LogP6) / ((1 : Rat) - (q11EdgeS005G014082E2LogY ^ 2))))) + ((q11EdgeS005G014082E2LogUp - q11EdgeS005G014082E2LogDown) / q11EdgeS005G014082E2LogDown)) + ((q11EdgeS005G014082E2LogK : Rat) * L2.hi))) = q11EdgeS005G014082E2LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G014082E2LogValue : QI := ⟨((1132960511507 : Rat) / 1099511627776), ((283240128055 : Rat) / 274877906944)⟩
theorem q11EdgeS005G014082E2LogValue_exact : logI q11EdgeS005G014082E2LogArgument = q11EdgeS005G014082E2LogValue := by
  refine q11LogI082_exact q11EdgeS005G014082E2LogArgument q11EdgeS005G014082E2LogK q11EdgeS005G014082E2LogPositive q11EdgeS005G014082E2LogValue q11EdgeS005G014082E2LogK_exact q11EdgeS005G014082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G014082E2LogArgument = N3.frac (145243047504391977791892241589586830464001) (51830923299199166392004419872000025000000) := by simp only [q11EdgeS005G014082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (51830923299199166392004419872000025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 51830923299199166392004419872000025000000 < (145243047504391977791892241589586830464001 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G014082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G014082E2LogPositive.lo = N3.frac (1132960511507) (1099511627776) := by simp only [q11EdgeS005G014082E2LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G014082E2LogPositive.hi = N3.frac (283240128055) (274877906944) := by simp only [q11EdgeS005G014082E2LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G014082E2LogValue.lo = N3.frac (1132960511507) (1099511627776) := by simp only [q11EdgeS005G014082E2LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G014082E2LogValue.hi = N3.frac (283240128055) (274877906944) := by simp only [q11EdgeS005G014082E2LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1132960511507 : Int) * 1099511627776 = (1132960511507 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G014082E2LogPositive.lo = q11EdgeS005G014082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (283240128055 : Int) * 274877906944 = (283240128055 : Int) * 274877906944 := by decide +kernel
  have hBridge20 : q11EdgeS005G014082E2LogPositive.hi = q11EdgeS005G014082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G014082E2AtanMagnitude : Rat := ((289788882484077450751 : Rat) / 247518587368750000000)
def q11EdgeS005G014082E2AtanReduced : Rat := ((247518587368750000000 : Rat) / 289788882484077450751)
def q11EdgeS005G014082E2AtanRatio : Rat := ((120707702022767647747 : Rat) / 1901711292042559803004)
def q11EdgeS005G014082E2AtanDown : Rat := ((34894760969 : Rat) / 549755813888)
def q11EdgeS005G014082E2AtanUp : Rat := ((69789521939 : Rat) / 1099511627776)
def q11EdgeS005G014082E2AtanIndex : Nat := 3
theorem q11EdgeS005G014082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G014082E2AtanArgument = q11EdgeS005G014082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS005G014082E2AtanArgument = N3.frac (-289788882484077450751) (247518587368750000000) := by simp only [q11EdgeS005G014082E2AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (247518587368750000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-289788882484077450751 : Int) * 1 < (0 : Int) * 247518587368750000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G014082E2AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G014082E2AtanArgument) = N3.frac (289788882484077450751) (247518587368750000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-289788882484077450751) (247518587368750000000))
  have hBridge8 : q11EdgeS005G014082E2AtanMagnitude = N3.frac (289788882484077450751) (247518587368750000000) := by simp only [q11EdgeS005G014082E2AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (247518587368750000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (247518587368750000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (289788882484077450751 : Int) * 247518587368750000000 = (289788882484077450751 : Int) * 247518587368750000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G014082E2AtanArgument) = q11EdgeS005G014082E2AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G014082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS005G014082E2AtanMagnitude = q11EdgeS005G014082E2AtanReduced := by
  have hBridge1 : q11EdgeS005G014082E2AtanMagnitude = N3.frac (289788882484077450751) (247518587368750000000) := by simp only [q11EdgeS005G014082E2AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (247518587368750000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 247518587368750000000 < (289788882484077450751 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G014082E2AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (247518587368750000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (289788882484077450751 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (289788882484077450751 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 247518587368750000000 * (289788882484077450751 : Int) = (247518587368750000000 : Int) * 1 * (289788882484077450751 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G014082E2AtanMagnitude) = N3.frac (247518587368750000000) (289788882484077450751) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G014082E2AtanReduced = N3.frac (247518587368750000000) (289788882484077450751) := by simp only [q11EdgeS005G014082E2AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (289788882484077450751 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (289788882484077450751 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (247518587368750000000 : Int) * 289788882484077450751 = (247518587368750000000 : Int) * 289788882484077450751 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G014082E2AtanMagnitude) = q11EdgeS005G014082E2AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G014082E2AtanIndex_exact : atIdx q11EdgeS005G014082E2AtanReduced = q11EdgeS005G014082E2AtanIndex := by
  have hBridge1 : q11EdgeS005G014082E2AtanReduced = N3.frac (247518587368750000000) (289788882484077450751) := by simp only [q11EdgeS005G014082E2AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (289788882484077450751 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 289788882484077450751 ≤ (247518587368750000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G014082E2AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (289788882484077450751 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 289788882484077450751 ≤ (247518587368750000000 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G014082E2AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := by decide +kernel
  have hInt35 : 0 < (289788882484077450751 : Int) := by decide +kernel
  have hInt36 : (5 : Int) * 289788882484077450751 ≤ (247518587368750000000 : Int) * 8 := by decide +kernel
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS005G014082E2AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS005G014082E2AtanIndex]
theorem q11EdgeS005G014082E2AtanRatio_exact : (q11EdgeS005G014082E2AtanReduced - (q11EdgeS005G014082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS005G014082E2AtanReduced * ((q11EdgeS005G014082E2AtanIndex : Rat) / 4)) = q11EdgeS005G014082E2AtanRatio := by
  have hBridge1 : q11EdgeS005G014082E2AtanReduced = N3.frac (247518587368750000000) (289788882484077450751) := by simp only [q11EdgeS005G014082E2AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS005G014082E2AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS005G014082E2AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G014082E2AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G014082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (289788882484077450751 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1159155529936309803004 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((247518587368750000000 : Int) * 4 - (3 : Int) * 289788882484077450751) * (1159155529936309803004 : Int) = (120707702022767647747 : Int) * 289788882484077450751 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G014082E2AtanReduced - ((q11EdgeS005G014082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (120707702022767647747) (1159155529936309803004) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (289788882484077450751 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (289788882484077450751 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (247518587368750000000 : Int) * (3 : Int) * (289788882484077450751 : Int) = (185638940526562500000 : Int) * 289788882484077450751 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G014082E2AtanReduced * ((q11EdgeS005G014082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (185638940526562500000) (289788882484077450751) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (289788882484077450751 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (289788882484077450751 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 289788882484077450751 + (185638940526562500000 : Int) * 1) * (289788882484077450751 : Int) = (475427823010639950751 : Int) * 1 * 289788882484077450751 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G014082E2AtanReduced * ((q11EdgeS005G014082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (475427823010639950751) (289788882484077450751) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1159155529936309803004 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (289788882484077450751 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1901711292042559803004 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (475427823010639950751 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (120707702022767647747 : Int) * 289788882484077450751 * (1901711292042559803004 : Int) = (120707702022767647747 : Int) * 1159155529936309803004 * (475427823010639950751 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G014082E2AtanReduced - ((q11EdgeS005G014082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G014082E2AtanReduced * ((q11EdgeS005G014082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (120707702022767647747) (1901711292042559803004) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G014082E2AtanRatio = N3.frac (120707702022767647747) (1901711292042559803004) := by simp only [q11EdgeS005G014082E2AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (1901711292042559803004 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (1901711292042559803004 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (120707702022767647747 : Int) * 1901711292042559803004 = (120707702022767647747 : Int) * 1901711292042559803004 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G014082E2AtanReduced - ((q11EdgeS005G014082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G014082E2AtanReduced * ((q11EdgeS005G014082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G014082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G014082E2AtanDown_exact : rdn q11EdgeS005G014082E2AtanRatio = q11EdgeS005G014082E2AtanDown := by
  have hBridge1 : q11EdgeS005G014082E2AtanRatio = N3.frac (120707702022767647747) (1901711292042559803004) := by simp only [q11EdgeS005G014082E2AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1901711292042559803004 : Nat) := by decide +kernel
  have hInt3 : (69789521938 : Int) * 1901711292042559803004 ≤ (120707702022767647747 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (120707702022767647747 : Int) * 1099511627776 < ((69789521938 : Int)+1) * 1901711292042559803004 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G014082E2AtanRatio) = N3.frac (69789521938) 1099511627776 := root129_rdn_cert (69789521938 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G014082E2AtanDown = N3.frac (34894760969) (549755813888) := by simp only [q11EdgeS005G014082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (69789521938 : Int) * 549755813888 = (34894760969 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G014082E2AtanRatio) = q11EdgeS005G014082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G014082E2AtanUp_exact : rup q11EdgeS005G014082E2AtanRatio = q11EdgeS005G014082E2AtanUp := by
  have hBridge1 : q11EdgeS005G014082E2AtanRatio = N3.frac (120707702022767647747) (1901711292042559803004) := by simp only [q11EdgeS005G014082E2AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1901711292042559803004 : Nat) := by decide +kernel
  have hInt3 : ((69789521939 : Int)-1) * 1901711292042559803004 < (120707702022767647747 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (120707702022767647747 : Int) * 1099511627776 ≤ (69789521939 : Int) * 1901711292042559803004 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G014082E2AtanRatio) = N3.frac (69789521939) 1099511627776 := root129_rup_cert (69789521939 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G014082E2AtanUp = N3.frac (69789521939) (1099511627776) := by simp only [q11EdgeS005G014082E2AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (69789521939 : Int) * 1099511627776 = (69789521939 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G014082E2AtanRatio) = q11EdgeS005G014082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G014082E2AtanH0 : Rat := ((8726082773048333549053621805317727611779358475602452213381883301803186174747129972806768144640563594689865504736034598037 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS005G014082E2AtanH1 : Rat := ((9613744054738331393568585525918650689683915845336901538266033549192616947903099202028171405294843 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS005G014082E2AtanH2 : Rat := ((19076756784445104010739931465014901780953590739809408053485775564722521717 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS005G014082E2AtanH3 : Rat := ((9014797985977841023433611218771775499940727529119 : Rat) / (693 * 2 ^ 156))
def q11EdgeS005G014082E2AtanH4 : Rat := ((3313587204852477418071335 : Rat) / (99 * 2 ^ 78))
def q11EdgeS005G014082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G014082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G014082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G014082E2AtanP1 : Rat := ((1217644343083645818961 : Rat) / (1 * 2 ^ 78))
def q11EdgeS005G014082E2AtanP2 : Rat := ((1482657746243603365553924198275656387119521 : Rat) / (1 * 2 ^ 156))
def q11EdgeS005G014082E2AtanP3 : Rat := ((1805349817442671259425913586400577201359985433050145785835037681 : Rat) / (1 * 2 ^ 234))
def q11EdgeS005G014082E2AtanP4 : Rat := ((2198273992496161349839733186249682393810851081326776635969832843898103223075539269441 : Rat) / (1 * 2 ^ 312))
def q11EdgeS005G014082E2AtanP5 : Rat := ((2676715891510851745250603655622430860832065659249434061639227927202144696726129968837853577622108085670801 : Rat) / (1 * 2 ^ 390))
def q11EdgeS005G014082E2AtanP6 : Rat := ((3259287963340286443587423080453915966554943664545537361063762469106889081530588659391458809825438974169215211733937098689857761 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS005G014082E2AtanH6_exact : hsum (-q11EdgeS005G014082E2AtanDown ^ 2) 6 0 = q11EdgeS005G014082E2AtanH6 := by
  have hBridge1 : q11EdgeS005G014082E2AtanDown = N3.frac (34894760969) (549755813888) := by simp only [q11EdgeS005G014082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34894760969 : Int) * (34894760969 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1217644343083645818961 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G014082E2AtanDown * q11EdgeS005G014082E2AtanDown) = N3.frac (1217644343083645818961) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082E2AtanDown ^ 2) = (q11EdgeS005G014082E2AtanDown * q11EdgeS005G014082E2AtanDown) := pow_two q11EdgeS005G014082E2AtanDown
  have hBridge8 : (q11EdgeS005G014082E2AtanDown ^ 2) = N3.frac (1217644343083645818961) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G014082E2AtanDown ^ 2)) = N3.frac (-1217644343083645818961) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1217644343083645818961) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G014082E2AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G014082E2AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G014082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G014082E2AtanH5_exact : hsum (-q11EdgeS005G014082E2AtanDown ^ 2) 5 1 = q11EdgeS005G014082E2AtanH5 := by
  have hBridge1 : q11EdgeS005G014082E2AtanDown = N3.frac (34894760969) (549755813888) := by simp only [q11EdgeS005G014082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34894760969 : Int) * (34894760969 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1217644343083645818961 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G014082E2AtanDown * q11EdgeS005G014082E2AtanDown) = N3.frac (1217644343083645818961) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082E2AtanDown ^ 2) = (q11EdgeS005G014082E2AtanDown * q11EdgeS005G014082E2AtanDown) := pow_two q11EdgeS005G014082E2AtanDown
  have hBridge8 : (q11EdgeS005G014082E2AtanDown ^ 2) = N3.frac (1217644343083645818961) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G014082E2AtanDown ^ 2)) = N3.frac (-1217644343083645818961) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1217644343083645818961) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G014082E2AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G014082E2AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G014082E2AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G014082E2AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-1217644343083645818961 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G014082E2AtanDown ^ 2)) * q11EdgeS005G014082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G014082E2AtanDown ^ 2)) * q11EdgeS005G014082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G014082E2AtanDown ^ 2)) * q11EdgeS005G014082E2AtanH6)) = q11EdgeS005G014082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G014082E2AtanDown ^ 2) 5 0 q11EdgeS005G014082E2AtanH6 q11EdgeS005G014082E2AtanH5 q11EdgeS005G014082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_744eee00b081a238 : q11EdgeS005G014082E2AtanH4 = N3.frac (3313587204852477418071335) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G014082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082E2AtanH4_exact : hsum (-q11EdgeS005G014082E2AtanDown ^ 2) 4 2 = q11EdgeS005G014082E2AtanH4 := by
  have hBridge1 : q11EdgeS005G014082E2AtanDown = N3.frac (34894760969) (549755813888) := by simp only [q11EdgeS005G014082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34894760969 : Int) * (34894760969 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1217644343083645818961 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G014082E2AtanDown * q11EdgeS005G014082E2AtanDown) = N3.frac (1217644343083645818961) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082E2AtanDown ^ 2) = (q11EdgeS005G014082E2AtanDown * q11EdgeS005G014082E2AtanDown) := pow_two q11EdgeS005G014082E2AtanDown
  have hBridge8 : (q11EdgeS005G014082E2AtanDown ^ 2) = N3.frac (1217644343083645818961) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G014082E2AtanDown ^ 2)) = N3.frac (-1217644343083645818961) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1217644343083645818961) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G014082E2AtanH4 = N3.frac (3313587204852477418071335) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_744eee00b081a238
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G014082E2AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G014082E2AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1217644343083645818961 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-1217644343083645818961 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G014082E2AtanDown ^ 2)) * q11EdgeS005G014082E2AtanH5) = N3.frac (-1217644343083645818961) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-1217644343083645818961 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3313587204852477418071335 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G014082E2AtanDown ^ 2)) * q11EdgeS005G014082E2AtanH5)) = N3.frac (3313587204852477418071335) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3313587204852477418071335 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3313587204852477418071335 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G014082E2AtanDown ^ 2)) * q11EdgeS005G014082E2AtanH5)) = q11EdgeS005G014082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G014082E2AtanDown ^ 2) 4 1 q11EdgeS005G014082E2AtanH5 q11EdgeS005G014082E2AtanH4 q11EdgeS005G014082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_2affd35cde3e70da : q11EdgeS005G014082E2AtanH3 = N3.frac (9014797985977841023433611218771775499940727529119) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G014082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082E2AtanH3_exact : hsum (-q11EdgeS005G014082E2AtanDown ^ 2) 3 3 = q11EdgeS005G014082E2AtanH3 := by
  have hBridge1 : q11EdgeS005G014082E2AtanDown = N3.frac (34894760969) (549755813888) := by simp only [q11EdgeS005G014082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34894760969 : Int) * (34894760969 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1217644343083645818961 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G014082E2AtanDown * q11EdgeS005G014082E2AtanDown) = N3.frac (1217644343083645818961) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082E2AtanDown ^ 2) = (q11EdgeS005G014082E2AtanDown * q11EdgeS005G014082E2AtanDown) := pow_two q11EdgeS005G014082E2AtanDown
  have hBridge8 : (q11EdgeS005G014082E2AtanDown ^ 2) = N3.frac (1217644343083645818961) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G014082E2AtanDown ^ 2)) = N3.frac (-1217644343083645818961) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1217644343083645818961) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G014082E2AtanH3 = N3.frac (9014797985977841023433611218771775499940727529119) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_2affd35cde3e70da
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G014082E2AtanH4 = N3.frac (3313587204852477418071335) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_744eee00b081a238
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1217644343083645818961 : Int) * (3313587204852477418071335 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-4034770715302968993098383380032240597193582935 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G014082E2AtanDown ^ 2)) * q11EdgeS005G014082E2AtanH4) = N3.frac (-4034770715302968993098383380032240597193582935) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-4034770715302968993098383380032240597193582935 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9014797985977841023433611218771775499940727529119 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G014082E2AtanDown ^ 2)) * q11EdgeS005G014082E2AtanH4)) = N3.frac (9014797985977841023433611218771775499940727529119) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9014797985977841023433611218771775499940727529119 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9014797985977841023433611218771775499940727529119 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G014082E2AtanDown ^ 2)) * q11EdgeS005G014082E2AtanH4)) = q11EdgeS005G014082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G014082E2AtanDown ^ 2) 3 2 q11EdgeS005G014082E2AtanH4 q11EdgeS005G014082E2AtanH3 q11EdgeS005G014082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_74d3fe55d6910d4b : q11EdgeS005G014082E2AtanH2 = N3.frac (19076756784445104010739931465014901780953590739809408053485775564722521717) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G014082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082E2AtanH2_exact : hsum (-q11EdgeS005G014082E2AtanDown ^ 2) 2 4 = q11EdgeS005G014082E2AtanH2 := by
  have hBridge1 : q11EdgeS005G014082E2AtanDown = N3.frac (34894760969) (549755813888) := by simp only [q11EdgeS005G014082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34894760969 : Int) * (34894760969 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1217644343083645818961 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G014082E2AtanDown * q11EdgeS005G014082E2AtanDown) = N3.frac (1217644343083645818961) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082E2AtanDown ^ 2) = (q11EdgeS005G014082E2AtanDown * q11EdgeS005G014082E2AtanDown) := pow_two q11EdgeS005G014082E2AtanDown
  have hBridge8 : (q11EdgeS005G014082E2AtanDown ^ 2) = N3.frac (1217644343083645818961) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G014082E2AtanDown ^ 2)) = N3.frac (-1217644343083645818961) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1217644343083645818961) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G014082E2AtanH2 = N3.frac (19076756784445104010739931465014901780953590739809408053485775564722521717) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_74d3fe55d6910d4b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G014082E2AtanH3 = N3.frac (9014797985977841023433611218771775499940727529119) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_2affd35cde3e70da
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1217644343083645818961 : Int) * (9014797985977841023433611218771775499940727529119 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-10976817771667761605842357043402554648176666209380695484948316729825359 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G014082E2AtanDown ^ 2)) * q11EdgeS005G014082E2AtanH3) = N3.frac (-10976817771667761605842357043402554648176666209380695484948316729825359) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-10976817771667761605842357043402554648176666209380695484948316729825359 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19076756784445104010739931465014901780953590739809408053485775564722521717 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G014082E2AtanDown ^ 2)) * q11EdgeS005G014082E2AtanH3)) = N3.frac (19076756784445104010739931465014901780953590739809408053485775564722521717) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19076756784445104010739931465014901780953590739809408053485775564722521717 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19076756784445104010739931465014901780953590739809408053485775564722521717 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G014082E2AtanDown ^ 2)) * q11EdgeS005G014082E2AtanH3)) = q11EdgeS005G014082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G014082E2AtanDown ^ 2) 2 3 q11EdgeS005G014082E2AtanH3 q11EdgeS005G014082E2AtanH2 q11EdgeS005G014082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_c0f1ae7a436e93af : q11EdgeS005G014082E2AtanH1 = N3.frac (9613744054738331393568585525918650689683915845336901538266033549192616947903099202028171405294843) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G014082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082E2AtanH1_exact : hsum (-q11EdgeS005G014082E2AtanDown ^ 2) 1 5 = q11EdgeS005G014082E2AtanH1 := by
  have hBridge1 : q11EdgeS005G014082E2AtanDown = N3.frac (34894760969) (549755813888) := by simp only [q11EdgeS005G014082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34894760969 : Int) * (34894760969 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1217644343083645818961 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G014082E2AtanDown * q11EdgeS005G014082E2AtanDown) = N3.frac (1217644343083645818961) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082E2AtanDown ^ 2) = (q11EdgeS005G014082E2AtanDown * q11EdgeS005G014082E2AtanDown) := pow_two q11EdgeS005G014082E2AtanDown
  have hBridge8 : (q11EdgeS005G014082E2AtanDown ^ 2) = N3.frac (1217644343083645818961) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G014082E2AtanDown ^ 2)) = N3.frac (-1217644343083645818961) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1217644343083645818961) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G014082E2AtanH1 = N3.frac (9613744054738331393568585525918650689683915845336901538266033549192616947903099202028171405294843) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_c0f1ae7a436e93af
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G014082E2AtanH2 = N3.frac (19076756784445104010739931465014901780953590739809408053485775564722521717) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_74d3fe55d6910d4b
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1217644343083645818961 : Int) * (19076756784445104010739931465014901780953590739809408053485775564722521717 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-23228704982962142237078812463508264871254948889402951143470579849038455521275154520739572876037 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G014082E2AtanDown ^ 2)) * q11EdgeS005G014082E2AtanH2) = N3.frac (-23228704982962142237078812463508264871254948889402951143470579849038455521275154520739572876037) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-23228704982962142237078812463508264871254948889402951143470579849038455521275154520739572876037 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9613744054738331393568585525918650689683915845336901538266033549192616947903099202028171405294843 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G014082E2AtanDown ^ 2)) * q11EdgeS005G014082E2AtanH2)) = N3.frac (9613744054738331393568585525918650689683915845336901538266033549192616947903099202028171405294843) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9613744054738331393568585525918650689683915845336901538266033549192616947903099202028171405294843 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9613744054738331393568585525918650689683915845336901538266033549192616947903099202028171405294843 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G014082E2AtanDown ^ 2)) * q11EdgeS005G014082E2AtanH2)) = q11EdgeS005G014082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G014082E2AtanDown ^ 2) 1 4 q11EdgeS005G014082E2AtanH2 q11EdgeS005G014082E2AtanH1 q11EdgeS005G014082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_97266f96ff331b0c : q11EdgeS005G014082E2AtanH0 = N3.frac (8726082773048333549053621805317727611779358475602452213381883301803186174747129972806768144640563594689865504736034598037) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G014082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082E2AtanH0_exact : hsum (-q11EdgeS005G014082E2AtanDown ^ 2) 0 6 = q11EdgeS005G014082E2AtanH0 := by
  have hBridge1 : q11EdgeS005G014082E2AtanDown = N3.frac (34894760969) (549755813888) := by simp only [q11EdgeS005G014082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34894760969 : Int) * (34894760969 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1217644343083645818961 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G014082E2AtanDown * q11EdgeS005G014082E2AtanDown) = N3.frac (1217644343083645818961) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082E2AtanDown ^ 2) = (q11EdgeS005G014082E2AtanDown * q11EdgeS005G014082E2AtanDown) := pow_two q11EdgeS005G014082E2AtanDown
  have hBridge8 : (q11EdgeS005G014082E2AtanDown ^ 2) = N3.frac (1217644343083645818961) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G014082E2AtanDown ^ 2)) = N3.frac (-1217644343083645818961) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1217644343083645818961) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G014082E2AtanH0 = N3.frac (8726082773048333549053621805317727611779358475602452213381883301803186174747129972806768144640563594689865504736034598037) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_97266f96ff331b0c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G014082E2AtanH1 = N3.frac (9613744054738331393568585525918650689683915845336901538266033549192616947903099202028171405294843) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_c0f1ae7a436e93af
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1217644343083645818961 : Int) * (9613744054738331393568585525918650689683915845336901538266033549192616947903099202028171405294843 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-11706121064106161061378127290120185635124505015965239702330243522345085300091452380459540042715297815412318394404918123 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G014082E2AtanDown ^ 2)) * q11EdgeS005G014082E2AtanH1) = N3.frac (-11706121064106161061378127290120185635124505015965239702330243522345085300091452380459540042715297815412318394404918123) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-11706121064106161061378127290120185635124505015965239702330243522345085300091452380459540042715297815412318394404918123 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8726082773048333549053621805317727611779358475602452213381883301803186174747129972806768144640563594689865504736034598037 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G014082E2AtanDown ^ 2)) * q11EdgeS005G014082E2AtanH1)) = N3.frac (8726082773048333549053621805317727611779358475602452213381883301803186174747129972806768144640563594689865504736034598037) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8726082773048333549053621805317727611779358475602452213381883301803186174747129972806768144640563594689865504736034598037 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8726082773048333549053621805317727611779358475602452213381883301803186174747129972806768144640563594689865504736034598037 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G014082E2AtanDown ^ 2)) * q11EdgeS005G014082E2AtanH1)) = q11EdgeS005G014082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G014082E2AtanDown ^ 2) 0 5 q11EdgeS005G014082E2AtanH1 q11EdgeS005G014082E2AtanH0 q11EdgeS005G014082E2AtanH1_exact hBridge33
theorem q11EdgeS005G014082E2AtanP0_exact : (q11EdgeS005G014082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G014082E2AtanP0 := by
  have hBridge1 : q11EdgeS005G014082E2AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G014082E2AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G014082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_4b77dbbe2a73b860 : q11EdgeS005G014082E2AtanP1 = N3.frac (1217644343083645818961) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G014082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082E2AtanP1_exact : (q11EdgeS005G014082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G014082E2AtanP1 := by
  have hBridge1 : q11EdgeS005G014082E2AtanP1 = N3.frac (1217644343083645818961) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_4b77dbbe2a73b860
  have hBridge2 : q11EdgeS005G014082E2AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G014082E2AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G014082E2AtanDown = N3.frac (34894760969) (549755813888) := by simp only [q11EdgeS005G014082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (34894760969 : Int) * (34894760969 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1217644343083645818961 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G014082E2AtanDown * q11EdgeS005G014082E2AtanDown) = N3.frac (1217644343083645818961) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G014082E2AtanDown ^ 2) = (q11EdgeS005G014082E2AtanDown * q11EdgeS005G014082E2AtanDown) := pow_two q11EdgeS005G014082E2AtanDown
  have hBridge10 : (q11EdgeS005G014082E2AtanDown ^ 2) = N3.frac (1217644343083645818961) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1217644343083645818961 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1217644343083645818961 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G014082E2AtanP0 * (q11EdgeS005G014082E2AtanDown ^ 2)) = N3.frac (1217644343083645818961) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1217644343083645818961 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (1217644343083645818961 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G014082E2AtanP0 * (q11EdgeS005G014082E2AtanDown ^ 2)) = q11EdgeS005G014082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G014082E2AtanDown ^ 2) 0 q11EdgeS005G014082E2AtanP0 q11EdgeS005G014082E2AtanP1 q11EdgeS005G014082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_76dc528afdc7ab14 : q11EdgeS005G014082E2AtanP2 = N3.frac (1482657746243603365553924198275656387119521) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G014082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082E2AtanP2_exact : (q11EdgeS005G014082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G014082E2AtanP2 := by
  have hBridge1 : q11EdgeS005G014082E2AtanP2 = N3.frac (1482657746243603365553924198275656387119521) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_76dc528afdc7ab14
  have hBridge2 : q11EdgeS005G014082E2AtanP1 = N3.frac (1217644343083645818961) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_4b77dbbe2a73b860
  have hBridge3 : q11EdgeS005G014082E2AtanDown = N3.frac (34894760969) (549755813888) := by simp only [q11EdgeS005G014082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (34894760969 : Int) * (34894760969 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1217644343083645818961 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G014082E2AtanDown * q11EdgeS005G014082E2AtanDown) = N3.frac (1217644343083645818961) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G014082E2AtanDown ^ 2) = (q11EdgeS005G014082E2AtanDown * q11EdgeS005G014082E2AtanDown) := pow_two q11EdgeS005G014082E2AtanDown
  have hBridge10 : (q11EdgeS005G014082E2AtanDown ^ 2) = N3.frac (1217644343083645818961) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1217644343083645818961 : Int) * (1217644343083645818961 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (1482657746243603365553924198275656387119521 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G014082E2AtanP1 * (q11EdgeS005G014082E2AtanDown ^ 2)) = N3.frac (1482657746243603365553924198275656387119521) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1482657746243603365553924198275656387119521 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (1482657746243603365553924198275656387119521 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G014082E2AtanP1 * (q11EdgeS005G014082E2AtanDown ^ 2)) = q11EdgeS005G014082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G014082E2AtanDown ^ 2) 1 q11EdgeS005G014082E2AtanP1 q11EdgeS005G014082E2AtanP2 q11EdgeS005G014082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_edadcd2285e81b89 : q11EdgeS005G014082E2AtanP3 = N3.frac (1805349817442671259425913586400577201359985433050145785835037681) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G014082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082E2AtanP3_exact : (q11EdgeS005G014082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G014082E2AtanP3 := by
  have hBridge1 : q11EdgeS005G014082E2AtanP3 = N3.frac (1805349817442671259425913586400577201359985433050145785835037681) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_edadcd2285e81b89
  have hBridge2 : q11EdgeS005G014082E2AtanP2 = N3.frac (1482657746243603365553924198275656387119521) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_76dc528afdc7ab14
  have hBridge3 : q11EdgeS005G014082E2AtanDown = N3.frac (34894760969) (549755813888) := by simp only [q11EdgeS005G014082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (34894760969 : Int) * (34894760969 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1217644343083645818961 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G014082E2AtanDown * q11EdgeS005G014082E2AtanDown) = N3.frac (1217644343083645818961) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G014082E2AtanDown ^ 2) = (q11EdgeS005G014082E2AtanDown * q11EdgeS005G014082E2AtanDown) := pow_two q11EdgeS005G014082E2AtanDown
  have hBridge10 : (q11EdgeS005G014082E2AtanDown ^ 2) = N3.frac (1217644343083645818961) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1482657746243603365553924198275656387119521 : Int) * (1217644343083645818961 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (1805349817442671259425913586400577201359985433050145785835037681 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G014082E2AtanP2 * (q11EdgeS005G014082E2AtanDown ^ 2)) = N3.frac (1805349817442671259425913586400577201359985433050145785835037681) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1805349817442671259425913586400577201359985433050145785835037681 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (1805349817442671259425913586400577201359985433050145785835037681 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G014082E2AtanP2 * (q11EdgeS005G014082E2AtanDown ^ 2)) = q11EdgeS005G014082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G014082E2AtanDown ^ 2) 2 q11EdgeS005G014082E2AtanP2 q11EdgeS005G014082E2AtanP3 q11EdgeS005G014082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_5fcbf30e99c908e2 : q11EdgeS005G014082E2AtanP4 = N3.frac (2198273992496161349839733186249682393810851081326776635969832843898103223075539269441) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G014082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082E2AtanP4_exact : (q11EdgeS005G014082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G014082E2AtanP4 := by
  have hBridge1 : q11EdgeS005G014082E2AtanP4 = N3.frac (2198273992496161349839733186249682393810851081326776635969832843898103223075539269441) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_5fcbf30e99c908e2
  have hBridge2 : q11EdgeS005G014082E2AtanP3 = N3.frac (1805349817442671259425913586400577201359985433050145785835037681) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_edadcd2285e81b89
  have hBridge3 : q11EdgeS005G014082E2AtanDown = N3.frac (34894760969) (549755813888) := by simp only [q11EdgeS005G014082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (34894760969 : Int) * (34894760969 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1217644343083645818961 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G014082E2AtanDown * q11EdgeS005G014082E2AtanDown) = N3.frac (1217644343083645818961) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G014082E2AtanDown ^ 2) = (q11EdgeS005G014082E2AtanDown * q11EdgeS005G014082E2AtanDown) := pow_two q11EdgeS005G014082E2AtanDown
  have hBridge10 : (q11EdgeS005G014082E2AtanDown ^ 2) = N3.frac (1217644343083645818961) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1805349817442671259425913586400577201359985433050145785835037681 : Int) * (1217644343083645818961 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (2198273992496161349839733186249682393810851081326776635969832843898103223075539269441 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G014082E2AtanP3 * (q11EdgeS005G014082E2AtanDown ^ 2)) = N3.frac (2198273992496161349839733186249682393810851081326776635969832843898103223075539269441) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2198273992496161349839733186249682393810851081326776635969832843898103223075539269441 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (2198273992496161349839733186249682393810851081326776635969832843898103223075539269441 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G014082E2AtanP3 * (q11EdgeS005G014082E2AtanDown ^ 2)) = q11EdgeS005G014082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G014082E2AtanDown ^ 2) 3 q11EdgeS005G014082E2AtanP3 q11EdgeS005G014082E2AtanP4 q11EdgeS005G014082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_51893b3cd11f1329 : q11EdgeS005G014082E2AtanP5 = N3.frac (2676715891510851745250603655622430860832065659249434061639227927202144696726129968837853577622108085670801) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G014082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082E2AtanP5_exact : (q11EdgeS005G014082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G014082E2AtanP5 := by
  have hBridge1 : q11EdgeS005G014082E2AtanP5 = N3.frac (2676715891510851745250603655622430860832065659249434061639227927202144696726129968837853577622108085670801) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_51893b3cd11f1329
  have hBridge2 : q11EdgeS005G014082E2AtanP4 = N3.frac (2198273992496161349839733186249682393810851081326776635969832843898103223075539269441) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_5fcbf30e99c908e2
  have hBridge3 : q11EdgeS005G014082E2AtanDown = N3.frac (34894760969) (549755813888) := by simp only [q11EdgeS005G014082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (34894760969 : Int) * (34894760969 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1217644343083645818961 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G014082E2AtanDown * q11EdgeS005G014082E2AtanDown) = N3.frac (1217644343083645818961) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G014082E2AtanDown ^ 2) = (q11EdgeS005G014082E2AtanDown * q11EdgeS005G014082E2AtanDown) := pow_two q11EdgeS005G014082E2AtanDown
  have hBridge10 : (q11EdgeS005G014082E2AtanDown ^ 2) = N3.frac (1217644343083645818961) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2198273992496161349839733186249682393810851081326776635969832843898103223075539269441 : Int) * (1217644343083645818961 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (2676715891510851745250603655622430860832065659249434061639227927202144696726129968837853577622108085670801 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G014082E2AtanP4 * (q11EdgeS005G014082E2AtanDown ^ 2)) = N3.frac (2676715891510851745250603655622430860832065659249434061639227927202144696726129968837853577622108085670801) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2676715891510851745250603655622430860832065659249434061639227927202144696726129968837853577622108085670801 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (2676715891510851745250603655622430860832065659249434061639227927202144696726129968837853577622108085670801 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G014082E2AtanP4 * (q11EdgeS005G014082E2AtanDown ^ 2)) = q11EdgeS005G014082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G014082E2AtanDown ^ 2) 4 q11EdgeS005G014082E2AtanP4 q11EdgeS005G014082E2AtanP5 q11EdgeS005G014082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_a8440907e9db5e40 : q11EdgeS005G014082E2AtanP6 = N3.frac (3259287963340286443587423080453915966554943664545537361063762469106889081530588659391458809825438974169215211733937098689857761) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G014082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082E2AtanP6_exact : (q11EdgeS005G014082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G014082E2AtanP6 := by
  have hBridge1 : q11EdgeS005G014082E2AtanP6 = N3.frac (3259287963340286443587423080453915966554943664545537361063762469106889081530588659391458809825438974169215211733937098689857761) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_a8440907e9db5e40
  have hBridge2 : q11EdgeS005G014082E2AtanP5 = N3.frac (2676715891510851745250603655622430860832065659249434061639227927202144696726129968837853577622108085670801) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_51893b3cd11f1329
  have hBridge3 : q11EdgeS005G014082E2AtanDown = N3.frac (34894760969) (549755813888) := by simp only [q11EdgeS005G014082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (34894760969 : Int) * (34894760969 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1217644343083645818961 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G014082E2AtanDown * q11EdgeS005G014082E2AtanDown) = N3.frac (1217644343083645818961) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G014082E2AtanDown ^ 2) = (q11EdgeS005G014082E2AtanDown * q11EdgeS005G014082E2AtanDown) := pow_two q11EdgeS005G014082E2AtanDown
  have hBridge10 : (q11EdgeS005G014082E2AtanDown ^ 2) = N3.frac (1217644343083645818961) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2676715891510851745250603655622430860832065659249434061639227927202144696726129968837853577622108085670801 : Int) * (1217644343083645818961 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (3259287963340286443587423080453915966554943664545537361063762469106889081530588659391458809825438974169215211733937098689857761 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G014082E2AtanP5 * (q11EdgeS005G014082E2AtanDown ^ 2)) = N3.frac (3259287963340286443587423080453915966554943664545537361063762469106889081530588659391458809825438974169215211733937098689857761) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3259287963340286443587423080453915966554943664545537361063762469106889081530588659391458809825438974169215211733937098689857761 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (3259287963340286443587423080453915966554943664545537361063762469106889081530588659391458809825438974169215211733937098689857761 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G014082E2AtanP5 * (q11EdgeS005G014082E2AtanDown ^ 2)) = q11EdgeS005G014082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G014082E2AtanDown ^ 2) 5 q11EdgeS005G014082E2AtanP5 q11EdgeS005G014082E2AtanP6 q11EdgeS005G014082E2AtanP5_exact hBridge19
def q11EdgeS005G014082E2AtanSeries : QI := ⟨((1196361889780821933138573187414575527129907164582063773192065791764602223596291343436183972237928701638488110094349698669573936658516108028902262190932753231 : Rat) / (45045 * 2 ^ 507)), ((1196361889797988146527554886834617237162505631909808637280772327207306883147701625828090712436214156039635084782030699439189556514541663871427910968184669361 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS005G014082E2AtanShifted : QI := ⟨((1272347881982788147943288072396219991027793339054826062909614440663840514209928808646634776982632473435573094579293915239217743750019410522517376578756906133650891833680927 : Rat) / (4295825958251953125 * 2 ^ 507)), ((1272347881984425245626990091520386953554214477432409143408938396341454527957336861513610628479924388448191229846094796236184097763834420268835025777894967685112222198979553 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS005G014082E2AtanPositive : QI := ⟨((1554968155425303383520100805435838444020179176612015485239472532207448933246850351939588339745159516762584749889971255327564585763964907783789946387463301863653026791760927 : Rat) / (4295825958251953125 * 2 ^ 507)), ((1554968155426940481212802451020740374230605694011424689018313006498588939025647251222328982920860157686135313215171816058348181640971198255120424646727670027058154979646433 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS005G014082E2AtanValue : QI := ⟨((-237468962625 : Rat) / 274877906944), ((-474937925249 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_65b30bc15b2d0220 : q11EdgeS005G014082E2AtanSeries.lo = N3.frac (1196361889780821933138573187414575527129907164582063773192065791764602223596291343436183972237928701638488110094349698669573936658516108028902262190932753231) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G014082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f381936929480477 : q11EdgeS005G014082E2AtanSeries.hi = N3.frac (1196361889797988146527554886834617237162505631909808637280772327207306883147701625828090712436214156039635084782030699439189556514541663871427910968184669361) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G014082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082E2AtanSeries_exact : atser q11EdgeS005G014082E2AtanRatio = q11EdgeS005G014082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G014082E2AtanRatio q11EdgeS005G014082E2AtanDown q11EdgeS005G014082E2AtanUp q11EdgeS005G014082E2AtanH0 q11EdgeS005G014082E2AtanP6 q11EdgeS005G014082E2AtanSeries
    q11EdgeS005G014082E2AtanDown_exact q11EdgeS005G014082E2AtanUp_exact q11EdgeS005G014082E2AtanH0_exact q11EdgeS005G014082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G014082E2AtanDown = N3.frac (34894760969) (549755813888) := by simp only [q11EdgeS005G014082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G014082E2AtanUp = N3.frac (69789521939) (1099511627776) := by simp only [q11EdgeS005G014082E2AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G014082E2AtanH0 = N3.frac (8726082773048333549053621805317727611779358475602452213381883301803186174747129972806768144640563594689865504736034598037) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_97266f96ff331b0c
  have hBridge7 : q11EdgeS005G014082E2AtanP6 = N3.frac (3259287963340286443587423080453915966554943664545537361063762469106889081530588659391458809825438974169215211733937098689857761) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_a8440907e9db5e40
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 549755813888 ≤ (34894760969 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G014082E2AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (34894760969 : Int) * (8726082773048333549053621805317727611779358475602452213381883301803186174747129972806768144640563594689865504736034598037 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (304494572561230274678009569060288358111291942774311788256205800931474668250406564419867644432636085058146254474522464739415111617853 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G014082E2AtanDown * q11EdgeS005G014082E2AtanH0) = N3.frac (304494572561230274678009569060288358111291942774311788256205800931474668250406564419867644432636085058146254474522464739415111617853) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (34894760969 : Int) * (3259287963340286443587423080453915966554943664545537361063762469106889081530588659391458809825438974169215211733937098689857761 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (113732074409898130256974231247113053672947357579577446229979038927278141411205843931327112169067921619131330171774459084063949634704530409 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G014082E2AtanDown * q11EdgeS005G014082E2AtanP6) = N3.frac (113732074409898130256974231247113053672947357579577446229979038927278141411205843931327112169067921619131330171774459084063949634704530409) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (113732074409898130256974231247113053672947357579577446229979038927278141411205843931327112169067921619131330171774459084063949634704530409 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (113732074409898130256974231247113053672947357579577446229979038927278141411205843931327112169067921619131330171774459084063949634704530409 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G014082E2AtanDown * q11EdgeS005G014082E2AtanP6) / (13 : Rat)) = N3.frac (113732074409898130256974231247113053672947357579577446229979038927278141411205843931327112169067921619131330171774459084063949634704530409) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((304494572561230274678009569060288358111291942774311788256205800931474668250406564419867644432636085058146254474522464739415111617853 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (113732074409898130256974231247113053672947357579577446229979038927278141411205843931327112169067921619131330171774459084063949634704530409 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1196361889780821933138573187414575527129907164582063773192065791764602223596291343436183972237928701638488110094349698669573936658516108028902262190932753231 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G014082E2AtanDown * q11EdgeS005G014082E2AtanH0) - ((q11EdgeS005G014082E2AtanDown * q11EdgeS005G014082E2AtanP6) / (13 : Rat))) = N3.frac (1196361889780821933138573187414575527129907164582063773192065791764602223596291343436183972237928701638488110094349698669573936658516108028902262190932753231) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((304494572561230274678009569060288358111291942774311788256205800931474668250406564419867644432636085058146254474522464739415111617853 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (113732074409898130256974231247113053672947357579577446229979038927278141411205843931327112169067921619131330171774459084063949634704530409 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1196361889780822721301848848008618207961329707075525726717253818236304597351031109473703951894427145735375441735046519249692027055517560592073230693328487601 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G014082E2AtanDown * q11EdgeS005G014082E2AtanH0) + ((q11EdgeS005G014082E2AtanDown * q11EdgeS005G014082E2AtanP6) / (13 : Rat))) = N3.frac (1196361889780822721301848848008618207961329707075525726717253818236304597351031109473703951894427145735375441735046519249692027055517560592073230693328487601) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((69789521939 : Int) * 549755813888 - (34894760969 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge43 : (q11EdgeS005G014082E2AtanUp - q11EdgeS005G014082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((1196361889780822721301848848008618207961329707075525726717253818236304597351031109473703951894427145735375441735046519249692027055517560592073230693328487601 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1196361889797988146527554886834617237162505631909808637280772327207306883147701625828090712436214156039635084782030699439189556514541663871427910968184669361 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G014082E2AtanDown * q11EdgeS005G014082E2AtanH0) + ((q11EdgeS005G014082E2AtanDown * q11EdgeS005G014082E2AtanP6) / (13 : Rat))) + (q11EdgeS005G014082E2AtanUp - q11EdgeS005G014082E2AtanDown)) = N3.frac (1196361889797988146527554886834617237162505631909808637280772327207306883147701625828090712436214156039635084782030699439189556514541663871427910968184669361) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G014082E2AtanSeries.lo = N3.frac (1196361889780821933138573187414575527129907164582063773192065791764602223596291343436183972237928701638488110094349698669573936658516108028902262190932753231) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_65b30bc15b2d0220
  have hBridge52 : q11EdgeS005G014082E2AtanSeries.hi = N3.frac (1196361889797988146527554886834617237162505631909808637280772327207306883147701625828090712436214156039635084782030699439189556514541663871427910968184669361) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f381936929480477
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (1196361889780821933138573187414575527129907164582063773192065791764602223596291343436183972237928701638488110094349698669573936658516108028902262190932753231 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1196361889780821933138573187414575527129907164582063773192065791764602223596291343436183972237928701638488110094349698669573936658516108028902262190932753231 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G014082E2AtanDown * q11EdgeS005G014082E2AtanH0) - ((q11EdgeS005G014082E2AtanDown * q11EdgeS005G014082E2AtanP6) / (13 : Rat))) = q11EdgeS005G014082E2AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (1196361889797988146527554886834617237162505631909808637280772327207306883147701625828090712436214156039635084782030699439189556514541663871427910968184669361 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1196361889797988146527554886834617237162505631909808637280772327207306883147701625828090712436214156039635084782030699439189556514541663871427910968184669361 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G014082E2AtanDown * q11EdgeS005G014082E2AtanH0) + ((q11EdgeS005G014082E2AtanDown * q11EdgeS005G014082E2AtanP6) / (13 : Rat))) + (q11EdgeS005G014082E2AtanUp - q11EdgeS005G014082E2AtanDown)) = q11EdgeS005G014082E2AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_8c2eb1d044da9c7d : q11EdgeS005G014082E2AtanShifted.lo = N3.frac (1272347881982788147943288072396219991027793339054826062909614440663840514209928808646634776982632473435573094579293915239217743750019410522517376578756906133650891833680927) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G014082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f5085b13956b86eb : q11EdgeS005G014082E2AtanShifted.hi = N3.frac (1272347881984425245626990091520386953554214477432409143408938396341454527957336861513610628479924388448191229846094796236184097763834420268835025777894967685112222198979553) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G014082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082E2AtanShifted_exact : atanS q11EdgeS005G014082E2AtanReduced = q11EdgeS005G014082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G014082E2AtanReduced q11EdgeS005G014082E2AtanRatio q11EdgeS005G014082E2AtanIndex q11EdgeS005G014082E2AtanSeries q11EdgeS005G014082E2AtanShifted
    q11EdgeS005G014082E2AtanIndex_exact q11EdgeS005G014082E2AtanRatio_exact q11EdgeS005G014082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G014082E2AtanSeries.lo = N3.frac (1196361889780821933138573187414575527129907164582063773192065791764602223596291343436183972237928701638488110094349698669573936658516108028902262190932753231) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_65b30bc15b2d0220
  have hBridge9 : q11EdgeS005G014082E2AtanSeries.hi = N3.frac (1196361889797988146527554886834617237162505631909808637280772327207306883147701625828090712436214156039635084782030699439189556514541663871427910968184669361) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f381936929480477
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((643501108793284386802 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (1196361889780821933138573187414575527129907164582063773192065791764602223596291343436183972237928701638488110094349698669573936658516108028902262190932753231 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (1272347881982788147943288072396219991027793339054826062909614440663840514209928808646634776982632473435573094579293915239217743750019410522517376578756906133650891833680927 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS005G014082E2AtanSeries.lo) = N3.frac (1272347881982788147943288072396219991027793339054826062909614440663840514209928808646634776982632473435573094579293915239217743750019410522517376578756906133650891833680927) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((643501108793284386803 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (1196361889797988146527554886834617237162505631909808637280772327207306883147701625828090712436214156039635084782030699439189556514541663871427910968184669361 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (1272347881984425245626990091520386953554214477432409143408938396341454527957336861513610628479924388448191229846094796236184097763834420268835025777894967685112222198979553 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS005G014082E2AtanSeries.hi) = N3.frac (1272347881984425245626990091520386953554214477432409143408938396341454527957336861513610628479924388448191229846094796236184097763834420268835025777894967685112222198979553) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G014082E2AtanShifted.lo = N3.frac (1272347881982788147943288072396219991027793339054826062909614440663840514209928808646634776982632473435573094579293915239217743750019410522517376578756906133650891833680927) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8c2eb1d044da9c7d
  have hBridge21 : q11EdgeS005G014082E2AtanShifted.hi = N3.frac (1272347881984425245626990091520386953554214477432409143408938396341454527957336861513610628479924388448191229846094796236184097763834420268835025777894967685112222198979553) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f5085b13956b86eb
  have hInt22 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (1272347881982788147943288072396219991027793339054826062909614440663840514209928808646634776982632473435573094579293915239217743750019410522517376578756906133650891833680927 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (1272347881982788147943288072396219991027793339054826062909614440663840514209928808646634776982632473435573094579293915239217743750019410522517376578756906133650891833680927 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS005G014082E2AtanSeries.lo) = q11EdgeS005G014082E2AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (1272347881984425245626990091520386953554214477432409143408938396341454527957336861513610628479924388448191229846094796236184097763834420268835025777894967685112222198979553 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (1272347881984425245626990091520386953554214477432409143408938396341454527957336861513610628479924388448191229846094796236184097763834420268835025777894967685112222198979553 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS005G014082E2AtanSeries.hi) = q11EdgeS005G014082E2AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G014082E2AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_3fb219ca639e9aae : q11EdgeS005G014082E2AtanPositive.lo = N3.frac (1554968155425303383520100805435838444020179176612015485239472532207448933246850351939588339745159516762584749889971255327564585763964907783789946387463301863653026791760927) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G014082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ae8e71738fba0266 : q11EdgeS005G014082E2AtanPositive.hi = N3.frac (1554968155426940481212802451020740374230605694011424689018313006498588939025647251222328982920860157686135313215171816058348181640971198255120424646727670027058154979646433) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G014082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082E2AtanPositive_exact : atanP q11EdgeS005G014082E2AtanMagnitude = q11EdgeS005G014082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G014082E2AtanMagnitude q11EdgeS005G014082E2AtanReduced q11EdgeS005G014082E2AtanShifted q11EdgeS005G014082E2AtanPositive
    q11EdgeS005G014082E2AtanReduced_exact q11EdgeS005G014082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G014082E2AtanMagnitude = N3.frac (289788882484077450751) (247518587368750000000) := by simp only [q11EdgeS005G014082E2AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (247518587368750000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 247518587368750000000 < (289788882484077450751 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G014082E2AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G014082E2AtanShifted.lo = N3.frac (1272347881982788147943288072396219991027793339054826062909614440663840514209928808646634776982632473435573094579293915239217743750019410522517376578756906133650891833680927) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8c2eb1d044da9c7d
  have hBridge24 : q11EdgeS005G014082E2AtanShifted.hi = N3.frac (1272347881984425245626990091520386953554214477432409143408938396341454527957336861513610628479924388448191229846094796236184097763834420268835025777894967685112222198979553) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f5085b13956b86eb
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (1272347881984425245626990091520386953554214477432409143408938396341454527957336861513610628479924388448191229846094796236184097763834420268835025777894967685112222198979553 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (1554968155425303383520100805435838444020179176612015485239472532207448933246850351939588339745159516762584749889971255327564585763964907783789946387463301863653026791760927 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G014082E2AtanShifted.hi) = N3.frac (1554968155425303383520100805435838444020179176612015485239472532207448933246850351939588339745159516762584749889971255327564585763964907783789946387463301863653026791760927) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (1272347881982788147943288072396219991027793339054826062909614440663840514209928808646634776982632473435573094579293915239217743750019410522517376578756906133650891833680927 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (1554968155426940481212802451020740374230605694011424689018313006498588939025647251222328982920860157686135313215171816058348181640971198255120424646727670027058154979646433 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G014082E2AtanShifted.lo) = N3.frac (1554968155426940481212802451020740374230605694011424689018313006498588939025647251222328982920860157686135313215171816058348181640971198255120424646727670027058154979646433) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G014082E2AtanPositive.lo = N3.frac (1554968155425303383520100805435838444020179176612015485239472532207448933246850351939588339745159516762584749889971255327564585763964907783789946387463301863653026791760927) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3fb219ca639e9aae
  have hBridge46 : q11EdgeS005G014082E2AtanPositive.hi = N3.frac (1554968155426940481212802451020740374230605694011424689018313006498588939025647251222328982920860157686135313215171816058348181640971198255120424646727670027058154979646433) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ae8e71738fba0266
  have hInt47 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (1554968155425303383520100805435838444020179176612015485239472532207448933246850351939588339745159516762584749889971255327564585763964907783789946387463301863653026791760927 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (1554968155425303383520100805435838444020179176612015485239472532207448933246850351939588339745159516762584749889971255327564585763964907783789946387463301863653026791760927 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G014082E2AtanShifted.hi) = q11EdgeS005G014082E2AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (1554968155426940481212802451020740374230605694011424689018313006498588939025647251222328982920860157686135313215171816058348181640971198255120424646727670027058154979646433 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (1554968155426940481212802451020740374230605694011424689018313006498588939025647251222328982920860157686135313215171816058348181640971198255120424646727670027058154979646433 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G014082E2AtanShifted.lo) = q11EdgeS005G014082E2AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G014082E2AtanValue_exact : atanI q11EdgeS005G014082E2AtanArgument = q11EdgeS005G014082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G014082E2AtanArgument q11EdgeS005G014082E2AtanMagnitude q11EdgeS005G014082E2AtanPositive q11EdgeS005G014082E2AtanValue
    q11EdgeS005G014082E2AtanMagnitude_exact q11EdgeS005G014082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G014082E2AtanArgument = N3.frac (-289788882484077450751) (247518587368750000000) := by simp only [q11EdgeS005G014082E2AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (247518587368750000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-289788882484077450751 : Int) * 1 < (0 : Int) * 247518587368750000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G014082E2AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G014082E2AtanPositive.lo = N3.frac (1554968155425303383520100805435838444020179176612015485239472532207448933246850351939588339745159516762584749889971255327564585763964907783789946387463301863653026791760927) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3fb219ca639e9aae
  have hBridge10 : q11EdgeS005G014082E2AtanPositive.hi = N3.frac (1554968155426940481212802451020740374230605694011424689018313006498588939025647251222328982920860157686135313215171816058348181640971198255120424646727670027058154979646433) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ae8e71738fba0266
  have hBridge11 : (-q11EdgeS005G014082E2AtanPositive.hi) = N3.frac (-1554968155426940481212802451020740374230605694011424689018313006498588939025647251222328982920860157686135313215171816058348181640971198255120424646727670027058154979646433) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (1554968155426940481212802451020740374230605694011424689018313006498588939025647251222328982920860157686135313215171816058348181640971198255120424646727670027058154979646433) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)))
  have hInt12 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : (-949875850500 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) ≤ (-1554968155426940481212802451020740374230605694011424689018313006498588939025647251222328982920860157686135313215171816058348181640971198255120424646727670027058154979646433 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1266960045167759413852621042743799143500761970980711828955630101563981650222524311394436253906569332795316957331059989884265081757013955724259805057482053713670303217876992 rfl
  have hInt14 : (-1554968155426940481212802451020740374230605694011424689018313006498588939025647251222328982920860157686135313215171816058348181640971198255120424646727670027058154979646433 : Int) * 1099511627776 < ((-949875850500 : Int)+1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 532965246979234122948454761621425512402541751724486577322139181588976685459220870792049357773366613968131415307196155118300730268247366664499759459893946286329696782123007 rfl
  have hBridge15 : (rdn (-q11EdgeS005G014082E2AtanPositive.hi)) = N3.frac (-949875850500) 1099511627776 := root129_rdn_cert (-949875850500 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G014082E2AtanPositive.lo) = N3.frac (-1554968155425303383520100805435838444020179176612015485239472532207448933246850351939588339745159516762584749889971255327564585763964907783789946387463301863653026791760927) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (1554968155425303383520100805435838444020179176612015485239472532207448933246850351939588339745159516762584749889971255327564585763964907783789946387463301863653026791760927) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)))
  have hInt17 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((-949875850498 : Int)-1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) < (-1554968155425303383520100805435838444020179176612015485239472532207448933246850351939588339745159516762584749889971255327564585763964907783789946387463301863653026791760927 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1267042701951486049220910133368984840656658235864493616361088306970048631808470569755748313366193241164904355464619459607447995655805044619844632201830102521604168795291647 rfl
  have hInt19 : (-1554968155425303383520100805435838444020179176612015485239472532207448933246850351939588339745159516762584749889971255327564585763964907783789946387463301863653026791760927 : Int) * 1099511627776 ≤ (-949875850498 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 532882590195507487580165670996239815246645486840704789916680976182909703873274612430737298313742705598544017173636685395117816369456277768914932315545897478395831204708352 rfl
  have hBridge20 : (rup (-q11EdgeS005G014082E2AtanPositive.lo)) = N3.frac (-949875850498) 1099511627776 := root129_rup_cert (-949875850498 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G014082E2AtanValue.lo = N3.frac (-237468962625) (274877906944) := by simp only [q11EdgeS005G014082E2AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G014082E2AtanValue.hi = N3.frac (-474937925249) (549755813888) := by simp only [q11EdgeS005G014082E2AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-949875850500 : Int) * 274877906944 = (-237468962625 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G014082E2AtanPositive.hi)) = q11EdgeS005G014082E2AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-949875850498 : Int) * 549755813888 = (-474937925249 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G014082E2AtanPositive.lo)) = q11EdgeS005G014082E2AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G014082E2 : EV := ⟨⟨((-354229665765 : Rat) / 1099511627776), ((-88557416327 : Rat) / 274877906944)⟩, ⟨((1132960511507 : Rat) / 2199023255552), ((283240128055 : Rat) / 549755813888)⟩, ⟨((-237468962625 : Rat) / 274877906944), ((-474937925249 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS005G014082E2AtU_exact : edge q11EdgeS005G014082E2U q11EdgeS005G014082Y = q11EdgeS005G014082E2 := by
  refine q11Edge082_exact q11EdgeS005G014082E2U q11EdgeS005G014082Y q11EdgeS005G014082E2LogArgument q11EdgeS005G014082E2AtanArgument q11EdgeS005G014082E2LogValue q11EdgeS005G014082E2AtanValue q11EdgeS005G014082E2
    q11EdgeS005G014082E2LogArgument_exact q11EdgeS005G014082E2AtanArgument_exact q11EdgeS005G014082E2LogValue_exact q11EdgeS005G014082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G014082E2U = N3.frac (-289788882484077450751) (227664057987200005000) := by simp only [q11EdgeS005G014082E2U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (227664057987200005000 : Int) := by decide +kernel
  have hInt17 : 0 < (1 : Int) := by decide +kernel
  have hInt18 : (-289788882484077450751 : Int) * 1 < (0 : Int) * 227664057987200005000 := by decide +kernel
  have hBridge19 : q11EdgeS005G014082E2U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (45532811597440001 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 45532811597440001 ≤ (49503717473750000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G014082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G014082E2LogValue.lo = N3.frac (1132960511507) (1099511627776) := by simp only [q11EdgeS005G014082E2LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G014082E2LogValue.hi = N3.frac (283240128055) (274877906944) := by simp only [q11EdgeS005G014082E2LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (1132960511507 : Int) * (2199023255552 : Int) = (1132960511507 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082E2LogValue.lo) = N3.frac (1132960511507) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (283240128055 : Int) * (549755813888 : Int) = (283240128055 : Int) * 2 * 274877906944 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082E2LogValue.hi) = N3.frac (283240128055) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G014082E2AtanValue.lo = N3.frac (-237468962625) (274877906944) := by simp only [q11EdgeS005G014082E2AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G014082E2AtanValue.hi = N3.frac (-474937925249) (549755813888) := by simp only [q11EdgeS005G014082E2AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((283240128055 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-266515685833 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082E2LogValue.hi) - (1 : Rat)) = N3.frac (-266515685833) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (227664057987200005000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (125159639491797965835012669440000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-289788882484077450751 : Int) * (-266515685833 : Int) * (125159639491797965835012669440000 : Int) = (77233282762022542489193045910583 : Int) * 227664057987200005000 * 549755813888 := by decide +kernel
  have hBridge47 : (q11EdgeS005G014082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082E2LogValue.hi) - (1 : Rat))) = N3.frac (77233282762022542489193045910583) (125159639491797965835012669440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (45532811597440001 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (782247746823737286468829184 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (49503717473750000 : Int) * (-237468962625 : Int) * (782247746823737286468829184 : Int) = (-734724777160781135537109375 : Int) * 45532811597440001 * 274877906944 := by decide +kernel
  have hBridge52 : (q11EdgeS005G014082Y * q11EdgeS005G014082E2AtanValue.lo) = N3.frac (-734724777160781135537109375) (782247746823737286468829184) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (125159639491797965835012669440000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (782247746823737286468829184 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (125159639491797965835012669440000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((77233282762022542489193045910583 : Int) * 782247746823737286468829184 + (-734724777160781135537109375 : Int) * 125159639491797965835012669440000) * (125159639491797965835012669440000 : Int) = (-40322681583702439196744454089417 : Int) * 125159639491797965835012669440000 * 782247746823737286468829184 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G014082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS005G014082Y * q11EdgeS005G014082E2AtanValue.lo)) = N3.frac (-40322681583702439196744454089417) (125159639491797965835012669440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((1132960511507 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1066062744045 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082E2LogValue.lo) - (1 : Rat)) = N3.frac (-1066062744045) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (227664057987200005000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (100127711593438372668010135552000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-289788882484077450751 : Int) * (-1066062744045 : Int) * (100127711593438372668010135552000 : Int) = (61786626250941928633583881205559 : Int) * 227664057987200005000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G014082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082E2LogValue.lo) - (1 : Rat))) = N3.frac (61786626250941928633583881205559) (100127711593438372668010135552000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (45532811597440001 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (1564495493647474572937658368 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (49503717473750000 : Int) * (-474937925249 : Int) * (1564495493647474572937658368 : Int) = (-1469449554318468288732109375 : Int) * 45532811597440001 * 549755813888 := by decide +kernel
  have hBridge72 : (q11EdgeS005G014082Y * q11EdgeS005G014082E2AtanValue.hi) = N3.frac (-1469449554318468288732109375) (1564495493647474572937658368) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (100127711593438372668010135552000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1564495493647474572937658368 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (100127711593438372668010135552000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((61786626250941928633583881205559 : Int) * 1564495493647474572937658368 + (-1469449554318468288732109375 : Int) * 100127711593438372668010135552000) * (100127711593438372668010135552000 : Int) = (-32258145225440041845271118794441 : Int) * 100127711593438372668010135552000 * 1564495493647474572937658368 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G014082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS005G014082Y * q11EdgeS005G014082E2AtanValue.hi)) = N3.frac (-32258145225440041845271118794441) (100127711593438372668010135552000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (125159639491797965835012669440000 : Nat) := by decide +kernel
  have hInt79 : (-354229665765 : Int) * 125159639491797965835012669440000 ≤ (-40322681583702439196744454089417 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (-40322681583702439196744454089417 : Int) * 1099511627776 < ((-354229665765 : Int)+1) * 125159639491797965835012669440000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G014082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS005G014082Y * q11EdgeS005G014082E2AtanValue.lo))) = N3.frac (-354229665765) 1099511627776 := root129_rdn_cert (-354229665765 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (100127711593438372668010135552000 : Nat) := by decide +kernel
  have hInt83 : ((-354229665308 : Int)-1) * 100127711593438372668010135552000 < (-32258145225440041845271118794441 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (-32258145225440041845271118794441 : Int) * 1099511627776 ≤ (-354229665308 : Int) * 100127711593438372668010135552000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G014082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS005G014082Y * q11EdgeS005G014082E2AtanValue.hi))) = N3.frac (-354229665308) 1099511627776 := root129_rup_cert (-354229665308 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G014082E2.g.lo = N3.frac (-354229665765) (1099511627776) := by simp only [q11EdgeS005G014082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (-354229665765 : Int) * 1099511627776 = (-354229665765 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G014082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS005G014082Y * q11EdgeS005G014082E2AtanValue.lo))) = q11EdgeS005G014082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G014082E2.g.hi = N3.frac (-88557416327) (274877906944) := by simp only [q11EdgeS005G014082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (-354229665308 : Int) * 274877906944 = (-88557416327 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G014082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS005G014082Y * q11EdgeS005G014082E2AtanValue.hi))) = q11EdgeS005G014082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G014082E2.l.lo = N3.frac (1132960511507) (2199023255552) := by simp only [q11EdgeS005G014082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (1132960511507 : Int) * 2199023255552 = (1132960511507 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082E2LogValue.lo) = q11EdgeS005G014082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G014082E2.l.hi = N3.frac (283240128055) (549755813888) := by simp only [q11EdgeS005G014082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (283240128055 : Int) * 549755813888 = (283240128055 : Int) * 549755813888 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082E2LogValue.hi) = q11EdgeS005G014082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G014082E2.a.lo = N3.frac (-237468962625) (274877906944) := by simp only [q11EdgeS005G014082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-237468962625 : Int) * 274877906944 = (-237468962625 : Int) * 274877906944 := by decide +kernel
  have hBridge110 : q11EdgeS005G014082E2AtanValue.lo = q11EdgeS005G014082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G014082E2.a.hi = N3.frac (-474937925249) (549755813888) := by simp only [q11EdgeS005G014082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-474937925249 : Int) * 549755813888 = (-474937925249 : Int) * 549755813888 := by decide +kernel
  have hBridge115 : q11EdgeS005G014082E2AtanValue.hi = q11EdgeS005G014082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G014082E2_exact : edge (q11EdgeS005G014082X - 2) q11EdgeS005G014082Y = q11EdgeS005G014082E2 := by
  rw [q11EdgeS005G014082E2U_exact]
  exact q11EdgeS005G014082E2AtU_exact

end Li2Lean.P0.Q11Data
end
