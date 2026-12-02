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

def q11EdgeS005G014082F00U : Rat := ((279371262483922561749 : Rat) / 227664057987200005000)
def q11EdgeS005G014082F00LogArgument : Rat := ((139313753394882284854839722745714717939001 : Rat) / 51830923299199166392004419872000025000000)
def q11EdgeS005G014082F00AtanArgument : Rat := ((279371262483922561749 : Rat) / 247518587368750000000)
theorem q11EdgeS005G014082F00U_exact : q11EdgeS005G014082X + frequencyEdge 0 = q11EdgeS005G014082F00U := by
  have hBridge1 : q11EdgeS005G014082X = N3.frac (165539233490322559249) (227664057987200005000) := by simp only [q11EdgeS005G014082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (227664057987200005000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (227664057987200005000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((165539233490322559249 : Int) * 2 + (1 : Int) * 227664057987200005000) * (227664057987200005000 : Int) = (279371262483922561749 : Int) * 227664057987200005000 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeS005G014082X + frequencyEdge 0) = N3.frac (279371262483922561749) (227664057987200005000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G014082F00U = N3.frac (279371262483922561749) (227664057987200005000) := by simp only [q11EdgeS005G014082F00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (227664057987200005000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (227664057987200005000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (279371262483922561749 : Int) * 227664057987200005000 = (279371262483922561749 : Int) * 227664057987200005000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G014082X + frequencyEdge 0) = q11EdgeS005G014082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G014082F00LogArgument_exact : q11EdgeS005G014082F00U ^ 2 + q11EdgeS005G014082Y ^ 2 = q11EdgeS005G014082F00LogArgument := by
  have hBridge1 : q11EdgeS005G014082F00U = N3.frac (279371262483922561749) (227664057987200005000) := by simp only [q11EdgeS005G014082F00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (227664057987200005000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (227664057987200005000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (51830923299199166392004419872000025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (279371262483922561749 : Int) * (279371262483922561749 : Int) * (51830923299199166392004419872000025000000 : Int) = (78048302301860757806363160245714717939001 : Int) * 227664057987200005000 * 227664057987200005000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G014082F00U * q11EdgeS005G014082F00U) = N3.frac (78048302301860757806363160245714717939001) (51830923299199166392004419872000025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082F00U ^ 2) = (q11EdgeS005G014082F00U * q11EdgeS005G014082F00U) := pow_two q11EdgeS005G014082F00U
  have hBridge8 : (q11EdgeS005G014082F00U ^ 2) = N3.frac (78048302301860757806363160245714717939001) (51830923299199166392004419872000025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((78048302301860757806363160245714717939001 : Int) * 2073236931967966655680176794880001 + (2450618043720861081939062500000000 : Int) * 51830923299199166392004419872000025000000) * (51830923299199166392004419872000025000000 : Int) = (139313753394882284854839722745714717939001 : Int) * 51830923299199166392004419872000025000000 * 2073236931967966655680176794880001 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G014082F00U ^ 2) + (q11EdgeS005G014082Y ^ 2)) = N3.frac (139313753394882284854839722745714717939001) (51830923299199166392004419872000025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G014082F00LogArgument = N3.frac (139313753394882284854839722745714717939001) (51830923299199166392004419872000025000000) := by simp only [q11EdgeS005G014082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (51830923299199166392004419872000025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (51830923299199166392004419872000025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (139313753394882284854839722745714717939001 : Int) * 51830923299199166392004419872000025000000 = (139313753394882284854839722745714717939001 : Int) * 51830923299199166392004419872000025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G014082F00U ^ 2) + (q11EdgeS005G014082Y ^ 2)) = q11EdgeS005G014082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G014082F00AtanArgument_exact : q11EdgeS005G014082F00U / q11EdgeS005G014082Y = q11EdgeS005G014082F00AtanArgument := by
  have hBridge1 : q11EdgeS005G014082F00U = N3.frac (279371262483922561749) (227664057987200005000) := by simp only [q11EdgeS005G014082F00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G014082Y = N3.frac (49503717473750000) (45532811597440001) := by simp only [q11EdgeS005G014082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (227664057987200005000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (45532811597440001 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (247518587368750000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (49503717473750000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (279371262483922561749 : Int) * 45532811597440001 * (247518587368750000000 : Int) = (279371262483922561749 : Int) * 227664057987200005000 * (49503717473750000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G014082F00U / q11EdgeS005G014082Y) = N3.frac (279371262483922561749) (247518587368750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G014082F00AtanArgument = N3.frac (279371262483922561749) (247518587368750000000) := by simp only [q11EdgeS005G014082F00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (247518587368750000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (247518587368750000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (279371262483922561749 : Int) * 247518587368750000000 = (279371262483922561749 : Int) * 247518587368750000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G014082F00U / q11EdgeS005G014082Y) = q11EdgeS005G014082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G014082F00LogK : Int := 2
def q11EdgeS005G014082F00LogDown : Rat := ((738830615087 : Rat) / 1099511627776)
def q11EdgeS005G014082F00LogUp : Rat := ((46176913443 : Rat) / 68719476736)
def q11EdgeS005G014082F00LogY : Rat := ((-360681012689 : Rat) / 1838342242863)
theorem q11EdgeS005G014082F00LogK_exact : logRed q11EdgeS005G014082F00LogArgument = q11EdgeS005G014082F00LogK := by
  have hBridge1 : q11EdgeS005G014082F00LogArgument = N3.frac (139313753394882284854839722745714717939001) (51830923299199166392004419872000025000000) := by simp only [q11EdgeS005G014082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (51830923299199166392004419872000025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-648943323571518741811060034672271938999 : Int) * 139313753394882284854839722745714717939001 + (1744262389952345806037150217554316262851 : Int) * 51830923299199166392004419872000025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G014082F00LogArgument.num = (139313753394882284854839722745714717939001 : Int) ∧ q11EdgeS005G014082F00LogArgument.den = (51830923299199166392004419872000025000000 : Nat) := N3.canonical hInt2 (-648943323571518741811060034672271938999) (1744262389952345806037150217554316262851) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 136 ≤ 139313753394882284854839722745714717939001 := by decide +kernel
  have hInt6 : (139313753394882284854839722745714717939001 : Nat) < 2 ^ (136 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 139313753394882284854839722745714717939001 = 136 := N3.log2 hInt5 hInt6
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
  have hInt21 : (139313753394882284854839722745714717939001 : Int) * 1 * (103661846598398332784008839744000050000000 : Int) = (139313753394882284854839722745714717939001 : Int) * 51830923299199166392004419872000025000000 * (2 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G014082F00LogArgument / pow2z (1 : Int)) = N3.frac (139313753394882284854839722745714717939001) (103661846598398332784008839744000050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (4 : Int) * 103661846598398332784008839744000050000000 < (139313753394882284854839722745714717939001 : Int) * 3 := by decide +kernel
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS005G014082F00LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (136 : Int) - 135 = 1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G014082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G014082F00LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 139313753394882284854839722745714717939001 : Int) - (Nat.log2 51830923299199166392004419872000025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS005G014082F00LogArgument (1) he hBridge42
theorem q11EdgeS005G014082F00LogDown_exact : rdn (q11EdgeS005G014082F00LogArgument / pow2z q11EdgeS005G014082F00LogK) = q11EdgeS005G014082F00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G014082F00LogK = pow2z (2 : Int) := by simp only [q11EdgeS005G014082F00LogK]
  have hBridge8 : pow2z q11EdgeS005G014082F00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G014082F00LogArgument = N3.frac (139313753394882284854839722745714717939001) (51830923299199166392004419872000025000000) := by simp only [q11EdgeS005G014082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (51830923299199166392004419872000025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (207323693196796665568017679488000100000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (139313753394882284854839722745714717939001 : Int) * 1 * (207323693196796665568017679488000100000000 : Int) = (139313753394882284854839722745714717939001 : Int) * 51830923299199166392004419872000025000000 * (4 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G014082F00LogArgument / pow2z q11EdgeS005G014082F00LogK) = N3.frac (139313753394882284854839722745714717939001) (207323693196796665568017679488000100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (207323693196796665568017679488000100000000 : Nat) := by decide +kernel
  have hInt17 : (738830615087 : Int) * 207323693196796665568017679488000100000000 ≤ (139313753394882284854839722745714717939001 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (139313753394882284854839722745714717939001 : Int) * 1099511627776 < ((738830615087 : Int)+1) * 207323693196796665568017679488000100000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G014082F00LogArgument / pow2z q11EdgeS005G014082F00LogK)) = N3.frac (738830615087) 1099511627776 := root129_rdn_cert (738830615087 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G014082F00LogDown = N3.frac (738830615087) (1099511627776) := by simp only [q11EdgeS005G014082F00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (738830615087 : Int) * 1099511627776 = (738830615087 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G014082F00LogArgument / pow2z q11EdgeS005G014082F00LogK)) = q11EdgeS005G014082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G014082F00LogUp_exact : rup (q11EdgeS005G014082F00LogArgument / pow2z q11EdgeS005G014082F00LogK) = q11EdgeS005G014082F00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G014082F00LogK = pow2z (2 : Int) := by simp only [q11EdgeS005G014082F00LogK]
  have hBridge8 : pow2z q11EdgeS005G014082F00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G014082F00LogArgument = N3.frac (139313753394882284854839722745714717939001) (51830923299199166392004419872000025000000) := by simp only [q11EdgeS005G014082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (51830923299199166392004419872000025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (207323693196796665568017679488000100000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (139313753394882284854839722745714717939001 : Int) * 1 * (207323693196796665568017679488000100000000 : Int) = (139313753394882284854839722745714717939001 : Int) * 51830923299199166392004419872000025000000 * (4 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G014082F00LogArgument / pow2z q11EdgeS005G014082F00LogK) = N3.frac (139313753394882284854839722745714717939001) (207323693196796665568017679488000100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (207323693196796665568017679488000100000000 : Nat) := by decide +kernel
  have hInt17 : ((738830615088 : Int)-1) * 207323693196796665568017679488000100000000 < (139313753394882284854839722745714717939001 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (139313753394882284854839722745714717939001 : Int) * 1099511627776 ≤ (738830615088 : Int) * 207323693196796665568017679488000100000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G014082F00LogArgument / pow2z q11EdgeS005G014082F00LogK)) = N3.frac (738830615088) 1099511627776 := root129_rup_cert (738830615088 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G014082F00LogUp = N3.frac (46176913443) (68719476736) := by simp only [q11EdgeS005G014082F00LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (738830615088 : Int) * 68719476736 = (46176913443 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G014082F00LogArgument / pow2z q11EdgeS005G014082F00LogK)) = q11EdgeS005G014082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G014082F00LogY_exact : logCoordinate q11EdgeS005G014082F00LogDown = q11EdgeS005G014082F00LogY := by
  have hBridge1 : q11EdgeS005G014082F00LogDown = N3.frac (738830615087) (1099511627776) := by simp only [q11EdgeS005G014082F00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((738830615087 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-360681012689 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G014082F00LogDown - (1 : Rat)) = N3.frac (-360681012689) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((738830615087 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1838342242863 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G014082F00LogDown + (1 : Rat)) = N3.frac (1838342242863) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1838342242863 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1838342242863 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-360681012689 : Int) * 1099511627776 * (1838342242863 : Int) = (-360681012689 : Int) * 1099511627776 * (1838342242863 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G014082F00LogDown - (1 : Rat)) / (q11EdgeS005G014082F00LogDown + (1 : Rat))) = N3.frac (-360681012689) (1838342242863) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G014082F00LogDown = ((q11EdgeS005G014082F00LogDown - (1 : Rat)) / (q11EdgeS005G014082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G014082F00LogDown = N3.frac (-360681012689) (1838342242863) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G014082F00LogY = N3.frac (-360681012689) (1838342242863) := by simp only [q11EdgeS005G014082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1838342242863 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1838342242863 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-360681012689 : Int) * 1838342242863 = (-360681012689 : Int) * 1838342242863 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G014082F00LogDown = q11EdgeS005G014082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G014082F00LogH0 : Rat := ((24563720959683739284366004476919619995639705190177630189705724465471384936573223298710169375242296117710584731341842668562964 : Rat) / 24245232782349898620113912401025240714139712332441725894221574228034820352708313716941723438890976428682492206482605605916695)
def q11EdgeS005G014082F00LogH1 : Rat := ((2448199216861550926606219300278410151993732623449998727276936834706176099748379240934068020551220189 : Rat) / 7174202392517425760358792164952277221749315252938801020120350474814959984241919889433106314866057655)
def q11EdgeS005G014082F00LogH2 : Rat := ((436605989427185294680860377315578297490125968298334788378340649618697637024 : Rat) / 2122857735821427549744471601078556677191202215983182766404661738914291953495)
def q11EdgeS005G014082F00LogH3 : Rat := ((18501604907307980471897463290071613940748291384465 : Rat) / 125631386458712365325541774490737968201611970752971)
def q11EdgeS005G014082F00LogH4 : Rat := ((4260593484118831247766772 : Rat) / 37174524220840218018804459)
def q11EdgeS005G014082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G014082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G014082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G014082F00LogP1 : Rat := ((130090792914362579010721 : Rat) / 3379502201894565274436769)
def q11EdgeS005G014082F00LogP2 : Rat := ((16923614401087568993393468657201003419032939841 : Rat) / 11421035132610215029594706771885269836510179159361)
def q11EdgeS005G014082F00LogP3 : Rat := ((2201606416414407221666607164876200828308850803092672588624062087035361 : Rat) / 38597413378571409995354029110519212312567313017876050298266577071168944609)
def q11EdgeS005G014082F00LogP4 : Rat := ((286408724396698556556357228381302012985323322093216604373130900756463058676325717791125105281 : Rat) / 130440043500316832006523493908223222213623913689796382184006372269362908804398543444238296633928321)
def q11EdgeS005G014082F00LogP5 : Rat := ((37259138054357657298209403667753616273315005163805306709668126515481702357702633913939505532676895148820331952717601 : Rat) / 440822414224543611274798407291368012984358406044395016258574076873360370049242067580758607979835935066954403754229192834849)
def q11EdgeS005G014082F00LogP6 : Rat := ((4847070812797088252287606439655463665452996216210185604705188502854524009250287725822290306453839437045554910235715791243466487918064400321 : Rat) / 1489760319516323266482327551455901863247884461724316312039754598448254709631343869486706820061296956068186366031021456306992899523085462758910162881)
theorem q11EdgeS005G014082F00LogH6_exact : hsum (q11EdgeS005G014082F00LogY ^ 2) 6 0 = q11EdgeS005G014082F00LogH6 := by
  have hBridge1 : q11EdgeS005G014082F00LogY = N3.frac (-360681012689) (1838342242863) := by simp only [q11EdgeS005G014082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1838342242863 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1838342242863 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3379502201894565274436769 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-360681012689 : Int) * (-360681012689 : Int) * (3379502201894565274436769 : Int) = (130090792914362579010721 : Int) * 1838342242863 * 1838342242863 := by decide +kernel
  have hBridge6 : (q11EdgeS005G014082F00LogY * q11EdgeS005G014082F00LogY) = N3.frac (130090792914362579010721) (3379502201894565274436769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082F00LogY ^ 2) = (q11EdgeS005G014082F00LogY * q11EdgeS005G014082F00LogY) := pow_two q11EdgeS005G014082F00LogY
  have hBridge8 : (q11EdgeS005G014082F00LogY ^ 2) = N3.frac (130090792914362579010721) (3379502201894565274436769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G014082F00LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G014082F00LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G014082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G014082F00LogH5_exact : hsum (q11EdgeS005G014082F00LogY ^ 2) 5 1 = q11EdgeS005G014082F00LogH5 := by
  have hBridge1 : q11EdgeS005G014082F00LogY = N3.frac (-360681012689) (1838342242863) := by simp only [q11EdgeS005G014082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1838342242863 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1838342242863 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3379502201894565274436769 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-360681012689 : Int) * (-360681012689 : Int) * (3379502201894565274436769 : Int) = (130090792914362579010721 : Int) * 1838342242863 * 1838342242863 := by decide +kernel
  have hBridge6 : (q11EdgeS005G014082F00LogY * q11EdgeS005G014082F00LogY) = N3.frac (130090792914362579010721) (3379502201894565274436769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082F00LogY ^ 2) = (q11EdgeS005G014082F00LogY * q11EdgeS005G014082F00LogY) := pow_two q11EdgeS005G014082F00LogY
  have hBridge8 : (q11EdgeS005G014082F00LogY ^ 2) = N3.frac (130090792914362579010721) (3379502201894565274436769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G014082F00LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G014082F00LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G014082F00LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G014082F00LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3379502201894565274436769 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (130090792914362579010721 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3379502201894565274436769 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G014082F00LogY ^ 2) * q11EdgeS005G014082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G014082F00LogY ^ 2) * q11EdgeS005G014082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G014082F00LogY ^ 2) * q11EdgeS005G014082F00LogH6)) = q11EdgeS005G014082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G014082F00LogY ^ 2) 5 0 q11EdgeS005G014082F00LogH6 q11EdgeS005G014082F00LogH5 q11EdgeS005G014082F00LogH6_exact hBridge32
theorem q11EdgeS005G014082F00LogH4_exact : hsum (q11EdgeS005G014082F00LogY ^ 2) 4 2 = q11EdgeS005G014082F00LogH4 := by
  have hBridge1 : q11EdgeS005G014082F00LogY = N3.frac (-360681012689) (1838342242863) := by simp only [q11EdgeS005G014082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1838342242863 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1838342242863 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3379502201894565274436769 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-360681012689 : Int) * (-360681012689 : Int) * (3379502201894565274436769 : Int) = (130090792914362579010721 : Int) * 1838342242863 * 1838342242863 := by decide +kernel
  have hBridge6 : (q11EdgeS005G014082F00LogY * q11EdgeS005G014082F00LogY) = N3.frac (130090792914362579010721) (3379502201894565274436769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082F00LogY ^ 2) = (q11EdgeS005G014082F00LogY * q11EdgeS005G014082F00LogY) := pow_two q11EdgeS005G014082F00LogY
  have hBridge8 : (q11EdgeS005G014082F00LogY ^ 2) = N3.frac (130090792914362579010721) (3379502201894565274436769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G014082F00LogH4 = N3.frac (4260593484118831247766772) (37174524220840218018804459) := by simp only [q11EdgeS005G014082F00LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G014082F00LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G014082F00LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3379502201894565274436769 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (37174524220840218018804459 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (130090792914362579010721 : Int) * (1 : Int) * (37174524220840218018804459 : Int) = (130090792914362579010721 : Int) * 3379502201894565274436769 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G014082F00LogY ^ 2) * q11EdgeS005G014082F00LogH5) = N3.frac (130090792914362579010721) (37174524220840218018804459) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (37174524220840218018804459 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (37174524220840218018804459 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 37174524220840218018804459 + (130090792914362579010721 : Int) * 9) * (37174524220840218018804459 : Int) = (4260593484118831247766772 : Int) * 9 * 37174524220840218018804459 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G014082F00LogY ^ 2) * q11EdgeS005G014082F00LogH5)) = N3.frac (4260593484118831247766772) (37174524220840218018804459) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (37174524220840218018804459 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (37174524220840218018804459 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (4260593484118831247766772 : Int) * 37174524220840218018804459 = (4260593484118831247766772 : Int) * 37174524220840218018804459 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G014082F00LogY ^ 2) * q11EdgeS005G014082F00LogH5)) = q11EdgeS005G014082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G014082F00LogY ^ 2) 4 1 q11EdgeS005G014082F00LogH5 q11EdgeS005G014082F00LogH4 q11EdgeS005G014082F00LogH5_exact hBridge32
theorem q11EdgeS005G014082F00LogH3_exact : hsum (q11EdgeS005G014082F00LogY ^ 2) 3 3 = q11EdgeS005G014082F00LogH3 := by
  have hBridge1 : q11EdgeS005G014082F00LogY = N3.frac (-360681012689) (1838342242863) := by simp only [q11EdgeS005G014082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1838342242863 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1838342242863 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3379502201894565274436769 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-360681012689 : Int) * (-360681012689 : Int) * (3379502201894565274436769 : Int) = (130090792914362579010721 : Int) * 1838342242863 * 1838342242863 := by decide +kernel
  have hBridge6 : (q11EdgeS005G014082F00LogY * q11EdgeS005G014082F00LogY) = N3.frac (130090792914362579010721) (3379502201894565274436769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082F00LogY ^ 2) = (q11EdgeS005G014082F00LogY * q11EdgeS005G014082F00LogY) := pow_two q11EdgeS005G014082F00LogY
  have hBridge8 : (q11EdgeS005G014082F00LogY ^ 2) = N3.frac (130090792914362579010721) (3379502201894565274436769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G014082F00LogH3 = N3.frac (18501604907307980471897463290071613940748291384465) (125631386458712365325541774490737968201611970752971) := by simp only [q11EdgeS005G014082F00LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G014082F00LogH4 = N3.frac (4260593484118831247766772) (37174524220840218018804459) := by simp only [q11EdgeS005G014082F00LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3379502201894565274436769 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (37174524220840218018804459 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (125631386458712365325541774490737968201611970752971 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (130090792914362579010721 : Int) * (4260593484118831247766772 : Int) * (125631386458712365325541774490737968201611970752971 : Int) = (554263984634785425391495505680475626232295562612 : Int) * 3379502201894565274436769 * 37174524220840218018804459 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G014082F00LogY ^ 2) * q11EdgeS005G014082F00LogH4) = N3.frac (554263984634785425391495505680475626232295562612) (125631386458712365325541774490737968201611970752971) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (125631386458712365325541774490737968201611970752971 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (125631386458712365325541774490737968201611970752971 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 125631386458712365325541774490737968201611970752971 + (554263984634785425391495505680475626232295562612 : Int) * 7) * (125631386458712365325541774490737968201611970752971 : Int) = (18501604907307980471897463290071613940748291384465 : Int) * 7 * 125631386458712365325541774490737968201611970752971 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G014082F00LogY ^ 2) * q11EdgeS005G014082F00LogH4)) = N3.frac (18501604907307980471897463290071613940748291384465) (125631386458712365325541774490737968201611970752971) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (125631386458712365325541774490737968201611970752971 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (125631386458712365325541774490737968201611970752971 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (18501604907307980471897463290071613940748291384465 : Int) * 125631386458712365325541774490737968201611970752971 = (18501604907307980471897463290071613940748291384465 : Int) * 125631386458712365325541774490737968201611970752971 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G014082F00LogY ^ 2) * q11EdgeS005G014082F00LogH4)) = q11EdgeS005G014082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G014082F00LogY ^ 2) 3 2 q11EdgeS005G014082F00LogH4 q11EdgeS005G014082F00LogH3 q11EdgeS005G014082F00LogH4_exact hBridge32
theorem q11EdgeS005G014082F00LogH2_exact : hsum (q11EdgeS005G014082F00LogY ^ 2) 2 4 = q11EdgeS005G014082F00LogH2 := by
  have hBridge1 : q11EdgeS005G014082F00LogY = N3.frac (-360681012689) (1838342242863) := by simp only [q11EdgeS005G014082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1838342242863 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1838342242863 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3379502201894565274436769 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-360681012689 : Int) * (-360681012689 : Int) * (3379502201894565274436769 : Int) = (130090792914362579010721 : Int) * 1838342242863 * 1838342242863 := by decide +kernel
  have hBridge6 : (q11EdgeS005G014082F00LogY * q11EdgeS005G014082F00LogY) = N3.frac (130090792914362579010721) (3379502201894565274436769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082F00LogY ^ 2) = (q11EdgeS005G014082F00LogY * q11EdgeS005G014082F00LogY) := pow_two q11EdgeS005G014082F00LogY
  have hBridge8 : (q11EdgeS005G014082F00LogY ^ 2) = N3.frac (130090792914362579010721) (3379502201894565274436769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G014082F00LogH2 = N3.frac (436605989427185294680860377315578297490125968298334788378340649618697637024) (2122857735821427549744471601078556677191202215983182766404661738914291953495) := by simp only [q11EdgeS005G014082F00LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G014082F00LogH3 = N3.frac (18501604907307980471897463290071613940748291384465) (125631386458712365325541774490737968201611970752971) := by simp only [q11EdgeS005G014082F00LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3379502201894565274436769 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (125631386458712365325541774490737968201611970752971 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (424571547164285509948894320215711335438240443196636553280932347782858390699 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (130090792914362579010721 : Int) * (18501604907307980471897463290071613940748291384465 : Int) * (424571547164285509948894320215711335438240443196636553280932347782858390699 : Int) = (2406888452579956946393211419973392410377105020339647019481660367167849265 : Int) * 3379502201894565274436769 * 125631386458712365325541774490737968201611970752971 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G014082F00LogY ^ 2) * q11EdgeS005G014082F00LogH3) = N3.frac (2406888452579956946393211419973392410377105020339647019481660367167849265) (424571547164285509948894320215711335438240443196636553280932347782858390699) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (424571547164285509948894320215711335438240443196636553280932347782858390699 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2122857735821427549744471601078556677191202215983182766404661738914291953495 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 424571547164285509948894320215711335438240443196636553280932347782858390699 + (2406888452579956946393211419973392410377105020339647019481660367167849265 : Int) * 5) * (2122857735821427549744471601078556677191202215983182766404661738914291953495 : Int) = (436605989427185294680860377315578297490125968298334788378340649618697637024 : Int) * 5 * 424571547164285509948894320215711335438240443196636553280932347782858390699 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G014082F00LogY ^ 2) * q11EdgeS005G014082F00LogH3)) = N3.frac (436605989427185294680860377315578297490125968298334788378340649618697637024) (2122857735821427549744471601078556677191202215983182766404661738914291953495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2122857735821427549744471601078556677191202215983182766404661738914291953495 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2122857735821427549744471601078556677191202215983182766404661738914291953495 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (436605989427185294680860377315578297490125968298334788378340649618697637024 : Int) * 2122857735821427549744471601078556677191202215983182766404661738914291953495 = (436605989427185294680860377315578297490125968298334788378340649618697637024 : Int) * 2122857735821427549744471601078556677191202215983182766404661738914291953495 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G014082F00LogY ^ 2) * q11EdgeS005G014082F00LogH3)) = q11EdgeS005G014082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G014082F00LogY ^ 2) 2 3 q11EdgeS005G014082F00LogH3 q11EdgeS005G014082F00LogH2 q11EdgeS005G014082F00LogH3_exact hBridge32
theorem q11EdgeS005G014082F00LogH1_exact : hsum (q11EdgeS005G014082F00LogY ^ 2) 1 5 = q11EdgeS005G014082F00LogH1 := by
  have hBridge1 : q11EdgeS005G014082F00LogY = N3.frac (-360681012689) (1838342242863) := by simp only [q11EdgeS005G014082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1838342242863 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1838342242863 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3379502201894565274436769 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-360681012689 : Int) * (-360681012689 : Int) * (3379502201894565274436769 : Int) = (130090792914362579010721 : Int) * 1838342242863 * 1838342242863 := by decide +kernel
  have hBridge6 : (q11EdgeS005G014082F00LogY * q11EdgeS005G014082F00LogY) = N3.frac (130090792914362579010721) (3379502201894565274436769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082F00LogY ^ 2) = (q11EdgeS005G014082F00LogY * q11EdgeS005G014082F00LogY) := pow_two q11EdgeS005G014082F00LogY
  have hBridge8 : (q11EdgeS005G014082F00LogY ^ 2) = N3.frac (130090792914362579010721) (3379502201894565274436769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G014082F00LogH1 = N3.frac (2448199216861550926606219300278410151993732623449998727276936834706176099748379240934068020551220189) (7174202392517425760358792164952277221749315252938801020120350474814959984241919889433106314866057655) := by simp only [q11EdgeS005G014082F00LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G014082F00LogH2 = N3.frac (436605989427185294680860377315578297490125968298334788378340649618697637024) (2122857735821427549744471601078556677191202215983182766404661738914291953495) := by simp only [q11EdgeS005G014082F00LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3379502201894565274436769 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2122857735821427549744471601078556677191202215983182766404661738914291953495 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (7174202392517425760358792164952277221749315252938801020120350474814959984241919889433106314866057655 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (130090792914362579010721 : Int) * (436605989427185294680860377315578297490125968298334788378340649618697637024 : Int) * (7174202392517425760358792164952277221749315252938801020120350474814959984241919889433106314866057655 : Int) = (56798419355742339819955245294317744743960872470398387236820009767856105001072611123032582262534304 : Int) * 3379502201894565274436769 * 2122857735821427549744471601078556677191202215983182766404661738914291953495 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G014082F00LogY ^ 2) * q11EdgeS005G014082F00LogH2) = N3.frac (56798419355742339819955245294317744743960872470398387236820009767856105001072611123032582262534304) (7174202392517425760358792164952277221749315252938801020120350474814959984241919889433106314866057655) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (7174202392517425760358792164952277221749315252938801020120350474814959984241919889433106314866057655 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (7174202392517425760358792164952277221749315252938801020120350474814959984241919889433106314866057655 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 7174202392517425760358792164952277221749315252938801020120350474814959984241919889433106314866057655 + (56798419355742339819955245294317744743960872470398387236820009767856105001072611123032582262534304 : Int) * 3) * (7174202392517425760358792164952277221749315252938801020120350474814959984241919889433106314866057655 : Int) = (2448199216861550926606219300278410151993732623449998727276936834706176099748379240934068020551220189 : Int) * 3 * 7174202392517425760358792164952277221749315252938801020120350474814959984241919889433106314866057655 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G014082F00LogY ^ 2) * q11EdgeS005G014082F00LogH2)) = N3.frac (2448199216861550926606219300278410151993732623449998727276936834706176099748379240934068020551220189) (7174202392517425760358792164952277221749315252938801020120350474814959984241919889433106314866057655) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7174202392517425760358792164952277221749315252938801020120350474814959984241919889433106314866057655 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (7174202392517425760358792164952277221749315252938801020120350474814959984241919889433106314866057655 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2448199216861550926606219300278410151993732623449998727276936834706176099748379240934068020551220189 : Int) * 7174202392517425760358792164952277221749315252938801020120350474814959984241919889433106314866057655 = (2448199216861550926606219300278410151993732623449998727276936834706176099748379240934068020551220189 : Int) * 7174202392517425760358792164952277221749315252938801020120350474814959984241919889433106314866057655 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G014082F00LogY ^ 2) * q11EdgeS005G014082F00LogH2)) = q11EdgeS005G014082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G014082F00LogY ^ 2) 1 4 q11EdgeS005G014082F00LogH2 q11EdgeS005G014082F00LogH1 q11EdgeS005G014082F00LogH2_exact hBridge32
theorem q11EdgeS005G014082F00LogH0_exact : hsum (q11EdgeS005G014082F00LogY ^ 2) 0 6 = q11EdgeS005G014082F00LogH0 := by
  have hBridge1 : q11EdgeS005G014082F00LogY = N3.frac (-360681012689) (1838342242863) := by simp only [q11EdgeS005G014082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1838342242863 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1838342242863 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3379502201894565274436769 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-360681012689 : Int) * (-360681012689 : Int) * (3379502201894565274436769 : Int) = (130090792914362579010721 : Int) * 1838342242863 * 1838342242863 := by decide +kernel
  have hBridge6 : (q11EdgeS005G014082F00LogY * q11EdgeS005G014082F00LogY) = N3.frac (130090792914362579010721) (3379502201894565274436769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082F00LogY ^ 2) = (q11EdgeS005G014082F00LogY * q11EdgeS005G014082F00LogY) := pow_two q11EdgeS005G014082F00LogY
  have hBridge8 : (q11EdgeS005G014082F00LogY ^ 2) = N3.frac (130090792914362579010721) (3379502201894565274436769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G014082F00LogH0 = N3.frac (24563720959683739284366004476919619995639705190177630189705724465471384936573223298710169375242296117710584731341842668562964) (24245232782349898620113912401025240714139712332441725894221574228034820352708313716941723438890976428682492206482605605916695) := by simp only [q11EdgeS005G014082F00LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G014082F00LogH1 = N3.frac (2448199216861550926606219300278410151993732623449998727276936834706176099748379240934068020551220189) (7174202392517425760358792164952277221749315252938801020120350474814959984241919889433106314866057655) := by simp only [q11EdgeS005G014082F00LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3379502201894565274436769 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (7174202392517425760358792164952277221749315252938801020120350474814959984241919889433106314866057655 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (24245232782349898620113912401025240714139712332441725894221574228034820352708313716941723438890976428682492206482605605916695 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (130090792914362579010721 : Int) * (2448199216861550926606219300278410151993732623449998727276936834706176099748379240934068020551220189 : Int) * (24245232782349898620113912401025240714139712332441725894221574228034820352708313716941723438890976428682492206482605605916695 : Int) = (318488177333840664252092075894379281499992857735904295484150237436564583864909581768445936351319689028092524859237062646269 : Int) * 3379502201894565274436769 * 7174202392517425760358792164952277221749315252938801020120350474814959984241919889433106314866057655 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G014082F00LogY ^ 2) * q11EdgeS005G014082F00LogH1) = N3.frac (318488177333840664252092075894379281499992857735904295484150237436564583864909581768445936351319689028092524859237062646269) (24245232782349898620113912401025240714139712332441725894221574228034820352708313716941723438890976428682492206482605605916695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (24245232782349898620113912401025240714139712332441725894221574228034820352708313716941723438890976428682492206482605605916695 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (24245232782349898620113912401025240714139712332441725894221574228034820352708313716941723438890976428682492206482605605916695 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 24245232782349898620113912401025240714139712332441725894221574228034820352708313716941723438890976428682492206482605605916695 + (318488177333840664252092075894379281499992857735904295484150237436564583864909581768445936351319689028092524859237062646269 : Int) * 1) * (24245232782349898620113912401025240714139712332441725894221574228034820352708313716941723438890976428682492206482605605916695 : Int) = (24563720959683739284366004476919619995639705190177630189705724465471384936573223298710169375242296117710584731341842668562964 : Int) * 1 * 24245232782349898620113912401025240714139712332441725894221574228034820352708313716941723438890976428682492206482605605916695 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G014082F00LogY ^ 2) * q11EdgeS005G014082F00LogH1)) = N3.frac (24563720959683739284366004476919619995639705190177630189705724465471384936573223298710169375242296117710584731341842668562964) (24245232782349898620113912401025240714139712332441725894221574228034820352708313716941723438890976428682492206482605605916695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (24245232782349898620113912401025240714139712332441725894221574228034820352708313716941723438890976428682492206482605605916695 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (24245232782349898620113912401025240714139712332441725894221574228034820352708313716941723438890976428682492206482605605916695 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (24563720959683739284366004476919619995639705190177630189705724465471384936573223298710169375242296117710584731341842668562964 : Int) * 24245232782349898620113912401025240714139712332441725894221574228034820352708313716941723438890976428682492206482605605916695 = (24563720959683739284366004476919619995639705190177630189705724465471384936573223298710169375242296117710584731341842668562964 : Int) * 24245232782349898620113912401025240714139712332441725894221574228034820352708313716941723438890976428682492206482605605916695 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G014082F00LogY ^ 2) * q11EdgeS005G014082F00LogH1)) = q11EdgeS005G014082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G014082F00LogY ^ 2) 0 5 q11EdgeS005G014082F00LogH1 q11EdgeS005G014082F00LogH0 q11EdgeS005G014082F00LogH1_exact hBridge32
theorem q11EdgeS005G014082F00LogP0_exact : (q11EdgeS005G014082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G014082F00LogP0 := by
  have hBridge1 : q11EdgeS005G014082F00LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G014082F00LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G014082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G014082F00LogP1_exact : (q11EdgeS005G014082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G014082F00LogP1 := by
  have hBridge1 : q11EdgeS005G014082F00LogP1 = N3.frac (130090792914362579010721) (3379502201894565274436769) := by simp only [q11EdgeS005G014082F00LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G014082F00LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G014082F00LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G014082F00LogY = N3.frac (-360681012689) (1838342242863) := by simp only [q11EdgeS005G014082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1838342242863 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1838342242863 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3379502201894565274436769 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-360681012689 : Int) * (-360681012689 : Int) * (3379502201894565274436769 : Int) = (130090792914362579010721 : Int) * 1838342242863 * 1838342242863 := by decide +kernel
  have hBridge8 : (q11EdgeS005G014082F00LogY * q11EdgeS005G014082F00LogY) = N3.frac (130090792914362579010721) (3379502201894565274436769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G014082F00LogY ^ 2) = (q11EdgeS005G014082F00LogY * q11EdgeS005G014082F00LogY) := pow_two q11EdgeS005G014082F00LogY
  have hBridge10 : (q11EdgeS005G014082F00LogY ^ 2) = N3.frac (130090792914362579010721) (3379502201894565274436769) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3379502201894565274436769 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3379502201894565274436769 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (130090792914362579010721 : Int) * (3379502201894565274436769 : Int) = (130090792914362579010721 : Int) * 1 * 3379502201894565274436769 := by decide +kernel
  have hBridge15 : (q11EdgeS005G014082F00LogP0 * (q11EdgeS005G014082F00LogY ^ 2)) = N3.frac (130090792914362579010721) (3379502201894565274436769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3379502201894565274436769 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3379502201894565274436769 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (130090792914362579010721 : Int) * 3379502201894565274436769 = (130090792914362579010721 : Int) * 3379502201894565274436769 := by decide +kernel
  have hBridge19 : (q11EdgeS005G014082F00LogP0 * (q11EdgeS005G014082F00LogY ^ 2)) = q11EdgeS005G014082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G014082F00LogY ^ 2) 0 q11EdgeS005G014082F00LogP0 q11EdgeS005G014082F00LogP1 q11EdgeS005G014082F00LogP0_exact hBridge19
theorem q11EdgeS005G014082F00LogP2_exact : (q11EdgeS005G014082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G014082F00LogP2 := by
  have hBridge1 : q11EdgeS005G014082F00LogP2 = N3.frac (16923614401087568993393468657201003419032939841) (11421035132610215029594706771885269836510179159361) := by simp only [q11EdgeS005G014082F00LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G014082F00LogP1 = N3.frac (130090792914362579010721) (3379502201894565274436769) := by simp only [q11EdgeS005G014082F00LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G014082F00LogY = N3.frac (-360681012689) (1838342242863) := by simp only [q11EdgeS005G014082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1838342242863 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1838342242863 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3379502201894565274436769 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-360681012689 : Int) * (-360681012689 : Int) * (3379502201894565274436769 : Int) = (130090792914362579010721 : Int) * 1838342242863 * 1838342242863 := by decide +kernel
  have hBridge8 : (q11EdgeS005G014082F00LogY * q11EdgeS005G014082F00LogY) = N3.frac (130090792914362579010721) (3379502201894565274436769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G014082F00LogY ^ 2) = (q11EdgeS005G014082F00LogY * q11EdgeS005G014082F00LogY) := pow_two q11EdgeS005G014082F00LogY
  have hBridge10 : (q11EdgeS005G014082F00LogY ^ 2) = N3.frac (130090792914362579010721) (3379502201894565274436769) := hBridge9.trans hBridge8
  have hInt11 : (3379502201894565274436769 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3379502201894565274436769 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (11421035132610215029594706771885269836510179159361 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (130090792914362579010721 : Int) * (130090792914362579010721 : Int) * (11421035132610215029594706771885269836510179159361 : Int) = (16923614401087568993393468657201003419032939841 : Int) * 3379502201894565274436769 * 3379502201894565274436769 := by decide +kernel
  have hBridge15 : (q11EdgeS005G014082F00LogP1 * (q11EdgeS005G014082F00LogY ^ 2)) = N3.frac (16923614401087568993393468657201003419032939841) (11421035132610215029594706771885269836510179159361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11421035132610215029594706771885269836510179159361 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (11421035132610215029594706771885269836510179159361 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (16923614401087568993393468657201003419032939841 : Int) * 11421035132610215029594706771885269836510179159361 = (16923614401087568993393468657201003419032939841 : Int) * 11421035132610215029594706771885269836510179159361 := by decide +kernel
  have hBridge19 : (q11EdgeS005G014082F00LogP1 * (q11EdgeS005G014082F00LogY ^ 2)) = q11EdgeS005G014082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G014082F00LogY ^ 2) 1 q11EdgeS005G014082F00LogP1 q11EdgeS005G014082F00LogP2 q11EdgeS005G014082F00LogP1_exact hBridge19
theorem q11EdgeS005G014082F00LogP3_exact : (q11EdgeS005G014082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G014082F00LogP3 := by
  have hBridge1 : q11EdgeS005G014082F00LogP3 = N3.frac (2201606416414407221666607164876200828308850803092672588624062087035361) (38597413378571409995354029110519212312567313017876050298266577071168944609) := by simp only [q11EdgeS005G014082F00LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G014082F00LogP2 = N3.frac (16923614401087568993393468657201003419032939841) (11421035132610215029594706771885269836510179159361) := by simp only [q11EdgeS005G014082F00LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G014082F00LogY = N3.frac (-360681012689) (1838342242863) := by simp only [q11EdgeS005G014082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1838342242863 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1838342242863 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3379502201894565274436769 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-360681012689 : Int) * (-360681012689 : Int) * (3379502201894565274436769 : Int) = (130090792914362579010721 : Int) * 1838342242863 * 1838342242863 := by decide +kernel
  have hBridge8 : (q11EdgeS005G014082F00LogY * q11EdgeS005G014082F00LogY) = N3.frac (130090792914362579010721) (3379502201894565274436769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G014082F00LogY ^ 2) = (q11EdgeS005G014082F00LogY * q11EdgeS005G014082F00LogY) := pow_two q11EdgeS005G014082F00LogY
  have hBridge10 : (q11EdgeS005G014082F00LogY ^ 2) = N3.frac (130090792914362579010721) (3379502201894565274436769) := hBridge9.trans hBridge8
  have hInt11 : (11421035132610215029594706771885269836510179159361 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3379502201894565274436769 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (38597413378571409995354029110519212312567313017876050298266577071168944609 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (16923614401087568993393468657201003419032939841 : Int) * (130090792914362579010721 : Int) * (38597413378571409995354029110519212312567313017876050298266577071168944609 : Int) = (2201606416414407221666607164876200828308850803092672588624062087035361 : Int) * 11421035132610215029594706771885269836510179159361 * 3379502201894565274436769 := by decide +kernel
  have hBridge15 : (q11EdgeS005G014082F00LogP2 * (q11EdgeS005G014082F00LogY ^ 2)) = N3.frac (2201606416414407221666607164876200828308850803092672588624062087035361) (38597413378571409995354029110519212312567313017876050298266577071168944609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (38597413378571409995354029110519212312567313017876050298266577071168944609 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (38597413378571409995354029110519212312567313017876050298266577071168944609 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2201606416414407221666607164876200828308850803092672588624062087035361 : Int) * 38597413378571409995354029110519212312567313017876050298266577071168944609 = (2201606416414407221666607164876200828308850803092672588624062087035361 : Int) * 38597413378571409995354029110519212312567313017876050298266577071168944609 := by decide +kernel
  have hBridge19 : (q11EdgeS005G014082F00LogP2 * (q11EdgeS005G014082F00LogY ^ 2)) = q11EdgeS005G014082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G014082F00LogY ^ 2) 2 q11EdgeS005G014082F00LogP2 q11EdgeS005G014082F00LogP3 q11EdgeS005G014082F00LogP2_exact hBridge19
theorem q11EdgeS005G014082F00LogP4_exact : (q11EdgeS005G014082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G014082F00LogP4 := by
  have hBridge1 : q11EdgeS005G014082F00LogP4 = N3.frac (286408724396698556556357228381302012985323322093216604373130900756463058676325717791125105281) (130440043500316832006523493908223222213623913689796382184006372269362908804398543444238296633928321) := by simp only [q11EdgeS005G014082F00LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G014082F00LogP3 = N3.frac (2201606416414407221666607164876200828308850803092672588624062087035361) (38597413378571409995354029110519212312567313017876050298266577071168944609) := by simp only [q11EdgeS005G014082F00LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G014082F00LogY = N3.frac (-360681012689) (1838342242863) := by simp only [q11EdgeS005G014082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1838342242863 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1838342242863 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3379502201894565274436769 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-360681012689 : Int) * (-360681012689 : Int) * (3379502201894565274436769 : Int) = (130090792914362579010721 : Int) * 1838342242863 * 1838342242863 := by decide +kernel
  have hBridge8 : (q11EdgeS005G014082F00LogY * q11EdgeS005G014082F00LogY) = N3.frac (130090792914362579010721) (3379502201894565274436769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G014082F00LogY ^ 2) = (q11EdgeS005G014082F00LogY * q11EdgeS005G014082F00LogY) := pow_two q11EdgeS005G014082F00LogY
  have hBridge10 : (q11EdgeS005G014082F00LogY ^ 2) = N3.frac (130090792914362579010721) (3379502201894565274436769) := hBridge9.trans hBridge8
  have hInt11 : (38597413378571409995354029110519212312567313017876050298266577071168944609 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3379502201894565274436769 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (130440043500316832006523493908223222213623913689796382184006372269362908804398543444238296633928321 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2201606416414407221666607164876200828308850803092672588624062087035361 : Int) * (130090792914362579010721 : Int) * (130440043500316832006523493908223222213623913689796382184006372269362908804398543444238296633928321 : Int) = (286408724396698556556357228381302012985323322093216604373130900756463058676325717791125105281 : Int) * 38597413378571409995354029110519212312567313017876050298266577071168944609 * 3379502201894565274436769 := by decide +kernel
  have hBridge15 : (q11EdgeS005G014082F00LogP3 * (q11EdgeS005G014082F00LogY ^ 2)) = N3.frac (286408724396698556556357228381302012985323322093216604373130900756463058676325717791125105281) (130440043500316832006523493908223222213623913689796382184006372269362908804398543444238296633928321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (130440043500316832006523493908223222213623913689796382184006372269362908804398543444238296633928321 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (130440043500316832006523493908223222213623913689796382184006372269362908804398543444238296633928321 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (286408724396698556556357228381302012985323322093216604373130900756463058676325717791125105281 : Int) * 130440043500316832006523493908223222213623913689796382184006372269362908804398543444238296633928321 = (286408724396698556556357228381302012985323322093216604373130900756463058676325717791125105281 : Int) * 130440043500316832006523493908223222213623913689796382184006372269362908804398543444238296633928321 := by decide +kernel
  have hBridge19 : (q11EdgeS005G014082F00LogP3 * (q11EdgeS005G014082F00LogY ^ 2)) = q11EdgeS005G014082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G014082F00LogY ^ 2) 3 q11EdgeS005G014082F00LogP3 q11EdgeS005G014082F00LogP4 q11EdgeS005G014082F00LogP3_exact hBridge19
theorem q11EdgeS005G014082F00LogP5_exact : (q11EdgeS005G014082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G014082F00LogP5 := by
  have hBridge1 : q11EdgeS005G014082F00LogP5 = N3.frac (37259138054357657298209403667753616273315005163805306709668126515481702357702633913939505532676895148820331952717601) (440822414224543611274798407291368012984358406044395016258574076873360370049242067580758607979835935066954403754229192834849) := by simp only [q11EdgeS005G014082F00LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G014082F00LogP4 = N3.frac (286408724396698556556357228381302012985323322093216604373130900756463058676325717791125105281) (130440043500316832006523493908223222213623913689796382184006372269362908804398543444238296633928321) := by simp only [q11EdgeS005G014082F00LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G014082F00LogY = N3.frac (-360681012689) (1838342242863) := by simp only [q11EdgeS005G014082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1838342242863 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1838342242863 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3379502201894565274436769 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-360681012689 : Int) * (-360681012689 : Int) * (3379502201894565274436769 : Int) = (130090792914362579010721 : Int) * 1838342242863 * 1838342242863 := by decide +kernel
  have hBridge8 : (q11EdgeS005G014082F00LogY * q11EdgeS005G014082F00LogY) = N3.frac (130090792914362579010721) (3379502201894565274436769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G014082F00LogY ^ 2) = (q11EdgeS005G014082F00LogY * q11EdgeS005G014082F00LogY) := pow_two q11EdgeS005G014082F00LogY
  have hBridge10 : (q11EdgeS005G014082F00LogY ^ 2) = N3.frac (130090792914362579010721) (3379502201894565274436769) := hBridge9.trans hBridge8
  have hInt11 : (130440043500316832006523493908223222213623913689796382184006372269362908804398543444238296633928321 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3379502201894565274436769 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (440822414224543611274798407291368012984358406044395016258574076873360370049242067580758607979835935066954403754229192834849 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (286408724396698556556357228381302012985323322093216604373130900756463058676325717791125105281 : Int) * (130090792914362579010721 : Int) * (440822414224543611274798407291368012984358406044395016258574076873360370049242067580758607979835935066954403754229192834849 : Int) = (37259138054357657298209403667753616273315005163805306709668126515481702357702633913939505532676895148820331952717601 : Int) * 130440043500316832006523493908223222213623913689796382184006372269362908804398543444238296633928321 * 3379502201894565274436769 := by decide +kernel
  have hBridge15 : (q11EdgeS005G014082F00LogP4 * (q11EdgeS005G014082F00LogY ^ 2)) = N3.frac (37259138054357657298209403667753616273315005163805306709668126515481702357702633913939505532676895148820331952717601) (440822414224543611274798407291368012984358406044395016258574076873360370049242067580758607979835935066954403754229192834849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (440822414224543611274798407291368012984358406044395016258574076873360370049242067580758607979835935066954403754229192834849 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (440822414224543611274798407291368012984358406044395016258574076873360370049242067580758607979835935066954403754229192834849 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (37259138054357657298209403667753616273315005163805306709668126515481702357702633913939505532676895148820331952717601 : Int) * 440822414224543611274798407291368012984358406044395016258574076873360370049242067580758607979835935066954403754229192834849 = (37259138054357657298209403667753616273315005163805306709668126515481702357702633913939505532676895148820331952717601 : Int) * 440822414224543611274798407291368012984358406044395016258574076873360370049242067580758607979835935066954403754229192834849 := by decide +kernel
  have hBridge19 : (q11EdgeS005G014082F00LogP4 * (q11EdgeS005G014082F00LogY ^ 2)) = q11EdgeS005G014082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G014082F00LogY ^ 2) 4 q11EdgeS005G014082F00LogP4 q11EdgeS005G014082F00LogP5 q11EdgeS005G014082F00LogP4_exact hBridge19
theorem q11EdgeS005G014082F00LogP6_exact : (q11EdgeS005G014082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G014082F00LogP6 := by
  have hBridge1 : q11EdgeS005G014082F00LogP6 = N3.frac (4847070812797088252287606439655463665452996216210185604705188502854524009250287725822290306453839437045554910235715791243466487918064400321) (1489760319516323266482327551455901863247884461724316312039754598448254709631343869486706820061296956068186366031021456306992899523085462758910162881) := by simp only [q11EdgeS005G014082F00LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G014082F00LogP5 = N3.frac (37259138054357657298209403667753616273315005163805306709668126515481702357702633913939505532676895148820331952717601) (440822414224543611274798407291368012984358406044395016258574076873360370049242067580758607979835935066954403754229192834849) := by simp only [q11EdgeS005G014082F00LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G014082F00LogY = N3.frac (-360681012689) (1838342242863) := by simp only [q11EdgeS005G014082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1838342242863 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1838342242863 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3379502201894565274436769 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-360681012689 : Int) * (-360681012689 : Int) * (3379502201894565274436769 : Int) = (130090792914362579010721 : Int) * 1838342242863 * 1838342242863 := by decide +kernel
  have hBridge8 : (q11EdgeS005G014082F00LogY * q11EdgeS005G014082F00LogY) = N3.frac (130090792914362579010721) (3379502201894565274436769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G014082F00LogY ^ 2) = (q11EdgeS005G014082F00LogY * q11EdgeS005G014082F00LogY) := pow_two q11EdgeS005G014082F00LogY
  have hBridge10 : (q11EdgeS005G014082F00LogY ^ 2) = N3.frac (130090792914362579010721) (3379502201894565274436769) := hBridge9.trans hBridge8
  have hInt11 : (440822414224543611274798407291368012984358406044395016258574076873360370049242067580758607979835935066954403754229192834849 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3379502201894565274436769 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1489760319516323266482327551455901863247884461724316312039754598448254709631343869486706820061296956068186366031021456306992899523085462758910162881 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (37259138054357657298209403667753616273315005163805306709668126515481702357702633913939505532676895148820331952717601 : Int) * (130090792914362579010721 : Int) * (1489760319516323266482327551455901863247884461724316312039754598448254709631343869486706820061296956068186366031021456306992899523085462758910162881 : Int) = (4847070812797088252287606439655463665452996216210185604705188502854524009250287725822290306453839437045554910235715791243466487918064400321 : Int) * 440822414224543611274798407291368012984358406044395016258574076873360370049242067580758607979835935066954403754229192834849 * 3379502201894565274436769 := by decide +kernel
  have hBridge15 : (q11EdgeS005G014082F00LogP5 * (q11EdgeS005G014082F00LogY ^ 2)) = N3.frac (4847070812797088252287606439655463665452996216210185604705188502854524009250287725822290306453839437045554910235715791243466487918064400321) (1489760319516323266482327551455901863247884461724316312039754598448254709631343869486706820061296956068186366031021456306992899523085462758910162881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1489760319516323266482327551455901863247884461724316312039754598448254709631343869486706820061296956068186366031021456306992899523085462758910162881 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1489760319516323266482327551455901863247884461724316312039754598448254709631343869486706820061296956068186366031021456306992899523085462758910162881 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (4847070812797088252287606439655463665452996216210185604705188502854524009250287725822290306453839437045554910235715791243466487918064400321 : Int) * 1489760319516323266482327551455901863247884461724316312039754598448254709631343869486706820061296956068186366031021456306992899523085462758910162881 = (4847070812797088252287606439655463665452996216210185604705188502854524009250287725822290306453839437045554910235715791243466487918064400321 : Int) * 1489760319516323266482327551455901863247884461724316312039754598448254709631343869486706820061296956068186366031021456306992899523085462758910162881 := by decide +kernel
  have hBridge19 : (q11EdgeS005G014082F00LogP5 * (q11EdgeS005G014082F00LogY ^ 2)) = q11EdgeS005G014082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G014082F00LogY ^ 2) 5 q11EdgeS005G014082F00LogP5 q11EdgeS005G014082F00LogP6 q11EdgeS005G014082F00LogP5_exact hBridge19
def q11EdgeS005G014082F00LogPositive : QI := ⟨((1087132952967 : Rat) / 1099511627776), ((1087132955889 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G014082F00LogPositive_exact : logPos q11EdgeS005G014082F00LogArgument q11EdgeS005G014082F00LogK = q11EdgeS005G014082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G014082F00LogArgument q11EdgeS005G014082F00LogK q11EdgeS005G014082F00LogDown q11EdgeS005G014082F00LogUp q11EdgeS005G014082F00LogY q11EdgeS005G014082F00LogH0 q11EdgeS005G014082F00LogP6 q11EdgeS005G014082F00LogPositive
    q11EdgeS005G014082F00LogDown_exact q11EdgeS005G014082F00LogUp_exact q11EdgeS005G014082F00LogY_exact q11EdgeS005G014082F00LogH0_exact q11EdgeS005G014082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G014082F00LogDown = N3.frac (738830615087) (1099511627776) := by simp only [q11EdgeS005G014082F00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G014082F00LogUp = N3.frac (46176913443) (68719476736) := by simp only [q11EdgeS005G014082F00LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G014082F00LogY = N3.frac (-360681012689) (1838342242863) := by simp only [q11EdgeS005G014082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G014082F00LogH0 = N3.frac (24563720959683739284366004476919619995639705190177630189705724465471384936573223298710169375242296117710584731341842668562964) (24245232782349898620113912401025240714139712332441725894221574228034820352708313716941723438890976428682492206482605605916695) := by simp only [q11EdgeS005G014082F00LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G014082F00LogP6 = N3.frac (4847070812797088252287606439655463665452996216210185604705188502854524009250287725822290306453839437045554910235715791243466487918064400321) (1489760319516323266482327551455901863247884461724316312039754598448254709631343869486706820061296956068186366031021456306992899523085462758910162881) := by simp only [q11EdgeS005G014082F00LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (738830615087 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G014082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1838342242863 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-360681012689 : Int) * 1 < (0 : Int) * 1838342242863 := by decide +kernel
  have hBridge16 : q11EdgeS005G014082F00LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G014082F00LogY) = N3.frac (360681012689) (1838342242863) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-360681012689) (1838342242863))
  have hInt18 : (1838342242863 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (24245232782349898620113912401025240714139712332441725894221574228034820352708313716941723438890976428682492206482605605916695 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (44571035611840646548940878527850650515106062606758543457629953057848169460059082174829275987715494929236238486965750897777154189436297785 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-360681012689 : Int) * (24563720959683739284366004476919619995639705190177630189705724465471384936573223298710169375242296117710584731341842668562964 : Int) * (44571035611840646548940878527850650515106062606758543457629953057848169460059082174829275987715494929236238486965750897777154189436297785 : Int) = (-8859667751148746026251382640060076267280382632370676992617199883106622332674570212779713037765105808481466849114716811536600039879450196 : Int) * 1838342242863 * 24245232782349898620113912401025240714139712332441725894221574228034820352708313716941723438890976428682492206482605605916695 := by decide +kernel
  have hBridge22 : (q11EdgeS005G014082F00LogY * q11EdgeS005G014082F00LogH0) = N3.frac (-8859667751148746026251382640060076267280382632370676992617199883106622332674570212779713037765105808481466849114716811536600039879450196) (44571035611840646548940878527850650515106062606758543457629953057848169460059082174829275987715494929236238486965750897777154189436297785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (44571035611840646548940878527850650515106062606758543457629953057848169460059082174829275987715494929236238486965750897777154189436297785 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (44571035611840646548940878527850650515106062606758543457629953057848169460059082174829275987715494929236238486965750897777154189436297785 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-8859667751148746026251382640060076267280382632370676992617199883106622332674570212779713037765105808481466849114716811536600039879450196 : Int) * (44571035611840646548940878527850650515106062606758543457629953057848169460059082174829275987715494929236238486965750897777154189436297785 : Int) = (-17719335502297492052502765280120152534560765264741353985234399766213244665349140425559426075530211616962933698229433623073200079758900392 : Int) * 1 * 44571035611840646548940878527850650515106062606758543457629953057848169460059082174829275987715494929236238486965750897777154189436297785 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G014082F00LogY * q11EdgeS005G014082F00LogH0)) = N3.frac (-17719335502297492052502765280120152534560765264741353985234399766213244665349140425559426075530211616962933698229433623073200079758900392) (44571035611840646548940878527850650515106062606758543457629953057848169460059082174829275987715494929236238486965750897777154189436297785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1838342242863 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1489760319516323266482327551455901863247884461724316312039754598448254709631343869486706820061296956068186366031021456306992899523085462758910162881 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2738689327107937225044472463296061672321536631106167125460419038931482502351587496916997764155203209359064502090145459422273883980284532654245168668182189768303 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (360681012689 : Int) * (4847070812797088252287606439655463665452996216210185604705188502854524009250287725822290306453839437045554910235715791243466487918064400321 : Int) * (2738689327107937225044472463296061672321536631106167125460419038931482502351587496916997764155203209359064502090145459422273883980284532654245168668182189768303 : Int) = (1748246409334948131505599011538810403107430579191974941581717232502209486901458180614210442981118960585796407249774463282482411417121651164497776673169 : Int) * 1838342242863 * 1489760319516323266482327551455901863247884461724316312039754598448254709631343869486706820061296956068186366031021456306992899523085462758910162881 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G014082F00LogY) * q11EdgeS005G014082F00LogP6) = N3.frac (1748246409334948131505599011538810403107430579191974941581717232502209486901458180614210442981118960585796407249774463282482411417121651164497776673169) (2738689327107937225044472463296061672321536631106167125460419038931482502351587496916997764155203209359064502090145459422273883980284532654245168668182189768303) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1838342242863 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1838342242863 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (3379502201894565274436769 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-360681012689 : Int) * (-360681012689 : Int) * (3379502201894565274436769 : Int) = (130090792914362579010721 : Int) * 1838342242863 * 1838342242863 := by decide +kernel
  have hBridge37 : (q11EdgeS005G014082F00LogY * q11EdgeS005G014082F00LogY) = N3.frac (130090792914362579010721) (3379502201894565274436769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G014082F00LogY ^ 2) = (q11EdgeS005G014082F00LogY * q11EdgeS005G014082F00LogY) := pow_two q11EdgeS005G014082F00LogY
  have hBridge39 : (q11EdgeS005G014082F00LogY ^ 2) = N3.frac (130090792914362579010721) (3379502201894565274436769) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (3379502201894565274436769 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (3379502201894565274436769 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 3379502201894565274436769 - (130090792914362579010721 : Int) * 1) * (3379502201894565274436769 : Int) = (3249411408980202695426048 : Int) * 1 * 3379502201894565274436769 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G014082F00LogY ^ 2)) = N3.frac (3249411408980202695426048) (3379502201894565274436769) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2738689327107937225044472463296061672321536631106167125460419038931482502351587496916997764155203209359064502090145459422273883980284532654245168668182189768303 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (3379502201894565274436769 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (2633266029585052836706925404438326032973758541305586249842361661483710690881741360342843708290483025671010263008465031140383981864071261750478034323281570430976 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (3249411408980202695426048 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1748246409334948131505599011538810403107430579191974941581717232502209486901458180614210442981118960585796407249774463282482411417121651164497776673169 : Int) * 3379502201894565274436769 * (2633266029585052836706925404438326032973758541305586249842361661483710690881741360342843708290483025671010263008465031140383981864071261750478034323281570430976 : Int) = (1748246409334948131505599011538810403107430579191974941581717232502209486901458180614210442981118960585796407249774463282482411417121651164497776673169 : Int) * 2738689327107937225044472463296061672321536631106167125460419038931482502351587496916997764155203209359064502090145459422273883980284532654245168668182189768303 * (3249411408980202695426048 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G014082F00LogY) * q11EdgeS005G014082F00LogP6) / ((1 : Rat) - (q11EdgeS005G014082F00LogY ^ 2))) = N3.frac (1748246409334948131505599011538810403107430579191974941581717232502209486901458180614210442981118960585796407249774463282482411417121651164497776673169) (2633266029585052836706925404438326032973758541305586249842361661483710690881741360342843708290483025671010263008465031140383981864071261750478034323281570430976) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (2633266029585052836706925404438326032973758541305586249842361661483710690881741360342843708290483025671010263008465031140383981864071261750478034323281570430976 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (1316633014792526418353462702219163016486879270652793124921180830741855345440870680171421854145241512835505131504232515570191990932035630875239017161640785215488 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (1748246409334948131505599011538810403107430579191974941581717232502209486901458180614210442981118960585796407249774463282482411417121651164497776673169 : Int) * (1316633014792526418353462702219163016486879270652793124921180830741855345440870680171421854145241512835505131504232515570191990932035630875239017161640785215488 : Int) = (1748246409334948131505599011538810403107430579191974941581717232502209486901458180614210442981118960585796407249774463282482411417121651164497776673169 : Int) * 1 * 2633266029585052836706925404438326032973758541305586249842361661483710690881741360342843708290483025671010263008465031140383981864071261750478034323281570430976 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G014082F00LogY) * q11EdgeS005G014082F00LogP6) / ((1 : Rat) - (q11EdgeS005G014082F00LogY ^ 2)))) = N3.frac (1748246409334948131505599011538810403107430579191974941581717232502209486901458180614210442981118960585796407249774463282482411417121651164497776673169) (1316633014792526418353462702219163016486879270652793124921180830741855345440870680171421854145241512835505131504232515570191990932035630875239017161640785215488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS005G014082F00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS005G014082F00LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS005G014082F00LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G014082F00LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((46176913443 : Int) * 1099511627776 - (738830615087 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := by decide +kernel
  have hBridge71 : (q11EdgeS005G014082F00LogUp - q11EdgeS005G014082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (738830615087 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (738830615087 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 1099511627776 * (738830615087 : Int) = (1 : Int) * 1099511627776 * (738830615087 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G014082F00LogUp - q11EdgeS005G014082F00LogDown) / q11EdgeS005G014082F00LogDown) = N3.frac (1) (738830615087) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (44571035611840646548940878527850650515106062606758543457629953057848169460059082174829275987715494929236238486965750897777154189436297785 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (1316633014792526418353462702219163016486879270652793124921180830741855345440870680171421854145241512835505131504232515570191990932035630875239017161640785215488 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (72414815813588953009440448622053965906778359885903621870664945690802043999247887409428201977988283205952782232732788356360559501261959698138145943890243186851840 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-17719335502297492052502765280120152534560765264741353985234399766213244665349140425559426075530211616962933698229433623073200079758900392 : Int) * 1316633014792526418353462702219163016486879270652793124921180830741855345440870680171421854145241512835505131504232515570191990932035630875239017161640785215488 - (1748246409334948131505599011538810403107430579191974941581717232502209486901458180614210442981118960585796407249774463282482411417121651164497776673169 : Int) * 44571035611840646548940878527850650515106062606758543457629953057848169460059082174829275987715494929236238486965750897777154189436297785) * (72414815813588953009440448622053965906778359885903621870664945690802043999247887409428201977988283205952782232732788356360559501261959698138145943890243186851840 : Int) = (-28788705566510263166273291386035882221140955421265116510455287151071509495887210339116197381786577453326649039053413369381325430615682357940416713075415934129703 : Int) * 44571035611840646548940878527850650515106062606758543457629953057848169460059082174829275987715494929236238486965750897777154189436297785 * 1316633014792526418353462702219163016486879270652793124921180830741855345440870680171421854145241512835505131504232515570191990932035630875239017161640785215488 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G014082F00LogY * q11EdgeS005G014082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS005G014082F00LogY) * q11EdgeS005G014082F00LogP6) / ((1 : Rat) - (q11EdgeS005G014082F00LogY ^ 2))))) = N3.frac (-28788705566510263166273291386035882221140955421265116510455287151071509495887210339116197381786577453326649039053413369381325430615682357940416713075415934129703) (72414815813588953009440448622053965906778359885903621870664945690802043999247887409428201977988283205952782232732788356360559501261959698138145943890243186851840) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G014082F00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (72414815813588953009440448622053965906778359885903621870664945690802043999247887409428201977988283205952782232732788356360559501261959698138145943890243186851840 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (6906014996870894719070477354245564070394359577741968333307737893181042098927296391432590673254803009600904677651671252857261610151477784932913393391632384000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-28788705566510263166273291386035882221140955421265116510455287151071509495887210339116197381786577453326649039053413369381325430615682357940416713075415934129703 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 72414815813588953009440448622053965906778359885903621870664945690802043999247887409428201977988283205952782232732788356360559501261959698138145943890243186851840) * (6906014996870894719070477354245564070394359577741968333307737893181042098927296391432590673254803009600904677651671252857261610151477784932913393391632384000000000000000000000 : Int) = (6828264737835272468876771074946948335884167587099006023437914394360978194950607575855154295611489290274586937180325439769187059001461215403989025124359202724082987930360735881 : Int) * 72414815813588953009440448622053965906778359885903621870664945690802043999247887409428201977988283205952782232732788356360559501261959698138145943890243186851840 * 500000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G014082F00LogY * q11EdgeS005G014082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS005G014082F00LogY) * q11EdgeS005G014082F00LogP6) / ((1 : Rat) - (q11EdgeS005G014082F00LogY ^ 2))))) + ((q11EdgeS005G014082F00LogK : Rat) * L2.lo)) = N3.frac (6828264737835272468876771074946948335884167587099006023437914394360978194950607575855154295611489290274586937180325439769187059001461215403989025124359202724082987930360735881) (6906014996870894719070477354245564070394359577741968333307737893181042098927296391432590673254803009600904677651671252857261610151477784932913393391632384000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (44571035611840646548940878527850650515106062606758543457629953057848169460059082174829275987715494929236238486965750897777154189436297785 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (1316633014792526418353462702219163016486879270652793124921180830741855345440870680171421854145241512835505131504232515570191990932035630875239017161640785215488 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (24138271937862984336480149540684655302259453295301207290221648563600681333082629136476067325996094401984260744244262785453519833753986566046048647963414395617280 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-17719335502297492052502765280120152534560765264741353985234399766213244665349140425559426075530211616962933698229433623073200079758900392 : Int) * 1316633014792526418353462702219163016486879270652793124921180830741855345440870680171421854145241512835505131504232515570191990932035630875239017161640785215488 + (1748246409334948131505599011538810403107430579191974941581717232502209486901458180614210442981118960585796407249774463282482411417121651164497776673169 : Int) * 44571035611840646548940878527850650515106062606758543457629953057848169460059082174829275987715494929236238486965750897777154189436297785) * (24138271937862984336480149540684655302259453295301207290221648563600681333082629136476067325996094401984260744244262785453519833753986566046048647963414395617280 : Int) = (-9596235124734386046476332306806663650623937026482584266446014525694204640214722259985265838074476241801187791538602857302044823180872367352345028326886833360371 : Int) * 44571035611840646548940878527850650515106062606758543457629953057848169460059082174829275987715494929236238486965750897777154189436297785 * 1316633014792526418353462702219163016486879270652793124921180830741855345440870680171421854145241512835505131504232515570191990932035630875239017161640785215488 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G014082F00LogY * q11EdgeS005G014082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G014082F00LogY) * q11EdgeS005G014082F00LogP6) / ((1 : Rat) - (q11EdgeS005G014082F00LogY ^ 2))))) = N3.frac (-9596235124734386046476332306806663650623937026482584266446014525694204640214722259985265838074476241801187791538602857302044823180872367352345028326886833360371) (24138271937862984336480149540684655302259453295301207290221648563600681333082629136476067325996094401984260744244262785453519833753986566046048647963414395617280) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (24138271937862984336480149540684655302259453295301207290221648563600681333082629136476067325996094401984260744244262785453519833753986566046048647963414395617280 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (738830615087 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (24138271937862984336480149540684655302259453295301207290221648563600681333082629136476067325996094401984260744244262785453519833753986566046048647963414395617280 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-9596235124734386046476332306806663650623937026482584266446014525694204640214722259985265838074476241801187791538602857302044823180872367352345028326886833360371 : Int) * 738830615087 + (1 : Int) * 24138271937862984336480149540684655302259453295301207290221648563600681333082629136476067325996094401984260744244262785453519833753986566046048647963414395617280) * (24138271937862984336480149540684655302259453295301207290221648563600681333082629136476067325996094401984260744244262785453519833753986566046048647963414395617280 : Int) = (-9596235124701715131864840991215632809157973989616927759929985691096808943565596186988671536435023519497086048865788183627877455095020972563723667232590557842931 : Int) * 24138271937862984336480149540684655302259453295301207290221648563600681333082629136476067325996094401984260744244262785453519833753986566046048647963414395617280 * 738830615087 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G014082F00LogY * q11EdgeS005G014082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G014082F00LogY) * q11EdgeS005G014082F00LogP6) / ((1 : Rat) - (q11EdgeS005G014082F00LogY ^ 2))))) + ((q11EdgeS005G014082F00LogUp - q11EdgeS005G014082F00LogDown) / q11EdgeS005G014082F00LogDown)) = N3.frac (-9596235124701715131864840991215632809157973989616927759929985691096808943565596186988671536435023519497086048865788183627877455095020972563723667232590557842931) (24138271937862984336480149540684655302259453295301207290221648563600681333082629136476067325996094401984260744244262785453519833753986566046048647963414395617280) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G014082F00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (24138271937862984336480149540684655302259453295301207290221648563600681333082629136476067325996094401984260744244262785453519833753986566046048647963414395617280 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (2302004998956964906356825784748521356798119859247322777769245964393680699642432130477530224418267669866968225883890417619087203383825928310971131130544128000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-9596235124701715131864840991215632809157973989616927759929985691096808943565596186988671536435023519497086048865788183627877455095020972563723667232590557842931 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 24138271937862984336480149540684655302259453295301207290221648563600681333082629136476067325996094401984260744244262785453519833753986566046048647963414395617280) * (2302004998956964906356825784748521356798119859247322777769245964393680699642432130477530224418267669866968225883890417619087203383825928310971131130544128000000000000000000000 : Int) = (2276088252061484795064064315505087365537220111457752054939372763232150415624524261605921731542941176415885290108362664166251803257981839847453396812062865370218490708937323133 : Int) * 24138271937862984336480149540684655302259453295301207290221648563600681333082629136476067325996094401984260744244262785453519833753986566046048647963414395617280 * 250000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G014082F00LogY * q11EdgeS005G014082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G014082F00LogY) * q11EdgeS005G014082F00LogP6) / ((1 : Rat) - (q11EdgeS005G014082F00LogY ^ 2))))) + ((q11EdgeS005G014082F00LogUp - q11EdgeS005G014082F00LogDown) / q11EdgeS005G014082F00LogDown)) + ((q11EdgeS005G014082F00LogK : Rat) * L2.hi)) = N3.frac (2276088252061484795064064315505087365537220111457752054939372763232150415624524261605921731542941176415885290108362664166251803257981839847453396812062865370218490708937323133) (2302004998956964906356825784748521356798119859247322777769245964393680699642432130477530224418267669866968225883890417619087203383825928310971131130544128000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (6906014996870894719070477354245564070394359577741968333307737893181042098927296391432590673254803009600904677651671252857261610151477784932913393391632384000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (1087132952967 : Int) * 6906014996870894719070477354245564070394359577741968333307737893181042098927296391432590673254803009600904677651671252857261610151477784932913393391632384000000000000000000000 ≤ (6828264737835272468876771074946948335884167587099006023437914394360978194950607575855154295611489290274586937180325439769187059001461215403989025124359202724082987930360735881 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (6828264737835272468876771074946948335884167587099006023437914394360978194950607575855154295611489290274586937180325439769187059001461215403989025124359202724082987930360735881 : Int) * 1099511627776 < ((1087132952967 : Int)+1) * 6906014996870894719070477354245564070394359577741968333307737893181042098927296391432590673254803009600904677651671252857261610151477784932913393391632384000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G014082F00LogY * q11EdgeS005G014082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS005G014082F00LogY) * q11EdgeS005G014082F00LogP6) / ((1 : Rat) - (q11EdgeS005G014082F00LogY ^ 2))))) + ((q11EdgeS005G014082F00LogK : Rat) * L2.lo))) = N3.frac (1087132952967) 1099511627776 := root129_rdn_cert (1087132952967 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (2302004998956964906356825784748521356798119859247322777769245964393680699642432130477530224418267669866968225883890417619087203383825928310971131130544128000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((1087132955889 : Int)-1) * 2302004998956964906356825784748521356798119859247322777769245964393680699642432130477530224418267669866968225883890417619087203383825928310971131130544128000000000000000000000 < (2276088252061484795064064315505087365537220111457752054939372763232150415624524261605921731542941176415885290108362664166251803257981839847453396812062865370218490708937323133 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (2276088252061484795064064315505087365537220111457752054939372763232150415624524261605921731542941176415885290108362664166251803257981839847453396812062865370218490708937323133 : Int) * 1099511627776 ≤ (1087132955889 : Int) * 2302004998956964906356825784748521356798119859247322777769245964393680699642432130477530224418267669866968225883890417619087203383825928310971131130544128000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G014082F00LogY * q11EdgeS005G014082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G014082F00LogY) * q11EdgeS005G014082F00LogP6) / ((1 : Rat) - (q11EdgeS005G014082F00LogY ^ 2))))) + ((q11EdgeS005G014082F00LogUp - q11EdgeS005G014082F00LogDown) / q11EdgeS005G014082F00LogDown)) + ((q11EdgeS005G014082F00LogK : Rat) * L2.hi))) = N3.frac (1087132955889) 1099511627776 := root129_rup_cert (1087132955889 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G014082F00LogPositive.lo = N3.frac (1087132952967) (1099511627776) := by simp only [q11EdgeS005G014082F00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G014082F00LogPositive.hi = N3.frac (1087132955889) (1099511627776) := by simp only [q11EdgeS005G014082F00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (1087132952967 : Int) * 1099511627776 = (1087132952967 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G014082F00LogY * q11EdgeS005G014082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS005G014082F00LogY) * q11EdgeS005G014082F00LogP6) / ((1 : Rat) - (q11EdgeS005G014082F00LogY ^ 2))))) + ((q11EdgeS005G014082F00LogK : Rat) * L2.lo))) = q11EdgeS005G014082F00LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (1087132955889 : Int) * 1099511627776 = (1087132955889 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G014082F00LogY * q11EdgeS005G014082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G014082F00LogY) * q11EdgeS005G014082F00LogP6) / ((1 : Rat) - (q11EdgeS005G014082F00LogY ^ 2))))) + ((q11EdgeS005G014082F00LogUp - q11EdgeS005G014082F00LogDown) / q11EdgeS005G014082F00LogDown)) + ((q11EdgeS005G014082F00LogK : Rat) * L2.hi))) = q11EdgeS005G014082F00LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G014082F00LogValue : QI := ⟨((1087132952967 : Rat) / 1099511627776), ((1087132955889 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G014082F00LogValue_exact : logI q11EdgeS005G014082F00LogArgument = q11EdgeS005G014082F00LogValue := by
  refine q11LogI082_exact q11EdgeS005G014082F00LogArgument q11EdgeS005G014082F00LogK q11EdgeS005G014082F00LogPositive q11EdgeS005G014082F00LogValue q11EdgeS005G014082F00LogK_exact q11EdgeS005G014082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G014082F00LogArgument = N3.frac (139313753394882284854839722745714717939001) (51830923299199166392004419872000025000000) := by simp only [q11EdgeS005G014082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (51830923299199166392004419872000025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 51830923299199166392004419872000025000000 < (139313753394882284854839722745714717939001 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G014082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G014082F00LogPositive.lo = N3.frac (1087132952967) (1099511627776) := by simp only [q11EdgeS005G014082F00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G014082F00LogPositive.hi = N3.frac (1087132955889) (1099511627776) := by simp only [q11EdgeS005G014082F00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G014082F00LogValue.lo = N3.frac (1087132952967) (1099511627776) := by simp only [q11EdgeS005G014082F00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G014082F00LogValue.hi = N3.frac (1087132955889) (1099511627776) := by simp only [q11EdgeS005G014082F00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1087132952967 : Int) * 1099511627776 = (1087132952967 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G014082F00LogPositive.lo = q11EdgeS005G014082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1087132955889 : Int) * 1099511627776 = (1087132955889 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G014082F00LogPositive.hi = q11EdgeS005G014082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G014082F00AtanMagnitude : Rat := ((279371262483922561749 : Rat) / 247518587368750000000)
def q11EdgeS005G014082F00AtanReduced : Rat := ((247518587368750000000 : Rat) / 279371262483922561749)
def q11EdgeS005G014082F00AtanRatio : Rat := ((151960562023232314753 : Rat) / 1860040812041940246996)
def q11EdgeS005G014082F00AtanDown : Rat := ((22456819741 : Rat) / 274877906944)
def q11EdgeS005G014082F00AtanUp : Rat := ((89827278965 : Rat) / 1099511627776)
def q11EdgeS005G014082F00AtanIndex : Nat := 3
theorem q11EdgeS005G014082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G014082F00AtanArgument = q11EdgeS005G014082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS005G014082F00AtanArgument = N3.frac (279371262483922561749) (247518587368750000000) := by simp only [q11EdgeS005G014082F00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (247518587368750000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 247518587368750000000 ≤ (279371262483922561749 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G014082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G014082F00AtanMagnitude = N3.frac (279371262483922561749) (247518587368750000000) := by simp only [q11EdgeS005G014082F00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (247518587368750000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (247518587368750000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (279371262483922561749 : Int) * 247518587368750000000 = (279371262483922561749 : Int) * 247518587368750000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G014082F00AtanArgument = q11EdgeS005G014082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G014082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS005G014082F00AtanMagnitude = q11EdgeS005G014082F00AtanReduced := by
  have hBridge1 : q11EdgeS005G014082F00AtanMagnitude = N3.frac (279371262483922561749) (247518587368750000000) := by simp only [q11EdgeS005G014082F00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (247518587368750000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 247518587368750000000 < (279371262483922561749 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G014082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (247518587368750000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (279371262483922561749 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (279371262483922561749 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 247518587368750000000 * (279371262483922561749 : Int) = (247518587368750000000 : Int) * 1 * (279371262483922561749 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G014082F00AtanMagnitude) = N3.frac (247518587368750000000) (279371262483922561749) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G014082F00AtanReduced = N3.frac (247518587368750000000) (279371262483922561749) := by simp only [q11EdgeS005G014082F00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (279371262483922561749 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (279371262483922561749 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (247518587368750000000 : Int) * 279371262483922561749 = (247518587368750000000 : Int) * 279371262483922561749 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G014082F00AtanMagnitude) = q11EdgeS005G014082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G014082F00AtanIndex_exact : atIdx q11EdgeS005G014082F00AtanReduced = q11EdgeS005G014082F00AtanIndex := by
  have hBridge1 : q11EdgeS005G014082F00AtanReduced = N3.frac (247518587368750000000) (279371262483922561749) := by simp only [q11EdgeS005G014082F00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (279371262483922561749 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 279371262483922561749 ≤ (247518587368750000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G014082F00AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (279371262483922561749 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 279371262483922561749 ≤ (247518587368750000000 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G014082F00AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := by decide +kernel
  have hInt35 : 0 < (279371262483922561749 : Int) := by decide +kernel
  have hInt36 : (5 : Int) * 279371262483922561749 ≤ (247518587368750000000 : Int) * 8 := by decide +kernel
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS005G014082F00AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS005G014082F00AtanIndex]
theorem q11EdgeS005G014082F00AtanRatio_exact : (q11EdgeS005G014082F00AtanReduced - (q11EdgeS005G014082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS005G014082F00AtanReduced * ((q11EdgeS005G014082F00AtanIndex : Rat) / 4)) = q11EdgeS005G014082F00AtanRatio := by
  have hBridge1 : q11EdgeS005G014082F00AtanReduced = N3.frac (247518587368750000000) (279371262483922561749) := by simp only [q11EdgeS005G014082F00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS005G014082F00AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS005G014082F00AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G014082F00AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G014082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (279371262483922561749 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1117485049935690246996 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((247518587368750000000 : Int) * 4 - (3 : Int) * 279371262483922561749) * (1117485049935690246996 : Int) = (151960562023232314753 : Int) * 279371262483922561749 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G014082F00AtanReduced - ((q11EdgeS005G014082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (151960562023232314753) (1117485049935690246996) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (279371262483922561749 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (93123754161307520583 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (247518587368750000000 : Int) * (3 : Int) * (93123754161307520583 : Int) = (61879646842187500000 : Int) * 279371262483922561749 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G014082F00AtanReduced * ((q11EdgeS005G014082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (61879646842187500000) (93123754161307520583) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (93123754161307520583 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (93123754161307520583 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 93123754161307520583 + (61879646842187500000 : Int) * 1) * (93123754161307520583 : Int) = (155003401003495020583 : Int) * 1 * 93123754161307520583 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G014082F00AtanReduced * ((q11EdgeS005G014082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (155003401003495020583) (93123754161307520583) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1117485049935690246996 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (93123754161307520583 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1860040812041940246996 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (155003401003495020583 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (151960562023232314753 : Int) * 93123754161307520583 * (1860040812041940246996 : Int) = (151960562023232314753 : Int) * 1117485049935690246996 * (155003401003495020583 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G014082F00AtanReduced - ((q11EdgeS005G014082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G014082F00AtanReduced * ((q11EdgeS005G014082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (151960562023232314753) (1860040812041940246996) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G014082F00AtanRatio = N3.frac (151960562023232314753) (1860040812041940246996) := by simp only [q11EdgeS005G014082F00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (1860040812041940246996 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (1860040812041940246996 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (151960562023232314753 : Int) * 1860040812041940246996 = (151960562023232314753 : Int) * 1860040812041940246996 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G014082F00AtanReduced - ((q11EdgeS005G014082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G014082F00AtanReduced * ((q11EdgeS005G014082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G014082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G014082F00AtanDown_exact : rdn q11EdgeS005G014082F00AtanRatio = q11EdgeS005G014082F00AtanDown := by
  have hBridge1 : q11EdgeS005G014082F00AtanRatio = N3.frac (151960562023232314753) (1860040812041940246996) := by simp only [q11EdgeS005G014082F00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1860040812041940246996 : Nat) := by decide +kernel
  have hInt3 : (89827278964 : Int) * 1860040812041940246996 ≤ (151960562023232314753 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (151960562023232314753 : Int) * 1099511627776 < ((89827278964 : Int)+1) * 1860040812041940246996 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G014082F00AtanRatio) = N3.frac (89827278964) 1099511627776 := root129_rdn_cert (89827278964 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G014082F00AtanDown = N3.frac (22456819741) (274877906944) := by simp only [q11EdgeS005G014082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (89827278964 : Int) * 274877906944 = (22456819741 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G014082F00AtanRatio) = q11EdgeS005G014082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G014082F00AtanUp_exact : rup q11EdgeS005G014082F00AtanRatio = q11EdgeS005G014082F00AtanUp := by
  have hBridge1 : q11EdgeS005G014082F00AtanRatio = N3.frac (151960562023232314753) (1860040812041940246996) := by simp only [q11EdgeS005G014082F00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1860040812041940246996 : Nat) := by decide +kernel
  have hInt3 : ((89827278965 : Int)-1) * 1860040812041940246996 < (151960562023232314753 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (151960562023232314753 : Int) * 1099511627776 ≤ (89827278965 : Int) * 1860040812041940246996 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G014082F00AtanRatio) = N3.frac (89827278965) 1099511627776 := root129_rup_cert (89827278965 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G014082F00AtanUp = N3.frac (89827278965) (1099511627776) := by simp only [q11EdgeS005G014082F00AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (89827278965 : Int) * 1099511627776 = (89827278965 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G014082F00AtanRatio) = q11EdgeS005G014082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G014082F00AtanH0 : Rat := ((8514088219923325926144733535070706695409404315611378700277893779745297940931969332572136966405859738432746868682135373 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS005G014082F00AtanH1 : Rat := ((37494385880432119424654465758307955825580051105331850465141939569372531477532699371801147002907 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS005G014082F00AtanH2 : Rat := ((297514095030895429279480297783990726654030616928017464199488882551679933 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS005G014082F00AtanH3 : Rat := ((562272063046616280028614777890428969363245263215 : Rat) / (693 * 2 ^ 152))
def q11EdgeS005G014082F00AtanH4 : Rat := ((826597722209139651846767 : Rat) / (99 * 2 ^ 76))
def q11EdgeS005G014082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G014082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G014082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G014082F00AtanP1 : Rat := ((504308752879767307081 : Rat) / (1 * 2 ^ 76))
def q11EdgeS005G014082F00AtanP2 : Rat := ((254327318231146210142830260432554552740561 : Rat) / (1 * 2 ^ 152))
def q11EdgeS005G014082F00AtanP3 : Rat := ((128259492680405052644008487983913273264936922780061739411212441 : Rat) / (1 * 2 ^ 228))
def q11EdgeS005G014082F00AtanP4 : Rat := ((64682384798646715436409404593499685339389232154478935498959521448306767715774594721 : Rat) / (1 * 2 ^ 304))
def q11EdgeS005G014082F00AtanP5 : Rat := ((32619892811094743840517193444186509204945889758518863481603042436771931801897482557547702993688328519401 : Rat) / (1 * 2 ^ 380))
def q11EdgeS005G014082F00AtanP6 : Rat := ((16450497462634877275658606688505603127054686569593293170037243195042072465259437312460182472900536106539508818885469633178481 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS005G014082F00AtanH6_exact : hsum (-q11EdgeS005G014082F00AtanDown ^ 2) 6 0 = q11EdgeS005G014082F00AtanH6 := by
  have hBridge1 : q11EdgeS005G014082F00AtanDown = N3.frac (22456819741) (274877906944) := by simp only [q11EdgeS005G014082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22456819741 : Int) * (22456819741 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (504308752879767307081 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G014082F00AtanDown * q11EdgeS005G014082F00AtanDown) = N3.frac (504308752879767307081) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082F00AtanDown ^ 2) = (q11EdgeS005G014082F00AtanDown * q11EdgeS005G014082F00AtanDown) := pow_two q11EdgeS005G014082F00AtanDown
  have hBridge8 : (q11EdgeS005G014082F00AtanDown ^ 2) = N3.frac (504308752879767307081) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G014082F00AtanDown ^ 2)) = N3.frac (-504308752879767307081) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (504308752879767307081) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G014082F00AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G014082F00AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G014082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G014082F00AtanH5_exact : hsum (-q11EdgeS005G014082F00AtanDown ^ 2) 5 1 = q11EdgeS005G014082F00AtanH5 := by
  have hBridge1 : q11EdgeS005G014082F00AtanDown = N3.frac (22456819741) (274877906944) := by simp only [q11EdgeS005G014082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22456819741 : Int) * (22456819741 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (504308752879767307081 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G014082F00AtanDown * q11EdgeS005G014082F00AtanDown) = N3.frac (504308752879767307081) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082F00AtanDown ^ 2) = (q11EdgeS005G014082F00AtanDown * q11EdgeS005G014082F00AtanDown) := pow_two q11EdgeS005G014082F00AtanDown
  have hBridge8 : (q11EdgeS005G014082F00AtanDown ^ 2) = N3.frac (504308752879767307081) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G014082F00AtanDown ^ 2)) = N3.frac (-504308752879767307081) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (504308752879767307081) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G014082F00AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G014082F00AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G014082F00AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G014082F00AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-504308752879767307081 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G014082F00AtanDown ^ 2)) * q11EdgeS005G014082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G014082F00AtanDown ^ 2)) * q11EdgeS005G014082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G014082F00AtanDown ^ 2)) * q11EdgeS005G014082F00AtanH6)) = q11EdgeS005G014082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G014082F00AtanDown ^ 2) 5 0 q11EdgeS005G014082F00AtanH6 q11EdgeS005G014082F00AtanH5 q11EdgeS005G014082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_c08b9fac7632f40f : q11EdgeS005G014082F00AtanH4 = N3.frac (826597722209139651846767) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS005G014082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082F00AtanH4_exact : hsum (-q11EdgeS005G014082F00AtanDown ^ 2) 4 2 = q11EdgeS005G014082F00AtanH4 := by
  have hBridge1 : q11EdgeS005G014082F00AtanDown = N3.frac (22456819741) (274877906944) := by simp only [q11EdgeS005G014082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22456819741 : Int) * (22456819741 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (504308752879767307081 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G014082F00AtanDown * q11EdgeS005G014082F00AtanDown) = N3.frac (504308752879767307081) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082F00AtanDown ^ 2) = (q11EdgeS005G014082F00AtanDown * q11EdgeS005G014082F00AtanDown) := pow_two q11EdgeS005G014082F00AtanDown
  have hBridge8 : (q11EdgeS005G014082F00AtanDown ^ 2) = N3.frac (504308752879767307081) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G014082F00AtanDown ^ 2)) = N3.frac (-504308752879767307081) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (504308752879767307081) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G014082F00AtanH4 = N3.frac (826597722209139651846767) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_c08b9fac7632f40f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G014082F00AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G014082F00AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-504308752879767307081 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-504308752879767307081 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G014082F00AtanDown ^ 2)) * q11EdgeS005G014082F00AtanH5) = N3.frac (-504308752879767307081) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-504308752879767307081 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (826597722209139651846767 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G014082F00AtanDown ^ 2)) * q11EdgeS005G014082F00AtanH5)) = N3.frac (826597722209139651846767) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (826597722209139651846767 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (826597722209139651846767 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G014082F00AtanDown ^ 2)) * q11EdgeS005G014082F00AtanH5)) = q11EdgeS005G014082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G014082F00AtanDown ^ 2) 4 1 q11EdgeS005G014082F00AtanH5 q11EdgeS005G014082F00AtanH4 q11EdgeS005G014082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_3006b8f60316227c : q11EdgeS005G014082F00AtanH3 = N3.frac (562272063046616280028614777890428969363245263215) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS005G014082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082F00AtanH3_exact : hsum (-q11EdgeS005G014082F00AtanDown ^ 2) 3 3 = q11EdgeS005G014082F00AtanH3 := by
  have hBridge1 : q11EdgeS005G014082F00AtanDown = N3.frac (22456819741) (274877906944) := by simp only [q11EdgeS005G014082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22456819741 : Int) * (22456819741 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (504308752879767307081 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G014082F00AtanDown * q11EdgeS005G014082F00AtanDown) = N3.frac (504308752879767307081) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082F00AtanDown ^ 2) = (q11EdgeS005G014082F00AtanDown * q11EdgeS005G014082F00AtanDown) := pow_two q11EdgeS005G014082F00AtanDown
  have hBridge8 : (q11EdgeS005G014082F00AtanDown ^ 2) = N3.frac (504308752879767307081) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G014082F00AtanDown ^ 2)) = N3.frac (-504308752879767307081) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (504308752879767307081) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G014082F00AtanH3 = N3.frac (562272063046616280028614777890428969363245263215) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_3006b8f60316227c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G014082F00AtanH4 = N3.frac (826597722209139651846767) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_c08b9fac7632f40f
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-504308752879767307081 : Int) * (826597722209139651846767 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-416860466420547552923780858795872092046057127 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G014082F00AtanDown ^ 2)) * q11EdgeS005G014082F00AtanH4) = N3.frac (-416860466420547552923780858795872092046057127) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-416860466420547552923780858795872092046057127 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (562272063046616280028614777890428969363245263215 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G014082F00AtanDown ^ 2)) * q11EdgeS005G014082F00AtanH4)) = N3.frac (562272063046616280028614777890428969363245263215) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (562272063046616280028614777890428969363245263215 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (562272063046616280028614777890428969363245263215 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G014082F00AtanDown ^ 2)) * q11EdgeS005G014082F00AtanH4)) = q11EdgeS005G014082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G014082F00AtanDown ^ 2) 3 2 q11EdgeS005G014082F00AtanH4 q11EdgeS005G014082F00AtanH3 q11EdgeS005G014082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_3e76f1684fbf8117 : q11EdgeS005G014082F00AtanH2 = N3.frac (297514095030895429279480297783990726654030616928017464199488882551679933) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS005G014082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082F00AtanH2_exact : hsum (-q11EdgeS005G014082F00AtanDown ^ 2) 2 4 = q11EdgeS005G014082F00AtanH2 := by
  have hBridge1 : q11EdgeS005G014082F00AtanDown = N3.frac (22456819741) (274877906944) := by simp only [q11EdgeS005G014082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22456819741 : Int) * (22456819741 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (504308752879767307081 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G014082F00AtanDown * q11EdgeS005G014082F00AtanDown) = N3.frac (504308752879767307081) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082F00AtanDown ^ 2) = (q11EdgeS005G014082F00AtanDown * q11EdgeS005G014082F00AtanDown) := pow_two q11EdgeS005G014082F00AtanDown
  have hBridge8 : (q11EdgeS005G014082F00AtanDown ^ 2) = N3.frac (504308752879767307081) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G014082F00AtanDown ^ 2)) = N3.frac (-504308752879767307081) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (504308752879767307081) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G014082F00AtanH2 = N3.frac (297514095030895429279480297783990726654030616928017464199488882551679933) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_3e76f1684fbf8117
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G014082F00AtanH3 = N3.frac (562272063046616280028614777890428969363245263215) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_3006b8f60316227c
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-504308752879767307081 : Int) * (562272063046616280028614777890428969363245263215 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-283558722894172952757513100176587651051608085822480694197589578325415 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G014082F00AtanDown ^ 2)) * q11EdgeS005G014082F00AtanH3) = N3.frac (-283558722894172952757513100176587651051608085822480694197589578325415) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-283558722894172952757513100176587651051608085822480694197589578325415 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (297514095030895429279480297783990726654030616928017464199488882551679933 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G014082F00AtanDown ^ 2)) * q11EdgeS005G014082F00AtanH3)) = N3.frac (297514095030895429279480297783990726654030616928017464199488882551679933) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (297514095030895429279480297783990726654030616928017464199488882551679933 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (297514095030895429279480297783990726654030616928017464199488882551679933 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G014082F00AtanDown ^ 2)) * q11EdgeS005G014082F00AtanH3)) = q11EdgeS005G014082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G014082F00AtanDown ^ 2) 2 3 q11EdgeS005G014082F00AtanH3 q11EdgeS005G014082F00AtanH2 q11EdgeS005G014082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_164025a7a8da30e4 : q11EdgeS005G014082F00AtanH1 = N3.frac (37494385880432119424654465758307955825580051105331850465141939569372531477532699371801147002907) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS005G014082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082F00AtanH1_exact : hsum (-q11EdgeS005G014082F00AtanDown ^ 2) 1 5 = q11EdgeS005G014082F00AtanH1 := by
  have hBridge1 : q11EdgeS005G014082F00AtanDown = N3.frac (22456819741) (274877906944) := by simp only [q11EdgeS005G014082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22456819741 : Int) * (22456819741 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (504308752879767307081 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G014082F00AtanDown * q11EdgeS005G014082F00AtanDown) = N3.frac (504308752879767307081) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082F00AtanDown ^ 2) = (q11EdgeS005G014082F00AtanDown * q11EdgeS005G014082F00AtanDown) := pow_two q11EdgeS005G014082F00AtanDown
  have hBridge8 : (q11EdgeS005G014082F00AtanDown ^ 2) = N3.frac (504308752879767307081) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G014082F00AtanDown ^ 2)) = N3.frac (-504308752879767307081) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (504308752879767307081) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G014082F00AtanH1 = N3.frac (37494385880432119424654465758307955825580051105331850465141939569372531477532699371801147002907) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_164025a7a8da30e4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G014082F00AtanH2 = N3.frac (297514095030895429279480297783990726654030616928017464199488882551679933) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_3e76f1684fbf8117
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-504308752879767307081 : Int) * (297514095030895429279480297783990726654030616928017464199488882551679933 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-150038962229183449586410563497352590651084809614651446613935934696434942093762958468036505573 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G014082F00AtanDown ^ 2)) * q11EdgeS005G014082F00AtanH2) = N3.frac (-150038962229183449586410563497352590651084809614651446613935934696434942093762958468036505573) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-150038962229183449586410563497352590651084809614651446613935934696434942093762958468036505573 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37494385880432119424654465758307955825580051105331850465141939569372531477532699371801147002907 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G014082F00AtanDown ^ 2)) * q11EdgeS005G014082F00AtanH2)) = N3.frac (37494385880432119424654465758307955825580051105331850465141939569372531477532699371801147002907) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37494385880432119424654465758307955825580051105331850465141939569372531477532699371801147002907 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37494385880432119424654465758307955825580051105331850465141939569372531477532699371801147002907 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G014082F00AtanDown ^ 2)) * q11EdgeS005G014082F00AtanH2)) = q11EdgeS005G014082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G014082F00AtanDown ^ 2) 1 4 q11EdgeS005G014082F00AtanH2 q11EdgeS005G014082F00AtanH1 q11EdgeS005G014082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_135ef62ca116e686 : q11EdgeS005G014082F00AtanH0 = N3.frac (8514088219923325926144733535070706695409404315611378700277893779745297940931969332572136966405859738432746868682135373) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS005G014082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082F00AtanH0_exact : hsum (-q11EdgeS005G014082F00AtanDown ^ 2) 0 6 = q11EdgeS005G014082F00AtanH0 := by
  have hBridge1 : q11EdgeS005G014082F00AtanDown = N3.frac (22456819741) (274877906944) := by simp only [q11EdgeS005G014082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22456819741 : Int) * (22456819741 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (504308752879767307081 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G014082F00AtanDown * q11EdgeS005G014082F00AtanDown) = N3.frac (504308752879767307081) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082F00AtanDown ^ 2) = (q11EdgeS005G014082F00AtanDown * q11EdgeS005G014082F00AtanDown) := pow_two q11EdgeS005G014082F00AtanDown
  have hBridge8 : (q11EdgeS005G014082F00AtanDown ^ 2) = N3.frac (504308752879767307081) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G014082F00AtanDown ^ 2)) = N3.frac (-504308752879767307081) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (504308752879767307081) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G014082F00AtanH0 = N3.frac (8514088219923325926144733535070706695409404315611378700277893779745297940931969332572136966405859738432746868682135373) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_135ef62ca116e686
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G014082F00AtanH1 = N3.frac (37494385880432119424654465758307955825580051105331850465141939569372531477532699371801147002907) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_164025a7a8da30e4
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-504308752879767307081 : Int) * (37494385880432119424654465758307955825580051105331850465141939569372531477532699371801147002907 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-18908746983353478264446086616644669253176720148794593749658510611666180207895340462265069417654805029438505468684467 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G014082F00AtanDown ^ 2)) * q11EdgeS005G014082F00AtanH1) = N3.frac (-18908746983353478264446086616644669253176720148794593749658510611666180207895340462265069417654805029438505468684467) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-18908746983353478264446086616644669253176720148794593749658510611666180207895340462265069417654805029438505468684467 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8514088219923325926144733535070706695409404315611378700277893779745297940931969332572136966405859738432746868682135373 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G014082F00AtanDown ^ 2)) * q11EdgeS005G014082F00AtanH1)) = N3.frac (8514088219923325926144733535070706695409404315611378700277893779745297940931969332572136966405859738432746868682135373) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8514088219923325926144733535070706695409404315611378700277893779745297940931969332572136966405859738432746868682135373 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8514088219923325926144733535070706695409404315611378700277893779745297940931969332572136966405859738432746868682135373 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G014082F00AtanDown ^ 2)) * q11EdgeS005G014082F00AtanH1)) = q11EdgeS005G014082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G014082F00AtanDown ^ 2) 0 5 q11EdgeS005G014082F00AtanH1 q11EdgeS005G014082F00AtanH0 q11EdgeS005G014082F00AtanH1_exact hBridge33
theorem q11EdgeS005G014082F00AtanP0_exact : (q11EdgeS005G014082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G014082F00AtanP0 := by
  have hBridge1 : q11EdgeS005G014082F00AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G014082F00AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G014082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_dea2f2be6902a28b : q11EdgeS005G014082F00AtanP1 = N3.frac (504308752879767307081) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS005G014082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082F00AtanP1_exact : (q11EdgeS005G014082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G014082F00AtanP1 := by
  have hBridge1 : q11EdgeS005G014082F00AtanP1 = N3.frac (504308752879767307081) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_dea2f2be6902a28b
  have hBridge2 : q11EdgeS005G014082F00AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G014082F00AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G014082F00AtanDown = N3.frac (22456819741) (274877906944) := by simp only [q11EdgeS005G014082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22456819741 : Int) * (22456819741 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (504308752879767307081 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G014082F00AtanDown * q11EdgeS005G014082F00AtanDown) = N3.frac (504308752879767307081) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G014082F00AtanDown ^ 2) = (q11EdgeS005G014082F00AtanDown * q11EdgeS005G014082F00AtanDown) := pow_two q11EdgeS005G014082F00AtanDown
  have hBridge10 : (q11EdgeS005G014082F00AtanDown ^ 2) = N3.frac (504308752879767307081) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (504308752879767307081 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (504308752879767307081 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G014082F00AtanP0 * (q11EdgeS005G014082F00AtanDown ^ 2)) = N3.frac (504308752879767307081) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (504308752879767307081 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (504308752879767307081 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G014082F00AtanP0 * (q11EdgeS005G014082F00AtanDown ^ 2)) = q11EdgeS005G014082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G014082F00AtanDown ^ 2) 0 q11EdgeS005G014082F00AtanP0 q11EdgeS005G014082F00AtanP1 q11EdgeS005G014082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_40f635971b125f23 : q11EdgeS005G014082F00AtanP2 = N3.frac (254327318231146210142830260432554552740561) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS005G014082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082F00AtanP2_exact : (q11EdgeS005G014082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G014082F00AtanP2 := by
  have hBridge1 : q11EdgeS005G014082F00AtanP2 = N3.frac (254327318231146210142830260432554552740561) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_40f635971b125f23
  have hBridge2 : q11EdgeS005G014082F00AtanP1 = N3.frac (504308752879767307081) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_dea2f2be6902a28b
  have hBridge3 : q11EdgeS005G014082F00AtanDown = N3.frac (22456819741) (274877906944) := by simp only [q11EdgeS005G014082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22456819741 : Int) * (22456819741 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (504308752879767307081 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G014082F00AtanDown * q11EdgeS005G014082F00AtanDown) = N3.frac (504308752879767307081) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G014082F00AtanDown ^ 2) = (q11EdgeS005G014082F00AtanDown * q11EdgeS005G014082F00AtanDown) := pow_two q11EdgeS005G014082F00AtanDown
  have hBridge10 : (q11EdgeS005G014082F00AtanDown ^ 2) = N3.frac (504308752879767307081) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (504308752879767307081 : Int) * (504308752879767307081 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (254327318231146210142830260432554552740561 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G014082F00AtanP1 * (q11EdgeS005G014082F00AtanDown ^ 2)) = N3.frac (254327318231146210142830260432554552740561) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (254327318231146210142830260432554552740561 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (254327318231146210142830260432554552740561 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G014082F00AtanP1 * (q11EdgeS005G014082F00AtanDown ^ 2)) = q11EdgeS005G014082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G014082F00AtanDown ^ 2) 1 q11EdgeS005G014082F00AtanP1 q11EdgeS005G014082F00AtanP2 q11EdgeS005G014082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_e6afa4582fdee00e : q11EdgeS005G014082F00AtanP3 = N3.frac (128259492680405052644008487983913273264936922780061739411212441) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS005G014082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082F00AtanP3_exact : (q11EdgeS005G014082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G014082F00AtanP3 := by
  have hBridge1 : q11EdgeS005G014082F00AtanP3 = N3.frac (128259492680405052644008487983913273264936922780061739411212441) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_e6afa4582fdee00e
  have hBridge2 : q11EdgeS005G014082F00AtanP2 = N3.frac (254327318231146210142830260432554552740561) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_40f635971b125f23
  have hBridge3 : q11EdgeS005G014082F00AtanDown = N3.frac (22456819741) (274877906944) := by simp only [q11EdgeS005G014082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22456819741 : Int) * (22456819741 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (504308752879767307081 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G014082F00AtanDown * q11EdgeS005G014082F00AtanDown) = N3.frac (504308752879767307081) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G014082F00AtanDown ^ 2) = (q11EdgeS005G014082F00AtanDown * q11EdgeS005G014082F00AtanDown) := pow_two q11EdgeS005G014082F00AtanDown
  have hBridge10 : (q11EdgeS005G014082F00AtanDown ^ 2) = N3.frac (504308752879767307081) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (254327318231146210142830260432554552740561 : Int) * (504308752879767307081 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (128259492680405052644008487983913273264936922780061739411212441 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G014082F00AtanP2 * (q11EdgeS005G014082F00AtanDown ^ 2)) = N3.frac (128259492680405052644008487983913273264936922780061739411212441) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (128259492680405052644008487983913273264936922780061739411212441 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (128259492680405052644008487983913273264936922780061739411212441 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G014082F00AtanP2 * (q11EdgeS005G014082F00AtanDown ^ 2)) = q11EdgeS005G014082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G014082F00AtanDown ^ 2) 2 q11EdgeS005G014082F00AtanP2 q11EdgeS005G014082F00AtanP3 q11EdgeS005G014082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_7131a7bb4236643a : q11EdgeS005G014082F00AtanP4 = N3.frac (64682384798646715436409404593499685339389232154478935498959521448306767715774594721) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS005G014082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082F00AtanP4_exact : (q11EdgeS005G014082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G014082F00AtanP4 := by
  have hBridge1 : q11EdgeS005G014082F00AtanP4 = N3.frac (64682384798646715436409404593499685339389232154478935498959521448306767715774594721) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_7131a7bb4236643a
  have hBridge2 : q11EdgeS005G014082F00AtanP3 = N3.frac (128259492680405052644008487983913273264936922780061739411212441) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_e6afa4582fdee00e
  have hBridge3 : q11EdgeS005G014082F00AtanDown = N3.frac (22456819741) (274877906944) := by simp only [q11EdgeS005G014082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22456819741 : Int) * (22456819741 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (504308752879767307081 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G014082F00AtanDown * q11EdgeS005G014082F00AtanDown) = N3.frac (504308752879767307081) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G014082F00AtanDown ^ 2) = (q11EdgeS005G014082F00AtanDown * q11EdgeS005G014082F00AtanDown) := pow_two q11EdgeS005G014082F00AtanDown
  have hBridge10 : (q11EdgeS005G014082F00AtanDown ^ 2) = N3.frac (504308752879767307081) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (128259492680405052644008487983913273264936922780061739411212441 : Int) * (504308752879767307081 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (64682384798646715436409404593499685339389232154478935498959521448306767715774594721 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G014082F00AtanP3 * (q11EdgeS005G014082F00AtanDown ^ 2)) = N3.frac (64682384798646715436409404593499685339389232154478935498959521448306767715774594721) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (64682384798646715436409404593499685339389232154478935498959521448306767715774594721 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (64682384798646715436409404593499685339389232154478935498959521448306767715774594721 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G014082F00AtanP3 * (q11EdgeS005G014082F00AtanDown ^ 2)) = q11EdgeS005G014082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G014082F00AtanDown ^ 2) 3 q11EdgeS005G014082F00AtanP3 q11EdgeS005G014082F00AtanP4 q11EdgeS005G014082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_c90c2df61dd43255 : q11EdgeS005G014082F00AtanP5 = N3.frac (32619892811094743840517193444186509204945889758518863481603042436771931801897482557547702993688328519401) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS005G014082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082F00AtanP5_exact : (q11EdgeS005G014082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G014082F00AtanP5 := by
  have hBridge1 : q11EdgeS005G014082F00AtanP5 = N3.frac (32619892811094743840517193444186509204945889758518863481603042436771931801897482557547702993688328519401) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_c90c2df61dd43255
  have hBridge2 : q11EdgeS005G014082F00AtanP4 = N3.frac (64682384798646715436409404593499685339389232154478935498959521448306767715774594721) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_7131a7bb4236643a
  have hBridge3 : q11EdgeS005G014082F00AtanDown = N3.frac (22456819741) (274877906944) := by simp only [q11EdgeS005G014082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22456819741 : Int) * (22456819741 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (504308752879767307081 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G014082F00AtanDown * q11EdgeS005G014082F00AtanDown) = N3.frac (504308752879767307081) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G014082F00AtanDown ^ 2) = (q11EdgeS005G014082F00AtanDown * q11EdgeS005G014082F00AtanDown) := pow_two q11EdgeS005G014082F00AtanDown
  have hBridge10 : (q11EdgeS005G014082F00AtanDown ^ 2) = N3.frac (504308752879767307081) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (64682384798646715436409404593499685339389232154478935498959521448306767715774594721 : Int) * (504308752879767307081 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (32619892811094743840517193444186509204945889758518863481603042436771931801897482557547702993688328519401 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G014082F00AtanP4 * (q11EdgeS005G014082F00AtanDown ^ 2)) = N3.frac (32619892811094743840517193444186509204945889758518863481603042436771931801897482557547702993688328519401) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (32619892811094743840517193444186509204945889758518863481603042436771931801897482557547702993688328519401 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (32619892811094743840517193444186509204945889758518863481603042436771931801897482557547702993688328519401 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G014082F00AtanP4 * (q11EdgeS005G014082F00AtanDown ^ 2)) = q11EdgeS005G014082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G014082F00AtanDown ^ 2) 4 q11EdgeS005G014082F00AtanP4 q11EdgeS005G014082F00AtanP5 q11EdgeS005G014082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_9b356bc351710efc : q11EdgeS005G014082F00AtanP6 = N3.frac (16450497462634877275658606688505603127054686569593293170037243195042072465259437312460182472900536106539508818885469633178481) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS005G014082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082F00AtanP6_exact : (q11EdgeS005G014082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G014082F00AtanP6 := by
  have hBridge1 : q11EdgeS005G014082F00AtanP6 = N3.frac (16450497462634877275658606688505603127054686569593293170037243195042072465259437312460182472900536106539508818885469633178481) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_9b356bc351710efc
  have hBridge2 : q11EdgeS005G014082F00AtanP5 = N3.frac (32619892811094743840517193444186509204945889758518863481603042436771931801897482557547702993688328519401) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_c90c2df61dd43255
  have hBridge3 : q11EdgeS005G014082F00AtanDown = N3.frac (22456819741) (274877906944) := by simp only [q11EdgeS005G014082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22456819741 : Int) * (22456819741 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (504308752879767307081 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G014082F00AtanDown * q11EdgeS005G014082F00AtanDown) = N3.frac (504308752879767307081) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G014082F00AtanDown ^ 2) = (q11EdgeS005G014082F00AtanDown * q11EdgeS005G014082F00AtanDown) := pow_two q11EdgeS005G014082F00AtanDown
  have hBridge10 : (q11EdgeS005G014082F00AtanDown ^ 2) = N3.frac (504308752879767307081) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (32619892811094743840517193444186509204945889758518863481603042436771931801897482557547702993688328519401 : Int) * (504308752879767307081 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (16450497462634877275658606688505603127054686569593293170037243195042072465259437312460182472900536106539508818885469633178481 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G014082F00AtanP5 * (q11EdgeS005G014082F00AtanDown ^ 2)) = N3.frac (16450497462634877275658606688505603127054686569593293170037243195042072465259437312460182472900536106539508818885469633178481) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (16450497462634877275658606688505603127054686569593293170037243195042072465259437312460182472900536106539508818885469633178481 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (16450497462634877275658606688505603127054686569593293170037243195042072465259437312460182472900536106539508818885469633178481 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G014082F00AtanP5 * (q11EdgeS005G014082F00AtanDown ^ 2)) = q11EdgeS005G014082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G014082F00AtanDown ^ 2) 5 q11EdgeS005G014082F00AtanP5 q11EdgeS005G014082F00AtanP6 q11EdgeS005G014082F00AtanP5_exact hBridge19
def q11EdgeS005G014082F00AtanSeries : QI := ⟨((187805982126115357812334617876860573008051238622265475900102749466886862681227288138664403439013884695727115214577025542243960740336893596661259250026059 : Rat) / (45045 * 2 ^ 494)), ((187805982128213306755015182482888029946242799916016924284405645245449431649971694865953761341545372656139274814511230661197657287677891409491391419922869 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS005G014082F00AtanShifted : QI := ⟨((159298992282433385590998040747852693545534774488060129140465225200208454227194023616033279102154557202485196175510555729633993916568896481715359029124336528556784330331 : Rat) / (4295825958251953125 * 2 ^ 494)), ((159298992282633461593594368432252833226902356649328261917093635972877790825473971985033250927964429047121241744251831815564905024997657551817422819377894162210197363109 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS005G014082F00AtanPositive : QI := ⟨((185832359940233802706587625825098899875440618697891541384714338703502026216052787469702951247949133600678560469623418619463010444704408860856523978151191476066810570331 : Rat) / (4295825958251953125 * 2 ^ 494)), ((185832359940433878710282540723944226041672138728034933350736855752236547388476882129689836120439758119988974697837311860400909085261011816336130378283448647311019235749 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS005G014082F00AtanValue : QI := ⟨((464971824459 : Rat) / 549755813888), ((116242956115 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_3e2c07dc5fd8fdaf : q11EdgeS005G014082F00AtanSeries.lo = N3.frac (187805982126115357812334617876860573008051238622265475900102749466886862681227288138664403439013884695727115214577025542243960740336893596661259250026059) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G014082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_69508c9ede4d06ce : q11EdgeS005G014082F00AtanSeries.hi = N3.frac (187805982128213306755015182482888029946242799916016924284405645245449431649971694865953761341545372656139274814511230661197657287677891409491391419922869) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G014082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082F00AtanSeries_exact : atser q11EdgeS005G014082F00AtanRatio = q11EdgeS005G014082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G014082F00AtanRatio q11EdgeS005G014082F00AtanDown q11EdgeS005G014082F00AtanUp q11EdgeS005G014082F00AtanH0 q11EdgeS005G014082F00AtanP6 q11EdgeS005G014082F00AtanSeries
    q11EdgeS005G014082F00AtanDown_exact q11EdgeS005G014082F00AtanUp_exact q11EdgeS005G014082F00AtanH0_exact q11EdgeS005G014082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G014082F00AtanDown = N3.frac (22456819741) (274877906944) := by simp only [q11EdgeS005G014082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G014082F00AtanUp = N3.frac (89827278965) (1099511627776) := by simp only [q11EdgeS005G014082F00AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G014082F00AtanH0 = N3.frac (8514088219923325926144733535070706695409404315611378700277893779745297940931969332572136966405859738432746868682135373) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_135ef62ca116e686
  have hBridge7 : q11EdgeS005G014082F00AtanP6 = N3.frac (16450497462634877275658606688505603127054686569593293170037243195042072465259437312460182472900536106539508818885469633178481) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_9b356bc351710efc
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (274877906944 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 274877906944 ≤ (22456819741 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G014082F00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (22456819741 : Int) * (8514088219923325926144733535070706695409404315611378700277893779745297940931969332572136966405859738432746868682135373 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (191199344413789695164624160073560561948290784911872203680627527218885312751847700845712559733738964792113606281476912298420798393 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G014082F00AtanDown * q11EdgeS005G014082F00AtanH0) = N3.frac (191199344413789695164624160073560561948290784911872203680627527218885312751847700845712559733738964792113606281476912298420798393) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (22456819741 : Int) * (16450497462634877275658606688505603127054686569593293170037243195042072465259437312460182472900536106539508818885469633178481 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (369425856168169321879122497458987266092753016542610236402092832687638726263390668525007811033894956766819720840390808076418540697193421 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G014082F00AtanDown * q11EdgeS005G014082F00AtanP6) = N3.frac (369425856168169321879122497458987266092753016542610236402092832687638726263390668525007811033894956766819720840390808076418540697193421) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (369425856168169321879122497458987266092753016542610236402092832687638726263390668525007811033894956766819720840390808076418540697193421 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (369425856168169321879122497458987266092753016542610236402092832687638726263390668525007811033894956766819720840390808076418540697193421 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G014082F00AtanDown * q11EdgeS005G014082F00AtanP6) / (13 : Rat)) = N3.frac (369425856168169321879122497458987266092753016542610236402092832687638726263390668525007811033894956766819720840390808076418540697193421) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((191199344413789695164624160073560561948290784911872203680627527218885312751847700845712559733738964792113606281476912298420798393 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (369425856168169321879122497458987266092753016542610236402092832687638726263390668525007811033894956766819720840390808076418540697193421 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (187805982126115357812334617876860573008051238622265475900102749466886862681227288138664403439013884695727115214577025542243960740336893596661259250026059 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G014082F00AtanDown * q11EdgeS005G014082F00AtanH0) - ((q11EdgeS005G014082F00AtanDown * q11EdgeS005G014082F00AtanP6) / (13 : Rat))) = N3.frac (187805982126115357812334617876860573008051238622265475900102749466886862681227288138664403439013884695727115214577025542243960740336893596661259250026059) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((191199344413789695164624160073560561948290784911872203680627527218885312751847700845712559733738964792113606281476912298420798393 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (369425856168169321879122497458987266092753016542610236402092832687638726263390668525007811033894956766819720840390808076418540697193421 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (187805982126117917933517863290261195326958629404019498678507389755825129184557813475037408736346762999857580106627419602909384648636863177148290800433589 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G014082F00AtanDown * q11EdgeS005G014082F00AtanH0) + ((q11EdgeS005G014082F00AtanDown * q11EdgeS005G014082F00AtanP6) / (13 : Rat))) = N3.frac (187805982126117917933517863290261195326958629404019498678507389755825129184557813475037408736346762999857580106627419602909384648636863177148290800433589) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((89827278965 : Int) * 274877906944 - (22456819741 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := by decide +kernel
  have hBridge43 : (q11EdgeS005G014082F00AtanUp - q11EdgeS005G014082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((187805982126117917933517863290261195326958629404019498678507389755825129184557813475037408736346762999857580106627419602909384648636863177148290800433589 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 494 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (187805982128213306755015182482888029946242799916016924284405645245449431649971694865953761341545372656139274814511230661197657287677891409491391419922869 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G014082F00AtanDown * q11EdgeS005G014082F00AtanH0) + ((q11EdgeS005G014082F00AtanDown * q11EdgeS005G014082F00AtanP6) / (13 : Rat))) + (q11EdgeS005G014082F00AtanUp - q11EdgeS005G014082F00AtanDown)) = N3.frac (187805982128213306755015182482888029946242799916016924284405645245449431649971694865953761341545372656139274814511230661197657287677891409491391419922869) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G014082F00AtanSeries.lo = N3.frac (187805982126115357812334617876860573008051238622265475900102749466886862681227288138664403439013884695727115214577025542243960740336893596661259250026059) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_3e2c07dc5fd8fdaf
  have hBridge52 : q11EdgeS005G014082F00AtanSeries.hi = N3.frac (187805982128213306755015182482888029946242799916016924284405645245449431649971694865953761341545372656139274814511230661197657287677891409491391419922869) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_69508c9ede4d06ce
  have hInt53 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (187805982126115357812334617876860573008051238622265475900102749466886862681227288138664403439013884695727115214577025542243960740336893596661259250026059 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (187805982126115357812334617876860573008051238622265475900102749466886862681227288138664403439013884695727115214577025542243960740336893596661259250026059 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G014082F00AtanDown * q11EdgeS005G014082F00AtanH0) - ((q11EdgeS005G014082F00AtanDown * q11EdgeS005G014082F00AtanP6) / (13 : Rat))) = q11EdgeS005G014082F00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (187805982128213306755015182482888029946242799916016924284405645245449431649971694865953761341545372656139274814511230661197657287677891409491391419922869 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (187805982128213306755015182482888029946242799916016924284405645245449431649971694865953761341545372656139274814511230661197657287677891409491391419922869 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G014082F00AtanDown * q11EdgeS005G014082F00AtanH0) + ((q11EdgeS005G014082F00AtanDown * q11EdgeS005G014082F00AtanP6) / (13 : Rat))) + (q11EdgeS005G014082F00AtanUp - q11EdgeS005G014082F00AtanDown)) = q11EdgeS005G014082F00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_e6203a42870443da : q11EdgeS005G014082F00AtanShifted.lo = N3.frac (159298992282433385590998040747852693545534774488060129140465225200208454227194023616033279102154557202485196175510555729633993916568896481715359029124336528556784330331) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G014082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_822dbdb19756fda7 : q11EdgeS005G014082F00AtanShifted.hi = N3.frac (159298992282633461593594368432252833226902356649328261917093635972877790825473971985033250927964429047121241744251831815564905024997657551817422819377894162210197363109) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G014082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082F00AtanShifted_exact : atanS q11EdgeS005G014082F00AtanReduced = q11EdgeS005G014082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G014082F00AtanReduced q11EdgeS005G014082F00AtanRatio q11EdgeS005G014082F00AtanIndex q11EdgeS005G014082F00AtanSeries q11EdgeS005G014082F00AtanShifted
    q11EdgeS005G014082F00AtanIndex_exact q11EdgeS005G014082F00AtanRatio_exact q11EdgeS005G014082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G014082F00AtanSeries.lo = N3.frac (187805982126115357812334617876860573008051238622265475900102749466886862681227288138664403439013884695727115214577025542243960740336893596661259250026059) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_3e2c07dc5fd8fdaf
  have hBridge9 : q11EdgeS005G014082F00AtanSeries.hi = N3.frac (187805982128213306755015182482888029946242799916016924284405645245449431649971694865953761341545372656139274814511230661197657287677891409491391419922869) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_69508c9ede4d06ce
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((643501108793284386802 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (187805982126115357812334617876860573008051238622265475900102749466886862681227288138664403439013884695727115214577025542243960740336893596661259250026059 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (159298992282433385590998040747852693545534774488060129140465225200208454227194023616033279102154557202485196175510555729633993916568896481715359029124336528556784330331 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS005G014082F00AtanSeries.lo) = N3.frac (159298992282433385590998040747852693545534774488060129140465225200208454227194023616033279102154557202485196175510555729633993916568896481715359029124336528556784330331) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((643501108793284386803 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (187805982128213306755015182482888029946242799916016924284405645245449431649971694865953761341545372656139274814511230661197657287677891409491391419922869 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (159298992282633461593594368432252833226902356649328261917093635972877790825473971985033250927964429047121241744251831815564905024997657551817422819377894162210197363109 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS005G014082F00AtanSeries.hi) = N3.frac (159298992282633461593594368432252833226902356649328261917093635972877790825473971985033250927964429047121241744251831815564905024997657551817422819377894162210197363109) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G014082F00AtanShifted.lo = N3.frac (159298992282433385590998040747852693545534774488060129140465225200208454227194023616033279102154557202485196175510555729633993916568896481715359029124336528556784330331) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e6203a42870443da
  have hBridge21 : q11EdgeS005G014082F00AtanShifted.hi = N3.frac (159298992282633461593594368432252833226902356649328261917093635972877790825473971985033250927964429047121241744251831815564905024997657551817422819377894162210197363109) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_822dbdb19756fda7
  have hInt22 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (159298992282433385590998040747852693545534774488060129140465225200208454227194023616033279102154557202485196175510555729633993916568896481715359029124336528556784330331 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (159298992282433385590998040747852693545534774488060129140465225200208454227194023616033279102154557202485196175510555729633993916568896481715359029124336528556784330331 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS005G014082F00AtanSeries.lo) = q11EdgeS005G014082F00AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (159298992282633461593594368432252833226902356649328261917093635972877790825473971985033250927964429047121241744251831815564905024997657551817422819377894162210197363109 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (159298992282633461593594368432252833226902356649328261917093635972877790825473971985033250927964429047121241744251831815564905024997657551817422819377894162210197363109 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS005G014082F00AtanSeries.hi) = q11EdgeS005G014082F00AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G014082F00AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_2515c2f0f2e1882f : q11EdgeS005G014082F00AtanPositive.lo = N3.frac (185832359940233802706587625825098899875440618697891541384714338703502026216052787469702951247949133600678560469623418619463010444704408860856523978151191476066810570331) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G014082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9f927e5f4db64dd5 : q11EdgeS005G014082F00AtanPositive.hi = N3.frac (185832359940433878710282540723944226041672138728034933350736855752236547388476882129689836120439758119988974697837311860400909085261011816336130378283448647311019235749) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G014082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082F00AtanPositive_exact : atanP q11EdgeS005G014082F00AtanMagnitude = q11EdgeS005G014082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G014082F00AtanMagnitude q11EdgeS005G014082F00AtanReduced q11EdgeS005G014082F00AtanShifted q11EdgeS005G014082F00AtanPositive
    q11EdgeS005G014082F00AtanReduced_exact q11EdgeS005G014082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G014082F00AtanMagnitude = N3.frac (279371262483922561749) (247518587368750000000) := by simp only [q11EdgeS005G014082F00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (247518587368750000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 247518587368750000000 < (279371262483922561749 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G014082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G014082F00AtanShifted.lo = N3.frac (159298992282433385590998040747852693545534774488060129140465225200208454227194023616033279102154557202485196175510555729633993916568896481715359029124336528556784330331) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e6203a42870443da
  have hBridge24 : q11EdgeS005G014082F00AtanShifted.hi = N3.frac (159298992282633461593594368432252833226902356649328261917093635972877790825473971985033250927964429047121241744251831815564905024997657551817422819377894162210197363109) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_822dbdb19756fda7
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) - (159298992282633461593594368432252833226902356649328261917093635972877790825473971985033250927964429047121241744251831815564905024997657551817422819377894162210197363109 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (185832359940233802706587625825098899875440618697891541384714338703502026216052787469702951247949133600678560469623418619463010444704408860856523978151191476066810570331 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G014082F00AtanShifted.hi) = N3.frac (185832359940233802706587625825098899875440618697891541384714338703502026216052787469702951247949133600678560469623418619463010444704408860856523978151191476066810570331) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) - (159298992282433385590998040747852693545534774488060129140465225200208454227194023616033279102154557202485196175510555729633993916568896481715359029124336528556784330331 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (185832359940433878710282540723944226041672138728034933350736855752236547388476882129689836120439758119988974697837311860400909085261011816336130378283448647311019235749 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G014082F00AtanShifted.lo) = N3.frac (185832359940433878710282540723944226041672138728034933350736855752236547388476882129689836120439758119988974697837311860400909085261011816336130378283448647311019235749) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G014082F00AtanPositive.lo = N3.frac (185832359940233802706587625825098899875440618697891541384714338703502026216052787469702951247949133600678560469623418619463010444704408860856523978151191476066810570331) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_2515c2f0f2e1882f
  have hBridge46 : q11EdgeS005G014082F00AtanPositive.hi = N3.frac (185832359940433878710282540723944226041672138728034933350736855752236547388476882129689836120439758119988974697837311860400909085261011816336130378283448647311019235749) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_9f927e5f4db64dd5
  have hInt47 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (185832359940233802706587625825098899875440618697891541384714338703502026216052787469702951247949133600678560469623418619463010444704408860856523978151191476066810570331 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (185832359940233802706587625825098899875440618697891541384714338703502026216052787469702951247949133600678560469623418619463010444704408860856523978151191476066810570331 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G014082F00AtanShifted.hi) = q11EdgeS005G014082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (185832359940433878710282540723944226041672138728034933350736855752236547388476882129689836120439758119988974697837311860400909085261011816336130378283448647311019235749 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (185832359940433878710282540723944226041672138728034933350736855752236547388476882129689836120439758119988974697837311860400909085261011816336130378283448647311019235749 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G014082F00AtanShifted.lo) = q11EdgeS005G014082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G014082F00AtanValue_exact : atanI q11EdgeS005G014082F00AtanArgument = q11EdgeS005G014082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G014082F00AtanArgument q11EdgeS005G014082F00AtanMagnitude q11EdgeS005G014082F00AtanPositive q11EdgeS005G014082F00AtanValue
    q11EdgeS005G014082F00AtanMagnitude_exact q11EdgeS005G014082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G014082F00AtanArgument = N3.frac (279371262483922561749) (247518587368750000000) := by simp only [q11EdgeS005G014082F00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (247518587368750000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 247518587368750000000 ≤ (279371262483922561749 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G014082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G014082F00AtanPositive.lo = N3.frac (185832359940233802706587625825098899875440618697891541384714338703502026216052787469702951247949133600678560469623418619463010444704408860856523978151191476066810570331) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_2515c2f0f2e1882f
  have hBridge10 : q11EdgeS005G014082F00AtanPositive.hi = N3.frac (185832359940433878710282540723944226041672138728034933350736855752236547388476882129689836120439758119988974697837311860400909085261011816336130378283448647311019235749) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_9f927e5f4db64dd5
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (929943648918 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) ≤ (185832359940233802706587625825098899875440618697891541384714338703502026216052787469702951247949133600678560469623418619463010444704408860856523978151191476066810570331 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 178386760868923282873876246599351124238792226854267842581763473510504107281156482242565940842580117320684058305904792553673955415435099194219302180075036313280741113856 rfl
  have hInt13 : (185832359940233802706587625825098899875440618697891541384714338703502026216052787469702951247949133600678560469623418619463010444704408860856523978151191476066810570331 : Int) * 1099511627776 < ((929943648918 : Int)+1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 41330682020114014098911327175700713640029028358769072247065784686878502054994052692307791051943313680713448119663584521834566560304808323939824347924963686719258886143 rfl
  have hBridge14 : (rdn q11EdgeS005G014082F00AtanPositive.lo) = N3.frac (929943648918) 1099511627776 := root129_rdn_cert (929943648918 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((929943648920 : Int)-1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) < (185832359940433878710282540723944226041672138728034933350736855752236547388476882129689836120439758119988974697837311860400909085261011816336130378283448647311019235749 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 178655210481398856824307628707163438381680458892649532275739110489073781350294988271368977473867779411575054322249510685453479684009683457265839691844085240030480564223 rfl
  have hInt17 : (185832359940433878710282540723944226041672138728034933350736855752236547388476882129689836120439758119988974697837311860400909085261011816336130378283448647311019235749 : Int) * 1099511627776 ≤ (929943648920 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 41062232407638440148479945067888399497140796320387382553090147708308827985855546663504754420655651589822452103318866390055042291730224060893286836155914759969519435776 rfl
  have hBridge18 : (rup q11EdgeS005G014082F00AtanPositive.hi) = N3.frac (929943648920) 1099511627776 := root129_rup_cert (929943648920 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G014082F00AtanValue.lo = N3.frac (464971824459) (549755813888) := by simp only [q11EdgeS005G014082F00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G014082F00AtanValue.hi = N3.frac (116242956115) (137438953472) := by simp only [q11EdgeS005G014082F00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (929943648918 : Int) * 549755813888 = (464971824459 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G014082F00AtanPositive.lo) = q11EdgeS005G014082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (929943648920 : Int) * 137438953472 = (116242956115 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G014082F00AtanPositive.hi) = q11EdgeS005G014082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G014082F00 : EV := ⟨⟨((328832052745 : Rat) / 1099511627776), ((328832054541 : Rat) / 1099511627776)⟩, ⟨((1087132952967 : Rat) / 2199023255552), ((1087132955889 : Rat) / 2199023255552)⟩, ⟨((464971824459 : Rat) / 549755813888), ((116242956115 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS005G014082F00AtU_exact : edge q11EdgeS005G014082F00U q11EdgeS005G014082Y = q11EdgeS005G014082F00 := by
  refine q11Edge082_exact q11EdgeS005G014082F00U q11EdgeS005G014082Y q11EdgeS005G014082F00LogArgument q11EdgeS005G014082F00AtanArgument q11EdgeS005G014082F00LogValue q11EdgeS005G014082F00AtanValue q11EdgeS005G014082F00
    q11EdgeS005G014082F00LogArgument_exact q11EdgeS005G014082F00AtanArgument_exact q11EdgeS005G014082F00LogValue_exact q11EdgeS005G014082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G014082F00U = N3.frac (279371262483922561749) (227664057987200005000) := by simp only [q11EdgeS005G014082F00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 227664057987200005000 ≤ (279371262483922561749 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G014082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (45532811597440001 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 45532811597440001 ≤ (49503717473750000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G014082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G014082F00LogValue.lo = N3.frac (1087132952967) (1099511627776) := by simp only [q11EdgeS005G014082F00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G014082F00LogValue.hi = N3.frac (1087132955889) (1099511627776) := by simp only [q11EdgeS005G014082F00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (1087132952967 : Int) * (2199023255552 : Int) = (1087132952967 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082F00LogValue.lo) = N3.frac (1087132952967) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (1087132955889 : Int) * (2199023255552 : Int) = (1087132955889 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082F00LogValue.hi) = N3.frac (1087132955889) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G014082F00AtanValue.lo = N3.frac (464971824459) (549755813888) := by simp only [q11EdgeS005G014082F00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G014082F00AtanValue.hi = N3.frac (116242956115) (137438953472) := by simp only [q11EdgeS005G014082F00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((1087132952967 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1111890302585 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082F00LogValue.lo) - (1 : Rat)) = N3.frac (-1111890302585) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (227664057987200005000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (100127711593438372668010135552000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (279371262483922561749 : Int) * (-1111890302585 : Int) * (100127711593438372668010135552000 : Int) = (-62126039515360423176160791364233 : Int) * 227664057987200005000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G014082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082F00LogValue.lo) - (1 : Rat))) = N3.frac (-62126039515360423176160791364233) (100127711593438372668010135552000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (45532811597440001 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (1564495493647474572937658368 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (49503717473750000 : Int) * (464971824459 : Int) * (1564495493647474572937658368 : Int) = (1438614614454525996278203125 : Int) * 45532811597440001 * 549755813888 := by decide +kernel
  have hBridge52 : (q11EdgeS005G014082Y * q11EdgeS005G014082F00AtanValue.lo) = N3.frac (1438614614454525996278203125) (1564495493647474572937658368) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (100127711593438372668010135552000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (1564495493647474572937658368 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (100127711593438372668010135552000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-62126039515360423176160791364233 : Int) * 1564495493647474572937658368 + (1438614614454525996278203125 : Int) * 100127711593438372668010135552000) * (100127711593438372668010135552000 : Int) = (29945295809729240585644208635767 : Int) * 100127711593438372668010135552000 * 1564495493647474572937658368 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G014082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G014082Y * q11EdgeS005G014082F00AtanValue.lo)) = N3.frac (29945295809729240585644208635767) (100127711593438372668010135552000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((1087132955889 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1111890299663 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082F00LogValue.hi) - (1 : Rat)) = N3.frac (-1111890299663) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (227664057987200005000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (500638557967191863340050677760000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (279371262483922561749 : Int) * (-1111890299663 : Int) * (500638557967191863340050677760000 : Int) = (-310630196760479286902782231390587 : Int) * 227664057987200005000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G014082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082F00LogValue.hi) - (1 : Rat))) = N3.frac (-310630196760479286902782231390587) (500638557967191863340050677760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (45532811597440001 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (391123873411868643234414592 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (49503717473750000 : Int) * (116242956115 : Int) * (391123873411868643234414592 : Int) = (359653653614404994655078125 : Int) * 45532811597440001 * 137438953472 := by decide +kernel
  have hBridge72 : (q11EdgeS005G014082Y * q11EdgeS005G014082F00AtanValue.hi) = N3.frac (359653653614404994655078125) (391123873411868643234414592) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (500638557967191863340050677760000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (391123873411868643234414592 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (29449326939246580196473569280000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-310630196760479286902782231390587 : Int) * 391123873411868643234414592 + (359653653614404994655078125 : Int) * 500638557967191863340050677760000) * (29449326939246580196473569280000 : Int) = (8807439992115241544453986388789 : Int) * 500638557967191863340050677760000 * 391123873411868643234414592 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G014082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G014082Y * q11EdgeS005G014082F00AtanValue.hi)) = N3.frac (8807439992115241544453986388789) (29449326939246580196473569280000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (100127711593438372668010135552000 : Nat) := by decide +kernel
  have hInt79 : (328832052745 : Int) * 100127711593438372668010135552000 ≤ (29945295809729240585644208635767 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (29945295809729240585644208635767 : Int) * 1099511627776 < ((328832052745 : Int)+1) * 100127711593438372668010135552000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G014082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G014082Y * q11EdgeS005G014082F00AtanValue.lo))) = N3.frac (328832052745) 1099511627776 := root129_rdn_cert (328832052745 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (29449326939246580196473569280000 : Nat) := by decide +kernel
  have hInt83 : ((328832054541 : Int)-1) * 29449326939246580196473569280000 < (8807439992115241544453986388789 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (8807439992115241544453986388789 : Int) * 1099511627776 ≤ (328832054541 : Int) * 29449326939246580196473569280000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G014082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G014082Y * q11EdgeS005G014082F00AtanValue.hi))) = N3.frac (328832054541) 1099511627776 := root129_rup_cert (328832054541 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G014082F00.g.lo = N3.frac (328832052745) (1099511627776) := by simp only [q11EdgeS005G014082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (328832052745 : Int) * 1099511627776 = (328832052745 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G014082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G014082Y * q11EdgeS005G014082F00AtanValue.lo))) = q11EdgeS005G014082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G014082F00.g.hi = N3.frac (328832054541) (1099511627776) := by simp only [q11EdgeS005G014082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (328832054541 : Int) * 1099511627776 = (328832054541 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G014082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G014082Y * q11EdgeS005G014082F00AtanValue.hi))) = q11EdgeS005G014082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G014082F00.l.lo = N3.frac (1087132952967) (2199023255552) := by simp only [q11EdgeS005G014082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (1087132952967 : Int) * 2199023255552 = (1087132952967 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082F00LogValue.lo) = q11EdgeS005G014082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G014082F00.l.hi = N3.frac (1087132955889) (2199023255552) := by simp only [q11EdgeS005G014082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1087132955889 : Int) * 2199023255552 = (1087132955889 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082F00LogValue.hi) = q11EdgeS005G014082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G014082F00.a.lo = N3.frac (464971824459) (549755813888) := by simp only [q11EdgeS005G014082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (464971824459 : Int) * 549755813888 = (464971824459 : Int) * 549755813888 := by decide +kernel
  have hBridge110 : q11EdgeS005G014082F00AtanValue.lo = q11EdgeS005G014082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G014082F00.a.hi = N3.frac (116242956115) (137438953472) := by simp only [q11EdgeS005G014082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (116242956115 : Int) * 137438953472 = (116242956115 : Int) * 137438953472 := by decide +kernel
  have hBridge115 : q11EdgeS005G014082F00AtanValue.hi = q11EdgeS005G014082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G014082F00_exact : edge (q11EdgeS005G014082X + frequencyEdge 0) q11EdgeS005G014082Y = q11EdgeS005G014082F00 := by
  rw [q11EdgeS005G014082F00U_exact]
  exact q11EdgeS005G014082F00AtU_exact

end Li2Lean.P0.Q11Data
end
