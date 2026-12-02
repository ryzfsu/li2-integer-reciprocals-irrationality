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

def q11EdgeS005G014082P02U : Rat := ((51707204496722556749 : Rat) / 227664057987200005000)
def q11EdgeS005G014082P02LogArgument : Rat := ((63939086089887412441654100475263525449001 : Rat) / 51830923299199166392004419872000025000000)
def q11EdgeS005G014082P02AtanArgument : Rat := ((51707204496722556749 : Rat) / 247518587368750000000)
theorem q11EdgeS005G014082P02U_exact : q11EdgeS005G014082X - pinnedEdge 2 = q11EdgeS005G014082P02U := by
  have hBridge1 : q11EdgeS005G014082X = N3.frac (165539233490322559249) (227664057987200005000) := by simp only [q11EdgeS005G014082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (227664057987200005000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (227664057987200005000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((165539233490322559249 : Int) * 32 - (16 : Int) * 227664057987200005000) * (227664057987200005000 : Int) = (51707204496722556749 : Int) * 227664057987200005000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G014082X - pinnedEdge 2) = N3.frac (51707204496722556749) (227664057987200005000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G014082P02U = N3.frac (51707204496722556749) (227664057987200005000) := by simp only [q11EdgeS005G014082P02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (227664057987200005000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (227664057987200005000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (51707204496722556749 : Int) * 227664057987200005000 = (51707204496722556749 : Int) * 227664057987200005000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G014082X - pinnedEdge 2) = q11EdgeS005G014082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G014082P02LogArgument_exact : q11EdgeS005G014082P02U ^ 2 + q11EdgeS005G014082Y ^ 2 = q11EdgeS005G014082P02LogArgument := by
  have hBridge1 : q11EdgeS005G014082P02U = N3.frac (51707204496722556749) (227664057987200005000) := by simp only [q11EdgeS005G014082P02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (227664057987200005000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (227664057987200005000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (51830923299199166392004419872000025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (51707204496722556749 : Int) * (51707204496722556749 : Int) * (51830923299199166392004419872000025000000 : Int) = (2673634996865885393177537975263525449001 : Int) * 227664057987200005000 * 227664057987200005000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G014082P02U * q11EdgeS005G014082P02U) = N3.frac (2673634996865885393177537975263525449001) (51830923299199166392004419872000025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082P02U ^ 2) = (q11EdgeS005G014082P02U * q11EdgeS005G014082P02U) := pow_two q11EdgeS005G014082P02U
  have hBridge8 : (q11EdgeS005G014082P02U ^ 2) = N3.frac (2673634996865885393177537975263525449001) (51830923299199166392004419872000025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((2673634996865885393177537975263525449001 : Int) * 2073236931967966655680176794880001 + (2450618043720861081939062500000000 : Int) * 51830923299199166392004419872000025000000) * (51830923299199166392004419872000025000000 : Int) = (63939086089887412441654100475263525449001 : Int) * 51830923299199166392004419872000025000000 * 2073236931967966655680176794880001 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G014082P02U ^ 2) + (q11EdgeS005G014082Y ^ 2)) = N3.frac (63939086089887412441654100475263525449001) (51830923299199166392004419872000025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G014082P02LogArgument = N3.frac (63939086089887412441654100475263525449001) (51830923299199166392004419872000025000000) := by simp only [q11EdgeS005G014082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (51830923299199166392004419872000025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (51830923299199166392004419872000025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (63939086089887412441654100475263525449001 : Int) * 51830923299199166392004419872000025000000 = (63939086089887412441654100475263525449001 : Int) * 51830923299199166392004419872000025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G014082P02U ^ 2) + (q11EdgeS005G014082Y ^ 2)) = q11EdgeS005G014082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G014082P02AtanArgument_exact : q11EdgeS005G014082P02U / q11EdgeS005G014082Y = q11EdgeS005G014082P02AtanArgument := by
  have hBridge1 : q11EdgeS005G014082P02U = N3.frac (51707204496722556749) (227664057987200005000) := by simp only [q11EdgeS005G014082P02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G014082Y = N3.frac (49503717473750000) (45532811597440001) := by simp only [q11EdgeS005G014082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (227664057987200005000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (45532811597440001 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (247518587368750000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (49503717473750000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (51707204496722556749 : Int) * 45532811597440001 * (247518587368750000000 : Int) = (51707204496722556749 : Int) * 227664057987200005000 * (49503717473750000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G014082P02U / q11EdgeS005G014082Y) = N3.frac (51707204496722556749) (247518587368750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G014082P02AtanArgument = N3.frac (51707204496722556749) (247518587368750000000) := by simp only [q11EdgeS005G014082P02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (247518587368750000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (247518587368750000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (51707204496722556749 : Int) * 247518587368750000000 = (51707204496722556749 : Int) * 247518587368750000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G014082P02U / q11EdgeS005G014082Y) = q11EdgeS005G014082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G014082P02LogK : Int := 0
def q11EdgeS005G014082P02LogDown : Rat := ((1356367283279 : Rat) / 1099511627776)
def q11EdgeS005G014082P02LogUp : Rat := ((84772955205 : Rat) / 68719476736)
def q11EdgeS005G014082P02LogY : Rat := ((256855655503 : Rat) / 2455878911055)
theorem q11EdgeS005G014082P02LogK_exact : logRed q11EdgeS005G014082P02LogArgument = q11EdgeS005G014082P02LogK := by
  have hBridge1 : q11EdgeS005G014082P02LogArgument = N3.frac (63939086089887412441654100475263525449001) (51830923299199166392004419872000025000000) := by simp only [q11EdgeS005G014082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (51830923299199166392004419872000025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (917930091323774545116555152448800551001 : Int) * 63939086089887412441654100475263525449001 + (-1132366691498931343547390440392045337389 : Int) * 51830923299199166392004419872000025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G014082P02LogArgument.num = (63939086089887412441654100475263525449001 : Int) ∧ q11EdgeS005G014082P02LogArgument.den = (51830923299199166392004419872000025000000 : Nat) := N3.canonical hInt2 (917930091323774545116555152448800551001) (-1132366691498931343547390440392045337389) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 135 ≤ 63939086089887412441654100475263525449001 := by decide +kernel
  have hInt6 : (63939086089887412441654100475263525449001 : Nat) < 2 ^ (135 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 63939086089887412441654100475263525449001 = 135 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 135 ≤ 51830923299199166392004419872000025000000 := by decide +kernel
  have hInt9 : (51830923299199166392004419872000025000000 : Nat) < 2 ^ (135 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 51830923299199166392004419872000025000000 = 135 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (51830923299199166392004419872000025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (51830923299199166392004419872000025000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (63939086089887412441654100475263525449001 : Int) * 1 * (51830923299199166392004419872000025000000 : Int) = (63939086089887412441654100475263525449001 : Int) * 51830923299199166392004419872000025000000 * (1 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G014082P02LogArgument / pow2z (0 : Int)) = N3.frac (63939086089887412441654100475263525449001) (51830923299199166392004419872000025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (51830923299199166392004419872000025000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (63939086089887412441654100475263525449001 : Int) * 3 ≤ (4 : Int) * 51830923299199166392004419872000025000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G014082P02LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (51830923299199166392004419872000025000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 51830923299199166392004419872000025000000 ≤ (63939086089887412441654100475263525449001 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G014082P02LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (135 : Int) - 135 = 0 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G014082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G014082P02LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 63939086089887412441654100475263525449001 : Int) - (Nat.log2 51830923299199166392004419872000025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G014082P02LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS005G014082P02LogDown_exact : rdn (q11EdgeS005G014082P02LogArgument / pow2z q11EdgeS005G014082P02LogK) = q11EdgeS005G014082P02LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G014082P02LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G014082P02LogK]
  have hBridge8 : pow2z q11EdgeS005G014082P02LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G014082P02LogArgument = N3.frac (63939086089887412441654100475263525449001) (51830923299199166392004419872000025000000) := by simp only [q11EdgeS005G014082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (51830923299199166392004419872000025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (51830923299199166392004419872000025000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (63939086089887412441654100475263525449001 : Int) * 1 * (51830923299199166392004419872000025000000 : Int) = (63939086089887412441654100475263525449001 : Int) * 51830923299199166392004419872000025000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G014082P02LogArgument / pow2z q11EdgeS005G014082P02LogK) = N3.frac (63939086089887412441654100475263525449001) (51830923299199166392004419872000025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (51830923299199166392004419872000025000000 : Nat) := by decide +kernel
  have hInt17 : (1356367283279 : Int) * 51830923299199166392004419872000025000000 ≤ (63939086089887412441654100475263525449001 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (63939086089887412441654100475263525449001 : Int) * 1099511627776 < ((1356367283279 : Int)+1) * 51830923299199166392004419872000025000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G014082P02LogArgument / pow2z q11EdgeS005G014082P02LogK)) = N3.frac (1356367283279) 1099511627776 := root129_rdn_cert (1356367283279 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G014082P02LogDown = N3.frac (1356367283279) (1099511627776) := by simp only [q11EdgeS005G014082P02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1356367283279 : Int) * 1099511627776 = (1356367283279 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G014082P02LogArgument / pow2z q11EdgeS005G014082P02LogK)) = q11EdgeS005G014082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G014082P02LogUp_exact : rup (q11EdgeS005G014082P02LogArgument / pow2z q11EdgeS005G014082P02LogK) = q11EdgeS005G014082P02LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G014082P02LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G014082P02LogK]
  have hBridge8 : pow2z q11EdgeS005G014082P02LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G014082P02LogArgument = N3.frac (63939086089887412441654100475263525449001) (51830923299199166392004419872000025000000) := by simp only [q11EdgeS005G014082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (51830923299199166392004419872000025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (51830923299199166392004419872000025000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (63939086089887412441654100475263525449001 : Int) * 1 * (51830923299199166392004419872000025000000 : Int) = (63939086089887412441654100475263525449001 : Int) * 51830923299199166392004419872000025000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G014082P02LogArgument / pow2z q11EdgeS005G014082P02LogK) = N3.frac (63939086089887412441654100475263525449001) (51830923299199166392004419872000025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (51830923299199166392004419872000025000000 : Nat) := by decide +kernel
  have hInt17 : ((1356367283280 : Int)-1) * 51830923299199166392004419872000025000000 < (63939086089887412441654100475263525449001 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (63939086089887412441654100475263525449001 : Int) * 1099511627776 ≤ (1356367283280 : Int) * 51830923299199166392004419872000025000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G014082P02LogArgument / pow2z q11EdgeS005G014082P02LogK)) = N3.frac (1356367283280) 1099511627776 := root129_rup_cert (1356367283280 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G014082P02LogUp = N3.frac (84772955205) (68719476736) := by simp only [q11EdgeS005G014082P02LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1356367283280 : Int) * 68719476736 = (84772955205 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G014082P02LogArgument / pow2z q11EdgeS005G014082P02LogK)) = q11EdgeS005G014082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G014082P02LogY_exact : logCoordinate q11EdgeS005G014082P02LogDown = q11EdgeS005G014082P02LogY := by
  have hBridge1 : q11EdgeS005G014082P02LogDown = N3.frac (1356367283279) (1099511627776) := by simp only [q11EdgeS005G014082P02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1356367283279 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (256855655503 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G014082P02LogDown - (1 : Rat)) = N3.frac (256855655503) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((1356367283279 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2455878911055 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G014082P02LogDown + (1 : Rat)) = N3.frac (2455878911055) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2455878911055 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2455878911055 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (256855655503 : Int) * 1099511627776 * (2455878911055 : Int) = (256855655503 : Int) * 1099511627776 * (2455878911055 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G014082P02LogDown - (1 : Rat)) / (q11EdgeS005G014082P02LogDown + (1 : Rat))) = N3.frac (256855655503) (2455878911055) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G014082P02LogDown = ((q11EdgeS005G014082P02LogDown - (1 : Rat)) / (q11EdgeS005G014082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G014082P02LogDown = N3.frac (256855655503) (2455878911055) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G014082P02LogY = N3.frac (256855655503) (2455878911055) := by simp only [q11EdgeS005G014082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2455878911055 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2455878911055 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (256855655503 : Int) * 2455878911055 = (256855655503 : Int) * 2455878911055 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G014082P02LogDown = q11EdgeS005G014082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G014082P02LogH0 : Rat := ((68534429901857520890833056022823007915891422814734264125148219078329939223870149437953106516944857118335140475126144323137852 : Rat) / 68283805018567790957702270241281977919696044044136918103576101600449117711473536125881396669610944490829210535952092314453125)
def q11EdgeS005G014082P02LogH1 : Rat := ((3798795567708299954053722058738436594238922124616395439325488111037483397645211611864163660471137303 : Rat) / 11321495909877048417328728873341166421307150544249001490890910638875058160082222830722943892926953125)
def q11EdgeS005G014082P02LogH2 : Rat := ((378380642972326296855156210582468069013682798199272563571240474658088512992 : Rat) / 1877110825949270621323278106217699438868971033806335855237708290825011453125)
def q11EdgeS005G014082P02LogH3 : Rat := ((44842523773772885115543985236204310663345159899263 : Rat) / 311226103064874815303656770200123535693890009233125)
def q11EdgeS005G014082P02LogH4 : Rat := ((826401567077611122728276 : Rat) / 7371639275934624290371475)
def q11EdgeS005G014082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G014082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G014082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G014082P02LogP1 : Rat := ((65974827763875814183009 : Rat) / 6031341225764692601213025)
def q11EdgeS005G014082P02LogP2 : Rat := ((4352677898473078963922589722640893722144294081 : Rat) / 36377076981608744645881960153261192483701429650625)
def q11EdgeS005G014082P02LogP3 : Rat := ((287167174663390322374643878517515511922712015272348772775162049469729 : Rat) / 219402564071992670024798739687783051296373237717623671391420449576949390625)
def q11EdgeS005G014082P02LogP4 : Rat := ((18945804887856019104772995043428007539062839069614910242713079809236038589290139745811634561 : Rat) / 1323291729725888776051409868312603867425511102574558615818418126621760044684935136058525909562890625)
def q11EdgeS005G014082P02LogP5 : Rat := ((1249946214324297395409541337441685358706302208949163883052966794532087164429562740873641931442210572695649083374049 : Rat) / 7981223963209222319731434184045945471133303849314704713404998888364182589652750975752371039305175330096920711994400400390625)
def q11EdgeS005G014082P02LogP6 : Rat := ((82464986204154124710637623520882408670502063582662921581590022850062344983970187462891179510859852200661503336914091583686589450087333441 : Rat) / 48137485121364848790476518680235876826467538489704450608905325583810960404318310702628508667471545142839537732389011960072149140298380592558837890625)
theorem q11EdgeS005G014082P02LogH6_exact : hsum (q11EdgeS005G014082P02LogY ^ 2) 6 0 = q11EdgeS005G014082P02LogH6 := by
  have hBridge1 : q11EdgeS005G014082P02LogY = N3.frac (256855655503) (2455878911055) := by simp only [q11EdgeS005G014082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2455878911055 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2455878911055 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6031341225764692601213025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (256855655503 : Int) * (256855655503 : Int) * (6031341225764692601213025 : Int) = (65974827763875814183009 : Int) * 2455878911055 * 2455878911055 := by decide +kernel
  have hBridge6 : (q11EdgeS005G014082P02LogY * q11EdgeS005G014082P02LogY) = N3.frac (65974827763875814183009) (6031341225764692601213025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082P02LogY ^ 2) = (q11EdgeS005G014082P02LogY * q11EdgeS005G014082P02LogY) := pow_two q11EdgeS005G014082P02LogY
  have hBridge8 : (q11EdgeS005G014082P02LogY ^ 2) = N3.frac (65974827763875814183009) (6031341225764692601213025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G014082P02LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G014082P02LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G014082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G014082P02LogH5_exact : hsum (q11EdgeS005G014082P02LogY ^ 2) 5 1 = q11EdgeS005G014082P02LogH5 := by
  have hBridge1 : q11EdgeS005G014082P02LogY = N3.frac (256855655503) (2455878911055) := by simp only [q11EdgeS005G014082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2455878911055 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2455878911055 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6031341225764692601213025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (256855655503 : Int) * (256855655503 : Int) * (6031341225764692601213025 : Int) = (65974827763875814183009 : Int) * 2455878911055 * 2455878911055 := by decide +kernel
  have hBridge6 : (q11EdgeS005G014082P02LogY * q11EdgeS005G014082P02LogY) = N3.frac (65974827763875814183009) (6031341225764692601213025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082P02LogY ^ 2) = (q11EdgeS005G014082P02LogY * q11EdgeS005G014082P02LogY) := pow_two q11EdgeS005G014082P02LogY
  have hBridge8 : (q11EdgeS005G014082P02LogY ^ 2) = N3.frac (65974827763875814183009) (6031341225764692601213025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G014082P02LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G014082P02LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G014082P02LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G014082P02LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6031341225764692601213025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (65974827763875814183009 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 6031341225764692601213025 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G014082P02LogY ^ 2) * q11EdgeS005G014082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G014082P02LogY ^ 2) * q11EdgeS005G014082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G014082P02LogY ^ 2) * q11EdgeS005G014082P02LogH6)) = q11EdgeS005G014082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G014082P02LogY ^ 2) 5 0 q11EdgeS005G014082P02LogH6 q11EdgeS005G014082P02LogH5 q11EdgeS005G014082P02LogH6_exact hBridge32
theorem q11EdgeS005G014082P02LogH4_exact : hsum (q11EdgeS005G014082P02LogY ^ 2) 4 2 = q11EdgeS005G014082P02LogH4 := by
  have hBridge1 : q11EdgeS005G014082P02LogY = N3.frac (256855655503) (2455878911055) := by simp only [q11EdgeS005G014082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2455878911055 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2455878911055 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6031341225764692601213025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (256855655503 : Int) * (256855655503 : Int) * (6031341225764692601213025 : Int) = (65974827763875814183009 : Int) * 2455878911055 * 2455878911055 := by decide +kernel
  have hBridge6 : (q11EdgeS005G014082P02LogY * q11EdgeS005G014082P02LogY) = N3.frac (65974827763875814183009) (6031341225764692601213025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082P02LogY ^ 2) = (q11EdgeS005G014082P02LogY * q11EdgeS005G014082P02LogY) := pow_two q11EdgeS005G014082P02LogY
  have hBridge8 : (q11EdgeS005G014082P02LogY ^ 2) = N3.frac (65974827763875814183009) (6031341225764692601213025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G014082P02LogH4 = N3.frac (826401567077611122728276) (7371639275934624290371475) := by simp only [q11EdgeS005G014082P02LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G014082P02LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G014082P02LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6031341225764692601213025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (66344753483411618613343275 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (65974827763875814183009 : Int) * (1 : Int) * (66344753483411618613343275 : Int) = (65974827763875814183009 : Int) * 6031341225764692601213025 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G014082P02LogY ^ 2) * q11EdgeS005G014082P02LogH5) = N3.frac (65974827763875814183009) (66344753483411618613343275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (66344753483411618613343275 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (7371639275934624290371475 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 66344753483411618613343275 + (65974827763875814183009 : Int) * 9) * (7371639275934624290371475 : Int) = (826401567077611122728276 : Int) * 9 * 66344753483411618613343275 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G014082P02LogY ^ 2) * q11EdgeS005G014082P02LogH5)) = N3.frac (826401567077611122728276) (7371639275934624290371475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7371639275934624290371475 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (7371639275934624290371475 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (826401567077611122728276 : Int) * 7371639275934624290371475 = (826401567077611122728276 : Int) * 7371639275934624290371475 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G014082P02LogY ^ 2) * q11EdgeS005G014082P02LogH5)) = q11EdgeS005G014082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G014082P02LogY ^ 2) 4 1 q11EdgeS005G014082P02LogH5 q11EdgeS005G014082P02LogH4 q11EdgeS005G014082P02LogH5_exact hBridge32
theorem q11EdgeS005G014082P02LogH3_exact : hsum (q11EdgeS005G014082P02LogY ^ 2) 3 3 = q11EdgeS005G014082P02LogH3 := by
  have hBridge1 : q11EdgeS005G014082P02LogY = N3.frac (256855655503) (2455878911055) := by simp only [q11EdgeS005G014082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2455878911055 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2455878911055 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6031341225764692601213025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (256855655503 : Int) * (256855655503 : Int) * (6031341225764692601213025 : Int) = (65974827763875814183009 : Int) * 2455878911055 * 2455878911055 := by decide +kernel
  have hBridge6 : (q11EdgeS005G014082P02LogY * q11EdgeS005G014082P02LogY) = N3.frac (65974827763875814183009) (6031341225764692601213025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082P02LogY ^ 2) = (q11EdgeS005G014082P02LogY * q11EdgeS005G014082P02LogY) := pow_two q11EdgeS005G014082P02LogY
  have hBridge8 : (q11EdgeS005G014082P02LogY ^ 2) = N3.frac (65974827763875814183009) (6031341225764692601213025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G014082P02LogH3 = N3.frac (44842523773772885115543985236204310663345159899263) (311226103064874815303656770200123535693890009233125) := by simp only [q11EdgeS005G014082P02LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G014082P02LogH4 = N3.frac (826401567077611122728276) (7371639275934624290371475) := by simp only [q11EdgeS005G014082P02LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6031341225764692601213025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (7371639275934624290371475 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (44460871866410687900522395742874790813412858461875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (65974827763875814183009 : Int) * (826401567077611122728276 : Int) * (44460871866410687900522395742874790813412858461875 : Int) = (54521701051742459288798499047074264276043062484 : Int) * 6031341225764692601213025 * 7371639275934624290371475 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G014082P02LogY ^ 2) * q11EdgeS005G014082P02LogH4) = N3.frac (54521701051742459288798499047074264276043062484) (44460871866410687900522395742874790813412858461875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (44460871866410687900522395742874790813412858461875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (311226103064874815303656770200123535693890009233125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 44460871866410687900522395742874790813412858461875 + (54521701051742459288798499047074264276043062484 : Int) * 7) * (311226103064874815303656770200123535693890009233125 : Int) = (44842523773772885115543985236204310663345159899263 : Int) * 7 * 44460871866410687900522395742874790813412858461875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G014082P02LogY ^ 2) * q11EdgeS005G014082P02LogH4)) = N3.frac (44842523773772885115543985236204310663345159899263) (311226103064874815303656770200123535693890009233125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (311226103064874815303656770200123535693890009233125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (311226103064874815303656770200123535693890009233125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (44842523773772885115543985236204310663345159899263 : Int) * 311226103064874815303656770200123535693890009233125 = (44842523773772885115543985236204310663345159899263 : Int) * 311226103064874815303656770200123535693890009233125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G014082P02LogY ^ 2) * q11EdgeS005G014082P02LogH4)) = q11EdgeS005G014082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G014082P02LogY ^ 2) 3 2 q11EdgeS005G014082P02LogH4 q11EdgeS005G014082P02LogH3 q11EdgeS005G014082P02LogH4_exact hBridge32
theorem q11EdgeS005G014082P02LogH2_exact : hsum (q11EdgeS005G014082P02LogY ^ 2) 2 4 = q11EdgeS005G014082P02LogH2 := by
  have hBridge1 : q11EdgeS005G014082P02LogY = N3.frac (256855655503) (2455878911055) := by simp only [q11EdgeS005G014082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2455878911055 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2455878911055 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6031341225764692601213025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (256855655503 : Int) * (256855655503 : Int) * (6031341225764692601213025 : Int) = (65974827763875814183009 : Int) * 2455878911055 * 2455878911055 := by decide +kernel
  have hBridge6 : (q11EdgeS005G014082P02LogY * q11EdgeS005G014082P02LogY) = N3.frac (65974827763875814183009) (6031341225764692601213025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082P02LogY ^ 2) = (q11EdgeS005G014082P02LogY * q11EdgeS005G014082P02LogY) := pow_two q11EdgeS005G014082P02LogY
  have hBridge8 : (q11EdgeS005G014082P02LogY ^ 2) = N3.frac (65974827763875814183009) (6031341225764692601213025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G014082P02LogH2 = N3.frac (378380642972326296855156210582468069013682798199272563571240474658088512992) (1877110825949270621323278106217699438868971033806335855237708290825011453125) := by simp only [q11EdgeS005G014082P02LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G014082P02LogH3 = N3.frac (44842523773772885115543985236204310663345159899263) (311226103064874815303656770200123535693890009233125) := by simp only [q11EdgeS005G014082P02LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6031341225764692601213025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (311226103064874815303656770200123535693890009233125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1877110825949270621323278106217699438868971033806335855237708290825011453125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (65974827763875814183009 : Int) * (44842523773772885115543985236204310663345159899263 : Int) * (1877110825949270621323278106217699438868971033806335855237708290825011453125 : Int) = (2958477782472172590500589338928181239888591438005392523698816493086222367 : Int) * 6031341225764692601213025 * 311226103064874815303656770200123535693890009233125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G014082P02LogY ^ 2) * q11EdgeS005G014082P02LogH3) = N3.frac (2958477782472172590500589338928181239888591438005392523698816493086222367) (1877110825949270621323278106217699438868971033806335855237708290825011453125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1877110825949270621323278106217699438868971033806335855237708290825011453125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1877110825949270621323278106217699438868971033806335855237708290825011453125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1877110825949270621323278106217699438868971033806335855237708290825011453125 + (2958477782472172590500589338928181239888591438005392523698816493086222367 : Int) * 5) * (1877110825949270621323278106217699438868971033806335855237708290825011453125 : Int) = (378380642972326296855156210582468069013682798199272563571240474658088512992 : Int) * 5 * 1877110825949270621323278106217699438868971033806335855237708290825011453125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G014082P02LogY ^ 2) * q11EdgeS005G014082P02LogH3)) = N3.frac (378380642972326296855156210582468069013682798199272563571240474658088512992) (1877110825949270621323278106217699438868971033806335855237708290825011453125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1877110825949270621323278106217699438868971033806335855237708290825011453125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1877110825949270621323278106217699438868971033806335855237708290825011453125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (378380642972326296855156210582468069013682798199272563571240474658088512992 : Int) * 1877110825949270621323278106217699438868971033806335855237708290825011453125 = (378380642972326296855156210582468069013682798199272563571240474658088512992 : Int) * 1877110825949270621323278106217699438868971033806335855237708290825011453125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G014082P02LogY ^ 2) * q11EdgeS005G014082P02LogH3)) = q11EdgeS005G014082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G014082P02LogY ^ 2) 2 3 q11EdgeS005G014082P02LogH3 q11EdgeS005G014082P02LogH2 q11EdgeS005G014082P02LogH3_exact hBridge32
theorem q11EdgeS005G014082P02LogH1_exact : hsum (q11EdgeS005G014082P02LogY ^ 2) 1 5 = q11EdgeS005G014082P02LogH1 := by
  have hBridge1 : q11EdgeS005G014082P02LogY = N3.frac (256855655503) (2455878911055) := by simp only [q11EdgeS005G014082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2455878911055 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2455878911055 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6031341225764692601213025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (256855655503 : Int) * (256855655503 : Int) * (6031341225764692601213025 : Int) = (65974827763875814183009 : Int) * 2455878911055 * 2455878911055 := by decide +kernel
  have hBridge6 : (q11EdgeS005G014082P02LogY * q11EdgeS005G014082P02LogY) = N3.frac (65974827763875814183009) (6031341225764692601213025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082P02LogY ^ 2) = (q11EdgeS005G014082P02LogY * q11EdgeS005G014082P02LogY) := pow_two q11EdgeS005G014082P02LogY
  have hBridge8 : (q11EdgeS005G014082P02LogY ^ 2) = N3.frac (65974827763875814183009) (6031341225764692601213025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G014082P02LogH1 = N3.frac (3798795567708299954053722058738436594238922124616395439325488111037483397645211611864163660471137303) (11321495909877048417328728873341166421307150544249001490890910638875058160082222830722943892926953125) := by simp only [q11EdgeS005G014082P02LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G014082P02LogH2 = N3.frac (378380642972326296855156210582468069013682798199272563571240474658088512992) (1877110825949270621323278106217699438868971033806335855237708290825011453125) := by simp only [q11EdgeS005G014082P02LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6031341225764692601213025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1877110825949270621323278106217699438868971033806335855237708290825011453125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (11321495909877048417328728873341166421307150544249001490890910638875058160082222830722943892926953125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (65974827763875814183009 : Int) * (378380642972326296855156210582468069013682798199272563571240474658088512992 : Int) * (11321495909877048417328728873341166421307150544249001490890910638875058160082222830722943892926953125 : Int) = (24963597749283814944145767624714453803205276533394942361851231412464010951137334956515696162152928 : Int) * 6031341225764692601213025 * 1877110825949270621323278106217699438868971033806335855237708290825011453125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G014082P02LogY ^ 2) * q11EdgeS005G014082P02LogH2) = N3.frac (24963597749283814944145767624714453803205276533394942361851231412464010951137334956515696162152928) (11321495909877048417328728873341166421307150544249001490890910638875058160082222830722943892926953125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (11321495909877048417328728873341166421307150544249001490890910638875058160082222830722943892926953125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11321495909877048417328728873341166421307150544249001490890910638875058160082222830722943892926953125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 11321495909877048417328728873341166421307150544249001490890910638875058160082222830722943892926953125 + (24963597749283814944145767624714453803205276533394942361851231412464010951137334956515696162152928 : Int) * 3) * (11321495909877048417328728873341166421307150544249001490890910638875058160082222830722943892926953125 : Int) = (3798795567708299954053722058738436594238922124616395439325488111037483397645211611864163660471137303 : Int) * 3 * 11321495909877048417328728873341166421307150544249001490890910638875058160082222830722943892926953125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G014082P02LogY ^ 2) * q11EdgeS005G014082P02LogH2)) = N3.frac (3798795567708299954053722058738436594238922124616395439325488111037483397645211611864163660471137303) (11321495909877048417328728873341166421307150544249001490890910638875058160082222830722943892926953125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11321495909877048417328728873341166421307150544249001490890910638875058160082222830722943892926953125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11321495909877048417328728873341166421307150544249001490890910638875058160082222830722943892926953125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (3798795567708299954053722058738436594238922124616395439325488111037483397645211611864163660471137303 : Int) * 11321495909877048417328728873341166421307150544249001490890910638875058160082222830722943892926953125 = (3798795567708299954053722058738436594238922124616395439325488111037483397645211611864163660471137303 : Int) * 11321495909877048417328728873341166421307150544249001490890910638875058160082222830722943892926953125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G014082P02LogY ^ 2) * q11EdgeS005G014082P02LogH2)) = q11EdgeS005G014082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G014082P02LogY ^ 2) 1 4 q11EdgeS005G014082P02LogH2 q11EdgeS005G014082P02LogH1 q11EdgeS005G014082P02LogH2_exact hBridge32
theorem q11EdgeS005G014082P02LogH0_exact : hsum (q11EdgeS005G014082P02LogY ^ 2) 0 6 = q11EdgeS005G014082P02LogH0 := by
  have hBridge1 : q11EdgeS005G014082P02LogY = N3.frac (256855655503) (2455878911055) := by simp only [q11EdgeS005G014082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2455878911055 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2455878911055 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6031341225764692601213025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (256855655503 : Int) * (256855655503 : Int) * (6031341225764692601213025 : Int) = (65974827763875814183009 : Int) * 2455878911055 * 2455878911055 := by decide +kernel
  have hBridge6 : (q11EdgeS005G014082P02LogY * q11EdgeS005G014082P02LogY) = N3.frac (65974827763875814183009) (6031341225764692601213025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082P02LogY ^ 2) = (q11EdgeS005G014082P02LogY * q11EdgeS005G014082P02LogY) := pow_two q11EdgeS005G014082P02LogY
  have hBridge8 : (q11EdgeS005G014082P02LogY ^ 2) = N3.frac (65974827763875814183009) (6031341225764692601213025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G014082P02LogH0 = N3.frac (68534429901857520890833056022823007915891422814734264125148219078329939223870149437953106516944857118335140475126144323137852) (68283805018567790957702270241281977919696044044136918103576101600449117711473536125881396669610944490829210535952092314453125) := by simp only [q11EdgeS005G014082P02LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G014082P02LogH1 = N3.frac (3798795567708299954053722058738436594238922124616395439325488111037483397645211611864163660471137303) (11321495909877048417328728873341166421307150544249001490890910638875058160082222830722943892926953125) := by simp only [q11EdgeS005G014082P02LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6031341225764692601213025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11321495909877048417328728873341166421307150544249001490890910638875058160082222830722943892926953125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (68283805018567790957702270241281977919696044044136918103576101600449117711473536125881396669610944490829210535952092314453125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (65974827763875814183009 : Int) * (3798795567708299954053722058738436594238922124616395439325488111037483397645211611864163660471137303 : Int) * (68283805018567790957702270241281977919696044044136918103576101600449117711473536125881396669610944490829210535952092314453125 : Int) = (250624883289729933130785781541029996195378770597346021572117477880821512396613312071709847333912627505929939174052008684727 : Int) * 6031341225764692601213025 * 11321495909877048417328728873341166421307150544249001490890910638875058160082222830722943892926953125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G014082P02LogY ^ 2) * q11EdgeS005G014082P02LogH1) = N3.frac (250624883289729933130785781541029996195378770597346021572117477880821512396613312071709847333912627505929939174052008684727) (68283805018567790957702270241281977919696044044136918103576101600449117711473536125881396669610944490829210535952092314453125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (68283805018567790957702270241281977919696044044136918103576101600449117711473536125881396669610944490829210535952092314453125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (68283805018567790957702270241281977919696044044136918103576101600449117711473536125881396669610944490829210535952092314453125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 68283805018567790957702270241281977919696044044136918103576101600449117711473536125881396669610944490829210535952092314453125 + (250624883289729933130785781541029996195378770597346021572117477880821512396613312071709847333912627505929939174052008684727 : Int) * 1) * (68283805018567790957702270241281977919696044044136918103576101600449117711473536125881396669610944490829210535952092314453125 : Int) = (68534429901857520890833056022823007915891422814734264125148219078329939223870149437953106516944857118335140475126144323137852 : Int) * 1 * 68283805018567790957702270241281977919696044044136918103576101600449117711473536125881396669610944490829210535952092314453125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G014082P02LogY ^ 2) * q11EdgeS005G014082P02LogH1)) = N3.frac (68534429901857520890833056022823007915891422814734264125148219078329939223870149437953106516944857118335140475126144323137852) (68283805018567790957702270241281977919696044044136918103576101600449117711473536125881396669610944490829210535952092314453125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (68283805018567790957702270241281977919696044044136918103576101600449117711473536125881396669610944490829210535952092314453125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (68283805018567790957702270241281977919696044044136918103576101600449117711473536125881396669610944490829210535952092314453125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (68534429901857520890833056022823007915891422814734264125148219078329939223870149437953106516944857118335140475126144323137852 : Int) * 68283805018567790957702270241281977919696044044136918103576101600449117711473536125881396669610944490829210535952092314453125 = (68534429901857520890833056022823007915891422814734264125148219078329939223870149437953106516944857118335140475126144323137852 : Int) * 68283805018567790957702270241281977919696044044136918103576101600449117711473536125881396669610944490829210535952092314453125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G014082P02LogY ^ 2) * q11EdgeS005G014082P02LogH1)) = q11EdgeS005G014082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G014082P02LogY ^ 2) 0 5 q11EdgeS005G014082P02LogH1 q11EdgeS005G014082P02LogH0 q11EdgeS005G014082P02LogH1_exact hBridge32
theorem q11EdgeS005G014082P02LogP0_exact : (q11EdgeS005G014082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G014082P02LogP0 := by
  have hBridge1 : q11EdgeS005G014082P02LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G014082P02LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G014082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G014082P02LogP1_exact : (q11EdgeS005G014082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G014082P02LogP1 := by
  have hBridge1 : q11EdgeS005G014082P02LogP1 = N3.frac (65974827763875814183009) (6031341225764692601213025) := by simp only [q11EdgeS005G014082P02LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G014082P02LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G014082P02LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G014082P02LogY = N3.frac (256855655503) (2455878911055) := by simp only [q11EdgeS005G014082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2455878911055 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2455878911055 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6031341225764692601213025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (256855655503 : Int) * (256855655503 : Int) * (6031341225764692601213025 : Int) = (65974827763875814183009 : Int) * 2455878911055 * 2455878911055 := by decide +kernel
  have hBridge8 : (q11EdgeS005G014082P02LogY * q11EdgeS005G014082P02LogY) = N3.frac (65974827763875814183009) (6031341225764692601213025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G014082P02LogY ^ 2) = (q11EdgeS005G014082P02LogY * q11EdgeS005G014082P02LogY) := pow_two q11EdgeS005G014082P02LogY
  have hBridge10 : (q11EdgeS005G014082P02LogY ^ 2) = N3.frac (65974827763875814183009) (6031341225764692601213025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6031341225764692601213025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (6031341225764692601213025 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (65974827763875814183009 : Int) * (6031341225764692601213025 : Int) = (65974827763875814183009 : Int) * 1 * 6031341225764692601213025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G014082P02LogP0 * (q11EdgeS005G014082P02LogY ^ 2)) = N3.frac (65974827763875814183009) (6031341225764692601213025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6031341225764692601213025 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (6031341225764692601213025 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (65974827763875814183009 : Int) * 6031341225764692601213025 = (65974827763875814183009 : Int) * 6031341225764692601213025 := by decide +kernel
  have hBridge19 : (q11EdgeS005G014082P02LogP0 * (q11EdgeS005G014082P02LogY ^ 2)) = q11EdgeS005G014082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G014082P02LogY ^ 2) 0 q11EdgeS005G014082P02LogP0 q11EdgeS005G014082P02LogP1 q11EdgeS005G014082P02LogP0_exact hBridge19
theorem q11EdgeS005G014082P02LogP2_exact : (q11EdgeS005G014082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G014082P02LogP2 := by
  have hBridge1 : q11EdgeS005G014082P02LogP2 = N3.frac (4352677898473078963922589722640893722144294081) (36377076981608744645881960153261192483701429650625) := by simp only [q11EdgeS005G014082P02LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G014082P02LogP1 = N3.frac (65974827763875814183009) (6031341225764692601213025) := by simp only [q11EdgeS005G014082P02LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G014082P02LogY = N3.frac (256855655503) (2455878911055) := by simp only [q11EdgeS005G014082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2455878911055 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2455878911055 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6031341225764692601213025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (256855655503 : Int) * (256855655503 : Int) * (6031341225764692601213025 : Int) = (65974827763875814183009 : Int) * 2455878911055 * 2455878911055 := by decide +kernel
  have hBridge8 : (q11EdgeS005G014082P02LogY * q11EdgeS005G014082P02LogY) = N3.frac (65974827763875814183009) (6031341225764692601213025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G014082P02LogY ^ 2) = (q11EdgeS005G014082P02LogY * q11EdgeS005G014082P02LogY) := pow_two q11EdgeS005G014082P02LogY
  have hBridge10 : (q11EdgeS005G014082P02LogY ^ 2) = N3.frac (65974827763875814183009) (6031341225764692601213025) := hBridge9.trans hBridge8
  have hInt11 : (6031341225764692601213025 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6031341225764692601213025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (36377076981608744645881960153261192483701429650625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (65974827763875814183009 : Int) * (65974827763875814183009 : Int) * (36377076981608744645881960153261192483701429650625 : Int) = (4352677898473078963922589722640893722144294081 : Int) * 6031341225764692601213025 * 6031341225764692601213025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G014082P02LogP1 * (q11EdgeS005G014082P02LogY ^ 2)) = N3.frac (4352677898473078963922589722640893722144294081) (36377076981608744645881960153261192483701429650625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (36377076981608744645881960153261192483701429650625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (36377076981608744645881960153261192483701429650625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (4352677898473078963922589722640893722144294081 : Int) * 36377076981608744645881960153261192483701429650625 = (4352677898473078963922589722640893722144294081 : Int) * 36377076981608744645881960153261192483701429650625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G014082P02LogP1 * (q11EdgeS005G014082P02LogY ^ 2)) = q11EdgeS005G014082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G014082P02LogY ^ 2) 1 q11EdgeS005G014082P02LogP1 q11EdgeS005G014082P02LogP2 q11EdgeS005G014082P02LogP1_exact hBridge19
theorem q11EdgeS005G014082P02LogP3_exact : (q11EdgeS005G014082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G014082P02LogP3 := by
  have hBridge1 : q11EdgeS005G014082P02LogP3 = N3.frac (287167174663390322374643878517515511922712015272348772775162049469729) (219402564071992670024798739687783051296373237717623671391420449576949390625) := by simp only [q11EdgeS005G014082P02LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G014082P02LogP2 = N3.frac (4352677898473078963922589722640893722144294081) (36377076981608744645881960153261192483701429650625) := by simp only [q11EdgeS005G014082P02LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G014082P02LogY = N3.frac (256855655503) (2455878911055) := by simp only [q11EdgeS005G014082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2455878911055 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2455878911055 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6031341225764692601213025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (256855655503 : Int) * (256855655503 : Int) * (6031341225764692601213025 : Int) = (65974827763875814183009 : Int) * 2455878911055 * 2455878911055 := by decide +kernel
  have hBridge8 : (q11EdgeS005G014082P02LogY * q11EdgeS005G014082P02LogY) = N3.frac (65974827763875814183009) (6031341225764692601213025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G014082P02LogY ^ 2) = (q11EdgeS005G014082P02LogY * q11EdgeS005G014082P02LogY) := pow_two q11EdgeS005G014082P02LogY
  have hBridge10 : (q11EdgeS005G014082P02LogY ^ 2) = N3.frac (65974827763875814183009) (6031341225764692601213025) := hBridge9.trans hBridge8
  have hInt11 : (36377076981608744645881960153261192483701429650625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6031341225764692601213025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (219402564071992670024798739687783051296373237717623671391420449576949390625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (4352677898473078963922589722640893722144294081 : Int) * (65974827763875814183009 : Int) * (219402564071992670024798739687783051296373237717623671391420449576949390625 : Int) = (287167174663390322374643878517515511922712015272348772775162049469729 : Int) * 36377076981608744645881960153261192483701429650625 * 6031341225764692601213025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G014082P02LogP2 * (q11EdgeS005G014082P02LogY ^ 2)) = N3.frac (287167174663390322374643878517515511922712015272348772775162049469729) (219402564071992670024798739687783051296373237717623671391420449576949390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (219402564071992670024798739687783051296373237717623671391420449576949390625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (219402564071992670024798739687783051296373237717623671391420449576949390625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (287167174663390322374643878517515511922712015272348772775162049469729 : Int) * 219402564071992670024798739687783051296373237717623671391420449576949390625 = (287167174663390322374643878517515511922712015272348772775162049469729 : Int) * 219402564071992670024798739687783051296373237717623671391420449576949390625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G014082P02LogP2 * (q11EdgeS005G014082P02LogY ^ 2)) = q11EdgeS005G014082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G014082P02LogY ^ 2) 2 q11EdgeS005G014082P02LogP2 q11EdgeS005G014082P02LogP3 q11EdgeS005G014082P02LogP2_exact hBridge19
theorem q11EdgeS005G014082P02LogP4_exact : (q11EdgeS005G014082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G014082P02LogP4 := by
  have hBridge1 : q11EdgeS005G014082P02LogP4 = N3.frac (18945804887856019104772995043428007539062839069614910242713079809236038589290139745811634561) (1323291729725888776051409868312603867425511102574558615818418126621760044684935136058525909562890625) := by simp only [q11EdgeS005G014082P02LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G014082P02LogP3 = N3.frac (287167174663390322374643878517515511922712015272348772775162049469729) (219402564071992670024798739687783051296373237717623671391420449576949390625) := by simp only [q11EdgeS005G014082P02LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G014082P02LogY = N3.frac (256855655503) (2455878911055) := by simp only [q11EdgeS005G014082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2455878911055 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2455878911055 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6031341225764692601213025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (256855655503 : Int) * (256855655503 : Int) * (6031341225764692601213025 : Int) = (65974827763875814183009 : Int) * 2455878911055 * 2455878911055 := by decide +kernel
  have hBridge8 : (q11EdgeS005G014082P02LogY * q11EdgeS005G014082P02LogY) = N3.frac (65974827763875814183009) (6031341225764692601213025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G014082P02LogY ^ 2) = (q11EdgeS005G014082P02LogY * q11EdgeS005G014082P02LogY) := pow_two q11EdgeS005G014082P02LogY
  have hBridge10 : (q11EdgeS005G014082P02LogY ^ 2) = N3.frac (65974827763875814183009) (6031341225764692601213025) := hBridge9.trans hBridge8
  have hInt11 : (219402564071992670024798739687783051296373237717623671391420449576949390625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6031341225764692601213025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1323291729725888776051409868312603867425511102574558615818418126621760044684935136058525909562890625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (287167174663390322374643878517515511922712015272348772775162049469729 : Int) * (65974827763875814183009 : Int) * (1323291729725888776051409868312603867425511102574558615818418126621760044684935136058525909562890625 : Int) = (18945804887856019104772995043428007539062839069614910242713079809236038589290139745811634561 : Int) * 219402564071992670024798739687783051296373237717623671391420449576949390625 * 6031341225764692601213025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G014082P02LogP3 * (q11EdgeS005G014082P02LogY ^ 2)) = N3.frac (18945804887856019104772995043428007539062839069614910242713079809236038589290139745811634561) (1323291729725888776051409868312603867425511102574558615818418126621760044684935136058525909562890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1323291729725888776051409868312603867425511102574558615818418126621760044684935136058525909562890625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1323291729725888776051409868312603867425511102574558615818418126621760044684935136058525909562890625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (18945804887856019104772995043428007539062839069614910242713079809236038589290139745811634561 : Int) * 1323291729725888776051409868312603867425511102574558615818418126621760044684935136058525909562890625 = (18945804887856019104772995043428007539062839069614910242713079809236038589290139745811634561 : Int) * 1323291729725888776051409868312603867425511102574558615818418126621760044684935136058525909562890625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G014082P02LogP3 * (q11EdgeS005G014082P02LogY ^ 2)) = q11EdgeS005G014082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G014082P02LogY ^ 2) 3 q11EdgeS005G014082P02LogP3 q11EdgeS005G014082P02LogP4 q11EdgeS005G014082P02LogP3_exact hBridge19
theorem q11EdgeS005G014082P02LogP5_exact : (q11EdgeS005G014082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G014082P02LogP5 := by
  have hBridge1 : q11EdgeS005G014082P02LogP5 = N3.frac (1249946214324297395409541337441685358706302208949163883052966794532087164429562740873641931442210572695649083374049) (7981223963209222319731434184045945471133303849314704713404998888364182589652750975752371039305175330096920711994400400390625) := by simp only [q11EdgeS005G014082P02LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G014082P02LogP4 = N3.frac (18945804887856019104772995043428007539062839069614910242713079809236038589290139745811634561) (1323291729725888776051409868312603867425511102574558615818418126621760044684935136058525909562890625) := by simp only [q11EdgeS005G014082P02LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G014082P02LogY = N3.frac (256855655503) (2455878911055) := by simp only [q11EdgeS005G014082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2455878911055 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2455878911055 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6031341225764692601213025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (256855655503 : Int) * (256855655503 : Int) * (6031341225764692601213025 : Int) = (65974827763875814183009 : Int) * 2455878911055 * 2455878911055 := by decide +kernel
  have hBridge8 : (q11EdgeS005G014082P02LogY * q11EdgeS005G014082P02LogY) = N3.frac (65974827763875814183009) (6031341225764692601213025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G014082P02LogY ^ 2) = (q11EdgeS005G014082P02LogY * q11EdgeS005G014082P02LogY) := pow_two q11EdgeS005G014082P02LogY
  have hBridge10 : (q11EdgeS005G014082P02LogY ^ 2) = N3.frac (65974827763875814183009) (6031341225764692601213025) := hBridge9.trans hBridge8
  have hInt11 : (1323291729725888776051409868312603867425511102574558615818418126621760044684935136058525909562890625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6031341225764692601213025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (7981223963209222319731434184045945471133303849314704713404998888364182589652750975752371039305175330096920711994400400390625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (18945804887856019104772995043428007539062839069614910242713079809236038589290139745811634561 : Int) * (65974827763875814183009 : Int) * (7981223963209222319731434184045945471133303849314704713404998888364182589652750975752371039305175330096920711994400400390625 : Int) = (1249946214324297395409541337441685358706302208949163883052966794532087164429562740873641931442210572695649083374049 : Int) * 1323291729725888776051409868312603867425511102574558615818418126621760044684935136058525909562890625 * 6031341225764692601213025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G014082P02LogP4 * (q11EdgeS005G014082P02LogY ^ 2)) = N3.frac (1249946214324297395409541337441685358706302208949163883052966794532087164429562740873641931442210572695649083374049) (7981223963209222319731434184045945471133303849314704713404998888364182589652750975752371039305175330096920711994400400390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7981223963209222319731434184045945471133303849314704713404998888364182589652750975752371039305175330096920711994400400390625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (7981223963209222319731434184045945471133303849314704713404998888364182589652750975752371039305175330096920711994400400390625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1249946214324297395409541337441685358706302208949163883052966794532087164429562740873641931442210572695649083374049 : Int) * 7981223963209222319731434184045945471133303849314704713404998888364182589652750975752371039305175330096920711994400400390625 = (1249946214324297395409541337441685358706302208949163883052966794532087164429562740873641931442210572695649083374049 : Int) * 7981223963209222319731434184045945471133303849314704713404998888364182589652750975752371039305175330096920711994400400390625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G014082P02LogP4 * (q11EdgeS005G014082P02LogY ^ 2)) = q11EdgeS005G014082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G014082P02LogY ^ 2) 4 q11EdgeS005G014082P02LogP4 q11EdgeS005G014082P02LogP5 q11EdgeS005G014082P02LogP4_exact hBridge19
theorem q11EdgeS005G014082P02LogP6_exact : (q11EdgeS005G014082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G014082P02LogP6 := by
  have hBridge1 : q11EdgeS005G014082P02LogP6 = N3.frac (82464986204154124710637623520882408670502063582662921581590022850062344983970187462891179510859852200661503336914091583686589450087333441) (48137485121364848790476518680235876826467538489704450608905325583810960404318310702628508667471545142839537732389011960072149140298380592558837890625) := by simp only [q11EdgeS005G014082P02LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G014082P02LogP5 = N3.frac (1249946214324297395409541337441685358706302208949163883052966794532087164429562740873641931442210572695649083374049) (7981223963209222319731434184045945471133303849314704713404998888364182589652750975752371039305175330096920711994400400390625) := by simp only [q11EdgeS005G014082P02LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G014082P02LogY = N3.frac (256855655503) (2455878911055) := by simp only [q11EdgeS005G014082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2455878911055 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2455878911055 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6031341225764692601213025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (256855655503 : Int) * (256855655503 : Int) * (6031341225764692601213025 : Int) = (65974827763875814183009 : Int) * 2455878911055 * 2455878911055 := by decide +kernel
  have hBridge8 : (q11EdgeS005G014082P02LogY * q11EdgeS005G014082P02LogY) = N3.frac (65974827763875814183009) (6031341225764692601213025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G014082P02LogY ^ 2) = (q11EdgeS005G014082P02LogY * q11EdgeS005G014082P02LogY) := pow_two q11EdgeS005G014082P02LogY
  have hBridge10 : (q11EdgeS005G014082P02LogY ^ 2) = N3.frac (65974827763875814183009) (6031341225764692601213025) := hBridge9.trans hBridge8
  have hInt11 : (7981223963209222319731434184045945471133303849314704713404998888364182589652750975752371039305175330096920711994400400390625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6031341225764692601213025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (48137485121364848790476518680235876826467538489704450608905325583810960404318310702628508667471545142839537732389011960072149140298380592558837890625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1249946214324297395409541337441685358706302208949163883052966794532087164429562740873641931442210572695649083374049 : Int) * (65974827763875814183009 : Int) * (48137485121364848790476518680235876826467538489704450608905325583810960404318310702628508667471545142839537732389011960072149140298380592558837890625 : Int) = (82464986204154124710637623520882408670502063582662921581590022850062344983970187462891179510859852200661503336914091583686589450087333441 : Int) * 7981223963209222319731434184045945471133303849314704713404998888364182589652750975752371039305175330096920711994400400390625 * 6031341225764692601213025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G014082P02LogP5 * (q11EdgeS005G014082P02LogY ^ 2)) = N3.frac (82464986204154124710637623520882408670502063582662921581590022850062344983970187462891179510859852200661503336914091583686589450087333441) (48137485121364848790476518680235876826467538489704450608905325583810960404318310702628508667471545142839537732389011960072149140298380592558837890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (48137485121364848790476518680235876826467538489704450608905325583810960404318310702628508667471545142839537732389011960072149140298380592558837890625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (48137485121364848790476518680235876826467538489704450608905325583810960404318310702628508667471545142839537732389011960072149140298380592558837890625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (82464986204154124710637623520882408670502063582662921581590022850062344983970187462891179510859852200661503336914091583686589450087333441 : Int) * 48137485121364848790476518680235876826467538489704450608905325583810960404318310702628508667471545142839537732389011960072149140298380592558837890625 = (82464986204154124710637623520882408670502063582662921581590022850062344983970187462891179510859852200661503336914091583686589450087333441 : Int) * 48137485121364848790476518680235876826467538489704450608905325583810960404318310702628508667471545142839537732389011960072149140298380592558837890625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G014082P02LogP5 * (q11EdgeS005G014082P02LogY ^ 2)) = q11EdgeS005G014082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G014082P02LogY ^ 2) 5 q11EdgeS005G014082P02LogP5 q11EdgeS005G014082P02LogP6 q11EdgeS005G014082P02LogP5_exact hBridge19
def q11EdgeS005G014082P02LogPositive : QI := ⟨((230835763901 : Rat) / 1099511627776), ((3606808811 : Rat) / 17179869184)⟩
theorem q11EdgeS005G014082P02LogPositive_exact : logPos q11EdgeS005G014082P02LogArgument q11EdgeS005G014082P02LogK = q11EdgeS005G014082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G014082P02LogArgument q11EdgeS005G014082P02LogK q11EdgeS005G014082P02LogDown q11EdgeS005G014082P02LogUp q11EdgeS005G014082P02LogY q11EdgeS005G014082P02LogH0 q11EdgeS005G014082P02LogP6 q11EdgeS005G014082P02LogPositive
    q11EdgeS005G014082P02LogDown_exact q11EdgeS005G014082P02LogUp_exact q11EdgeS005G014082P02LogY_exact q11EdgeS005G014082P02LogH0_exact q11EdgeS005G014082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G014082P02LogDown = N3.frac (1356367283279) (1099511627776) := by simp only [q11EdgeS005G014082P02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G014082P02LogUp = N3.frac (84772955205) (68719476736) := by simp only [q11EdgeS005G014082P02LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G014082P02LogY = N3.frac (256855655503) (2455878911055) := by simp only [q11EdgeS005G014082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G014082P02LogH0 = N3.frac (68534429901857520890833056022823007915891422814734264125148219078329939223870149437953106516944857118335140475126144323137852) (68283805018567790957702270241281977919696044044136918103576101600449117711473536125881396669610944490829210535952092314453125) := by simp only [q11EdgeS005G014082P02LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G014082P02LogP6 = N3.frac (82464986204154124710637623520882408670502063582662921581590022850062344983970187462891179510859852200661503336914091583686589450087333441) (48137485121364848790476518680235876826467538489704450608905325583810960404318310702628508667471545142839537732389011960072149140298380592558837890625) := by simp only [q11EdgeS005G014082P02LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (1356367283279 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G014082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (2455878911055 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 2455878911055 ≤ (256855655503 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G014082P02LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2455878911055 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (68283805018567790957702270241281977919696044044136918103576101600449117711473536125881396669610944490829210535952092314453125 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (167696756711692210512898727005060916040619674883706292789534192099833021904189141580279807855046629966647693005019357400867975262841796875 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (256855655503 : Int) * (68534429901857520890833056022823007915891422814734264125148219078329939223870149437953106516944857118335140475126144323137852 : Int) * (167696756711692210512898727005060916040619674883706292789534192099833021904189141580279807855046629966647693005019357400867975262841796875 : Int) = (17603455916966017485725441108482925826786449297653898738619282638397487041857318298440012200985052452034648146778112666732555225291399556 : Int) * 2455878911055 * 68283805018567790957702270241281977919696044044136918103576101600449117711473536125881396669610944490829210535952092314453125 := by decide +kernel
  have hBridge21 : (q11EdgeS005G014082P02LogY * q11EdgeS005G014082P02LogH0) = N3.frac (17603455916966017485725441108482925826786449297653898738619282638397487041857318298440012200985052452034648146778112666732555225291399556) (167696756711692210512898727005060916040619674883706292789534192099833021904189141580279807855046629966647693005019357400867975262841796875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (167696756711692210512898727005060916040619674883706292789534192099833021904189141580279807855046629966647693005019357400867975262841796875 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (167696756711692210512898727005060916040619674883706292789534192099833021904189141580279807855046629966647693005019357400867975262841796875 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (17603455916966017485725441108482925826786449297653898738619282638397487041857318298440012200985052452034648146778112666732555225291399556 : Int) * (167696756711692210512898727005060916040619674883706292789534192099833021904189141580279807855046629966647693005019357400867975262841796875 : Int) = (35206911833932034971450882216965851653572898595307797477238565276794974083714636596880024401970104904069296293556225333465110450582799112 : Int) * 1 * 167696756711692210512898727005060916040619674883706292789534192099833021904189141580279807855046629966647693005019357400867975262841796875 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G014082P02LogY * q11EdgeS005G014082P02LogH0)) = N3.frac (35206911833932034971450882216965851653572898595307797477238565276794974083714636596880024401970104904069296293556225333465110450582799112) (167696756711692210512898727005060916040619674883706292789534192099833021904189141580279807855046629966647693005019357400867975262841796875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2455878911055 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (48137485121364848790476518680235876826467538489704450608905325583810960404318310702628508667471545142839537732389011960072149140298380592558837890625 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (118219834540783769362910206550965050931128207628401665490185442680359893574730975407968453792468647385595038356819110696149360769909541347433344434844398193359375 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (256855655503 : Int) * (82464986204154124710637623520882408670502063582662921581590022850062344983970187462891179510859852200661503336914091583686589450087333441 : Int) * (118219834540783769362910206550965050931128207628401665490185442680359893574730975407968453792468647385595038356819110696149360769909541347433344434844398193359375 : Int) = (21181598087513859484192036986550381888043338281639069349132390816157511905274986528190706400818750244166607529820490850925594314512626331585387575823 : Int) * 2455878911055 * 48137485121364848790476518680235876826467538489704450608905325583810960404318310702628508667471545142839537732389011960072149140298380592558837890625 := by decide +kernel
  have hBridge31 : (q11EdgeS005G014082P02LogY * q11EdgeS005G014082P02LogP6) = N3.frac (21181598087513859484192036986550381888043338281639069349132390816157511905274986528190706400818750244166607529820490850925594314512626331585387575823) (118219834540783769362910206550965050931128207628401665490185442680359893574730975407968453792468647385595038356819110696149360769909541347433344434844398193359375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2455878911055 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2455878911055 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (6031341225764692601213025 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (256855655503 : Int) * (256855655503 : Int) * (6031341225764692601213025 : Int) = (65974827763875814183009 : Int) * 2455878911055 * 2455878911055 := by decide +kernel
  have hBridge36 : (q11EdgeS005G014082P02LogY * q11EdgeS005G014082P02LogY) = N3.frac (65974827763875814183009) (6031341225764692601213025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G014082P02LogY ^ 2) = (q11EdgeS005G014082P02LogY * q11EdgeS005G014082P02LogY) := pow_two q11EdgeS005G014082P02LogY
  have hBridge38 : (q11EdgeS005G014082P02LogY ^ 2) = N3.frac (65974827763875814183009) (6031341225764692601213025) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (6031341225764692601213025 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (6031341225764692601213025 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 6031341225764692601213025 - (65974827763875814183009 : Int) * 1) * (6031341225764692601213025 : Int) = (5965366398000816787030016 : Int) * 1 * 6031341225764692601213025 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G014082P02LogY ^ 2)) = N3.frac (5965366398000816787030016) (6031341225764692601213025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (118219834540783769362910206550965050931128207628401665490185442680359893574730975407968453792468647385595038356819110696149360769909541347433344434844398193359375 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (6031341225764692601213025 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (116926667245127531553644369273139574702024822893018707702271596134772608475834164509038543782393055189992853054106596247233278079185369502032426382131200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (5965366398000816787030016 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (21181598087513859484192036986550381888043338281639069349132390816157511905274986528190706400818750244166607529820490850925594314512626331585387575823 : Int) * 6031341225764692601213025 * (116926667245127531553644369273139574702024822893018707702271596134772608475834164509038543782393055189992853054106596247233278079185369502032426382131200000000000 : Int) = (21181598087513859484192036986550381888043338281639069349132390816157511905274986528190706400818750244166607529820490850925594314512626331585387575823 : Int) * 118219834540783769362910206550965050931128207628401665490185442680359893574730975407968453792468647385595038356819110696149360769909541347433344434844398193359375 * (5965366398000816787030016 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G014082P02LogY * q11EdgeS005G014082P02LogP6) / ((1 : Rat) - (q11EdgeS005G014082P02LogY ^ 2))) = N3.frac (21181598087513859484192036986550381888043338281639069349132390816157511905274986528190706400818750244166607529820490850925594314512626331585387575823) (116926667245127531553644369273139574702024822893018707702271596134772608475834164509038543782393055189992853054106596247233278079185369502032426382131200000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (116926667245127531553644369273139574702024822893018707702271596134772608475834164509038543782393055189992853054106596247233278079185369502032426382131200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (58463333622563765776822184636569787351012411446509353851135798067386304237917082254519271891196527594996426527053298123616639039592684751016213191065600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (21181598087513859484192036986550381888043338281639069349132390816157511905274986528190706400818750244166607529820490850925594314512626331585387575823 : Int) * (58463333622563765776822184636569787351012411446509353851135798067386304237917082254519271891196527594996426527053298123616639039592684751016213191065600000000000 : Int) = (21181598087513859484192036986550381888043338281639069349132390816157511905274986528190706400818750244166607529820490850925594314512626331585387575823 : Int) * 1 * 116926667245127531553644369273139574702024822893018707702271596134772608475834164509038543782393055189992853054106596247233278079185369502032426382131200000000000 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G014082P02LogY * q11EdgeS005G014082P02LogP6) / ((1 : Rat) - (q11EdgeS005G014082P02LogY ^ 2)))) = N3.frac (21181598087513859484192036986550381888043338281639069349132390816157511905274986528190706400818750244166607529820490850925594314512626331585387575823) (58463333622563765776822184636569787351012411446509353851135798067386304237917082254519271891196527594996426527053298123616639039592684751016213191065600000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS005G014082P02LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS005G014082P02LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS005G014082P02LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G014082P02LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((84772955205 : Int) * 1099511627776 - (1356367283279 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := by decide +kernel
  have hBridge70 : (q11EdgeS005G014082P02LogUp - q11EdgeS005G014082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1356367283279 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1356367283279 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 1099511627776 * (1356367283279 : Int) = (1 : Int) * 1099511627776 * (1356367283279 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G014082P02LogUp - q11EdgeS005G014082P02LogDown) / q11EdgeS005G014082P02LogDown) = N3.frac (1) (1356367283279) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (167696756711692210512898727005060916040619674883706292789534192099833021904189141580279807855046629966647693005019357400867975262841796875 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (58463333622563765776822184636569787351012411446509353851135798067386304237917082254519271891196527594996426527053298123616639039592684751016213191065600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (4501676688937409964815308217015873626027955681381220246537456451188745426319615333597983935622132624814724842583103955518481206048636725828248415712051200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((35206911833932034971450882216965851653572898595307797477238565276794974083714636596880024401970104904069296293556225333465110450582799112 : Int) * 58463333622563765776822184636569787351012411446509353851135798067386304237917082254519271891196527594996426527053298123616639039592684751016213191065600000000000 - (21181598087513859484192036986550381888043338281639069349132390816157511905274986528190706400818750244166607529820490850925594314512626331585387575823 : Int) * 167696756711692210512898727005060916040619674883706292789534192099833021904189141580279807855046629966647693005019357400867975262841796875) * (4501676688937409964815308217015873626027955681381220246537456451188745426319615333597983935622132624814724842583103955518481206048636725828248415712051200000000000 : Int) = (945099579740188650772592278498114366367043780806863635200414017827733790284301352777738455819930359880476159768444464823070048824932170086078201540571364146317693 : Int) * 167696756711692210512898727005060916040619674883706292789534192099833021904189141580279807855046629966647693005019357400867975262841796875 * 58463333622563765776822184636569787351012411446509353851135798067386304237917082254519271891196527594996426527053298123616639039592684751016213191065600000000000 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G014082P02LogY * q11EdgeS005G014082P02LogH0)) - ((2 : Rat) * ((q11EdgeS005G014082P02LogY * q11EdgeS005G014082P02LogP6) / ((1 : Rat) - (q11EdgeS005G014082P02LogY ^ 2))))) = N3.frac (945099579740188650772592278498114366367043780806863635200414017827733790284301352777738455819930359880476159768444464823070048824932170086078201540571364146317693) (4501676688937409964815308217015873626027955681381220246537456451188745426319615333597983935622132624814724842583103955518481206048636725828248415712051200000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G014082P02LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (4501676688937409964815308217015873626027955681381220246537456451188745426319615333597983935622132624814724842583103955518481206048636725828248415712051200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (4501676688937409964815308217015873626027955681381220246537456451188745426319615333597983935622132624814724842583103955518481206048636725828248415712051200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((945099579740188650772592278498114366367043780806863635200414017827733790284301352777738455819930359880476159768444464823070048824932170086078201540571364146317693 : Int) * 1 + (0 : Int) * 4501676688937409964815308217015873626027955681381220246537456451188745426319615333597983935622132624814724842583103955518481206048636725828248415712051200000000000) * (4501676688937409964815308217015873626027955681381220246537456451188745426319615333597983935622132624814724842583103955518481206048636725828248415712051200000000000 : Int) = (945099579740188650772592278498114366367043780806863635200414017827733790284301352777738455819930359880476159768444464823070048824932170086078201540571364146317693 : Int) * 4501676688937409964815308217015873626027955681381220246537456451188745426319615333597983935622132624814724842583103955518481206048636725828248415712051200000000000 * 1 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G014082P02LogY * q11EdgeS005G014082P02LogH0)) - ((2 : Rat) * ((q11EdgeS005G014082P02LogY * q11EdgeS005G014082P02LogP6) / ((1 : Rat) - (q11EdgeS005G014082P02LogY ^ 2))))) + ((q11EdgeS005G014082P02LogK : Rat) * L2.lo)) = N3.frac (945099579740188650772592278498114366367043780806863635200414017827733790284301352777738455819930359880476159768444464823070048824932170086078201540571364146317693) (4501676688937409964815308217015873626027955681381220246537456451188745426319615333597983935622132624814724842583103955518481206048636725828248415712051200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (167696756711692210512898727005060916040619674883706292789534192099833021904189141580279807855046629966647693005019357400867975262841796875 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (58463333622563765776822184636569787351012411446509353851135798067386304237917082254519271891196527594996426527053298123616639039592684751016213191065600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (900335337787481992963061643403174725205591136276244049307491290237749085263923066719596787124426524962944968516620791103696241209727345165649683142410240000000000 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((35206911833932034971450882216965851653572898595307797477238565276794974083714636596880024401970104904069296293556225333465110450582799112 : Int) * 58463333622563765776822184636569787351012411446509353851135798067386304237917082254519271891196527594996426527053298123616639039592684751016213191065600000000000 + (21181598087513859484192036986550381888043338281639069349132390816157511905274986528190706400818750244166607529820490850925594314512626331585387575823 : Int) * 167696756711692210512898727005060916040619674883706292789534192099833021904189141580279807855046629966647693005019357400867975262841796875) * (900335337787481992963061643403174725205591136276244049307491290237749085263923066719596787124426524962944968516620791103696241209727345165649683142410240000000000 : Int) = (189019915948690123375613882571735988012594507923524461859157286901500035693997921922230160749054345733240449461209224476532480883194942322102629199127102766598887 : Int) * 167696756711692210512898727005060916040619674883706292789534192099833021904189141580279807855046629966647693005019357400867975262841796875 * 58463333622563765776822184636569787351012411446509353851135798067386304237917082254519271891196527594996426527053298123616639039592684751016213191065600000000000 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G014082P02LogY * q11EdgeS005G014082P02LogH0)) + ((2 : Rat) * ((q11EdgeS005G014082P02LogY * q11EdgeS005G014082P02LogP6) / ((1 : Rat) - (q11EdgeS005G014082P02LogY ^ 2))))) = N3.frac (189019915948690123375613882571735988012594507923524461859157286901500035693997921922230160749054345733240449461209224476532480883194942322102629199127102766598887) (900335337787481992963061643403174725205591136276244049307491290237749085263923066719596787124426524962944968516620791103696241209727345165649683142410240000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (900335337787481992963061643403174725205591136276244049307491290237749085263923066719596787124426524962944968516620791103696241209727345165649683142410240000000000 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1356367283279 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (900335337787481992963061643403174725205591136276244049307491290237749085263923066719596787124426524962944968516620791103696241209727345165649683142410240000000000 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((189019915948690123375613882571735988012594507923524461859157286901500035693997921922230160749054345733240449461209224476532480883194942322102629199127102766598887 : Int) * 1356367283279 + (1 : Int) * 900335337787481992963061643403174725205591136276244049307491290237749085263923066719596787124426524962944968516620791103696241209727345165649683142410240000000000) * (900335337787481992963061643403174725205591136276244049307491290237749085263923066719596787124426524962944968516620791103696241209727345165649683142410240000000000 : Int) = (189019915949353907697815265371581120993619369921393555726758903815645730382794909269712180187274689008698938053424867480425591148534126618234088547033662766598887 : Int) * 900335337787481992963061643403174725205591136276244049307491290237749085263923066719596787124426524962944968516620791103696241209727345165649683142410240000000000 * 1356367283279 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G014082P02LogY * q11EdgeS005G014082P02LogH0)) + ((2 : Rat) * ((q11EdgeS005G014082P02LogY * q11EdgeS005G014082P02LogP6) / ((1 : Rat) - (q11EdgeS005G014082P02LogY ^ 2))))) + ((q11EdgeS005G014082P02LogUp - q11EdgeS005G014082P02LogDown) / q11EdgeS005G014082P02LogDown)) = N3.frac (189019915949353907697815265371581120993619369921393555726758903815645730382794909269712180187274689008698938053424867480425591148534126618234088547033662766598887) (900335337787481992963061643403174725205591136276244049307491290237749085263923066719596787124426524962944968516620791103696241209727345165649683142410240000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G014082P02LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (900335337787481992963061643403174725205591136276244049307491290237749085263923066719596787124426524962944968516620791103696241209727345165649683142410240000000000 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (900335337787481992963061643403174725205591136276244049307491290237749085263923066719596787124426524962944968516620791103696241209727345165649683142410240000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((189019915949353907697815265371581120993619369921393555726758903815645730382794909269712180187274689008698938053424867480425591148534126618234088547033662766598887 : Int) * 1 + (0 : Int) * 900335337787481992963061643403174725205591136276244049307491290237749085263923066719596787124426524962944968516620791103696241209727345165649683142410240000000000) * (900335337787481992963061643403174725205591136276244049307491290237749085263923066719596787124426524962944968516620791103696241209727345165649683142410240000000000 : Int) = (189019915949353907697815265371581120993619369921393555726758903815645730382794909269712180187274689008698938053424867480425591148534126618234088547033662766598887 : Int) * 900335337787481992963061643403174725205591136276244049307491290237749085263923066719596787124426524962944968516620791103696241209727345165649683142410240000000000 * 1 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G014082P02LogY * q11EdgeS005G014082P02LogH0)) + ((2 : Rat) * ((q11EdgeS005G014082P02LogY * q11EdgeS005G014082P02LogP6) / ((1 : Rat) - (q11EdgeS005G014082P02LogY ^ 2))))) + ((q11EdgeS005G014082P02LogUp - q11EdgeS005G014082P02LogDown) / q11EdgeS005G014082P02LogDown)) + ((q11EdgeS005G014082P02LogK : Rat) * L2.hi)) = N3.frac (189019915949353907697815265371581120993619369921393555726758903815645730382794909269712180187274689008698938053424867480425591148534126618234088547033662766598887) (900335337787481992963061643403174725205591136276244049307491290237749085263923066719596787124426524962944968516620791103696241209727345165649683142410240000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (4501676688937409964815308217015873626027955681381220246537456451188745426319615333597983935622132624814724842583103955518481206048636725828248415712051200000000000 : Nat) := by decide +kernel
  have hInt113 : (230835763901 : Int) * 4501676688937409964815308217015873626027955681381220246537456451188745426319615333597983935622132624814724842583103955518481206048636725828248415712051200000000000 ≤ (945099579740188650772592278498114366367043780806863635200414017827733790284301352777738455819930359880476159768444464823070048824932170086078201540571364146317693 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (945099579740188650772592278498114366367043780806863635200414017827733790284301352777738455819930359880476159768444464823070048824932170086078201540571364146317693 : Int) * 1099511627776 < ((230835763901 : Int)+1) * 4501676688937409964815308217015873626027955681381220246537456451188745426319615333597983935622132624814724842583103955518481206048636725828248415712051200000000000 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G014082P02LogY * q11EdgeS005G014082P02LogH0)) - ((2 : Rat) * ((q11EdgeS005G014082P02LogY * q11EdgeS005G014082P02LogP6) / ((1 : Rat) - (q11EdgeS005G014082P02LogY ^ 2))))) + ((q11EdgeS005G014082P02LogK : Rat) * L2.lo))) = N3.frac (230835763901) 1099511627776 := root129_rdn_cert (230835763901 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (900335337787481992963061643403174725205591136276244049307491290237749085263923066719596787124426524962944968516620791103696241209727345165649683142410240000000000 : Nat) := by decide +kernel
  have hInt117 : ((230835763904 : Int)-1) * 900335337787481992963061643403174725205591136276244049307491290237749085263923066719596787124426524962944968516620791103696241209727345165649683142410240000000000 < (189019915949353907697815265371581120993619369921393555726758903815645730382794909269712180187274689008698938053424867480425591148534126618234088547033662766598887 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (189019915949353907697815265371581120993619369921393555726758903815645730382794909269712180187274689008698938053424867480425591148534126618234088547033662766598887 : Int) * 1099511627776 ≤ (230835763904 : Int) * 900335337787481992963061643403174725205591136276244049307491290237749085263923066719596787124426524962944968516620791103696241209727345165649683142410240000000000 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G014082P02LogY * q11EdgeS005G014082P02LogH0)) + ((2 : Rat) * ((q11EdgeS005G014082P02LogY * q11EdgeS005G014082P02LogP6) / ((1 : Rat) - (q11EdgeS005G014082P02LogY ^ 2))))) + ((q11EdgeS005G014082P02LogUp - q11EdgeS005G014082P02LogDown) / q11EdgeS005G014082P02LogDown)) + ((q11EdgeS005G014082P02LogK : Rat) * L2.hi))) = N3.frac (230835763904) 1099511627776 := root129_rup_cert (230835763904 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G014082P02LogPositive.lo = N3.frac (230835763901) (1099511627776) := by simp only [q11EdgeS005G014082P02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G014082P02LogPositive.hi = N3.frac (3606808811) (17179869184) := by simp only [q11EdgeS005G014082P02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (230835763901 : Int) * 1099511627776 = (230835763901 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G014082P02LogY * q11EdgeS005G014082P02LogH0)) - ((2 : Rat) * ((q11EdgeS005G014082P02LogY * q11EdgeS005G014082P02LogP6) / ((1 : Rat) - (q11EdgeS005G014082P02LogY ^ 2))))) + ((q11EdgeS005G014082P02LogK : Rat) * L2.lo))) = q11EdgeS005G014082P02LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (230835763904 : Int) * 17179869184 = (3606808811 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G014082P02LogY * q11EdgeS005G014082P02LogH0)) + ((2 : Rat) * ((q11EdgeS005G014082P02LogY * q11EdgeS005G014082P02LogP6) / ((1 : Rat) - (q11EdgeS005G014082P02LogY ^ 2))))) + ((q11EdgeS005G014082P02LogUp - q11EdgeS005G014082P02LogDown) / q11EdgeS005G014082P02LogDown)) + ((q11EdgeS005G014082P02LogK : Rat) * L2.hi))) = q11EdgeS005G014082P02LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G014082P02LogValue : QI := ⟨((230835763901 : Rat) / 1099511627776), ((3606808811 : Rat) / 17179869184)⟩
theorem q11EdgeS005G014082P02LogValue_exact : logI q11EdgeS005G014082P02LogArgument = q11EdgeS005G014082P02LogValue := by
  refine q11LogI082_exact q11EdgeS005G014082P02LogArgument q11EdgeS005G014082P02LogK q11EdgeS005G014082P02LogPositive q11EdgeS005G014082P02LogValue q11EdgeS005G014082P02LogK_exact q11EdgeS005G014082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G014082P02LogArgument = N3.frac (63939086089887412441654100475263525449001) (51830923299199166392004419872000025000000) := by simp only [q11EdgeS005G014082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (51830923299199166392004419872000025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 51830923299199166392004419872000025000000 < (63939086089887412441654100475263525449001 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G014082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G014082P02LogPositive.lo = N3.frac (230835763901) (1099511627776) := by simp only [q11EdgeS005G014082P02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G014082P02LogPositive.hi = N3.frac (3606808811) (17179869184) := by simp only [q11EdgeS005G014082P02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G014082P02LogValue.lo = N3.frac (230835763901) (1099511627776) := by simp only [q11EdgeS005G014082P02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G014082P02LogValue.hi = N3.frac (3606808811) (17179869184) := by simp only [q11EdgeS005G014082P02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (230835763901 : Int) * 1099511627776 = (230835763901 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G014082P02LogPositive.lo = q11EdgeS005G014082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (3606808811 : Int) * 17179869184 = (3606808811 : Int) * 17179869184 := by decide +kernel
  have hBridge20 : q11EdgeS005G014082P02LogPositive.hi = q11EdgeS005G014082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G014082P02AtanMagnitude : Rat := ((51707204496722556749 : Rat) / 247518587368750000000)
def q11EdgeS005G014082P02AtanReduced : Rat := ((51707204496722556749 : Rat) / 247518587368750000000)
def q11EdgeS005G014082P02AtanRatio : Rat := ((-40689769381859773004 : Rat) / 1041781553971722556749)
def q11EdgeS005G014082P02AtanDown : Rat := ((-42944583149 : Rat) / 1099511627776)
def q11EdgeS005G014082P02AtanUp : Rat := ((-10736145787 : Rat) / 274877906944)
def q11EdgeS005G014082P02AtanIndex : Nat := 1
theorem q11EdgeS005G014082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G014082P02AtanArgument = q11EdgeS005G014082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS005G014082P02AtanArgument = N3.frac (51707204496722556749) (247518587368750000000) := by simp only [q11EdgeS005G014082P02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (247518587368750000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 247518587368750000000 ≤ (51707204496722556749 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G014082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G014082P02AtanMagnitude = N3.frac (51707204496722556749) (247518587368750000000) := by simp only [q11EdgeS005G014082P02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (247518587368750000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (247518587368750000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (51707204496722556749 : Int) * 247518587368750000000 = (51707204496722556749 : Int) * 247518587368750000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G014082P02AtanArgument = q11EdgeS005G014082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G014082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS005G014082P02AtanMagnitude = q11EdgeS005G014082P02AtanReduced := by
  have hBridge1 : q11EdgeS005G014082P02AtanMagnitude = N3.frac (51707204496722556749) (247518587368750000000) := by simp only [q11EdgeS005G014082P02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (247518587368750000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (51707204496722556749 : Int) * 1 ≤ (1 : Int) * 247518587368750000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G014082P02AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G014082P02AtanReduced = N3.frac (51707204496722556749) (247518587368750000000) := by simp only [q11EdgeS005G014082P02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (247518587368750000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (247518587368750000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (51707204496722556749 : Int) * 247518587368750000000 = (51707204496722556749 : Int) * 247518587368750000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G014082P02AtanMagnitude = q11EdgeS005G014082P02AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G014082P02AtanIndex_exact : atIdx q11EdgeS005G014082P02AtanReduced = q11EdgeS005G014082P02AtanIndex := by
  have hBridge1 : q11EdgeS005G014082P02AtanReduced = N3.frac (51707204496722556749) (247518587368750000000) := by simp only [q11EdgeS005G014082P02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt12 : (1 : Int) * 247518587368750000000 ≤ (51707204496722556749 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G014082P02AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (247518587368750000000 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (51707204496722556749 : Int) * 8 < (3 : Int) * 247518587368750000000 := by decide +kernel
  have hBridge25 : q11EdgeS005G014082P02AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G014082P02AtanIndex]
theorem q11EdgeS005G014082P02AtanRatio_exact : (q11EdgeS005G014082P02AtanReduced - (q11EdgeS005G014082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS005G014082P02AtanReduced * ((q11EdgeS005G014082P02AtanIndex : Rat) / 4)) = q11EdgeS005G014082P02AtanRatio := by
  have hBridge1 : q11EdgeS005G014082P02AtanReduced = N3.frac (51707204496722556749) (247518587368750000000) := by simp only [q11EdgeS005G014082P02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G014082P02AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G014082P02AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G014082P02AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G014082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (247518587368750000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (247518587368750000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((51707204496722556749 : Int) * 4 - (1 : Int) * 247518587368750000000) * (247518587368750000000 : Int) = (-10172442345464943251 : Int) * 247518587368750000000 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G014082P02AtanReduced - ((q11EdgeS005G014082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (-10172442345464943251) (247518587368750000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (247518587368750000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (990074349475000000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (51707204496722556749 : Int) * (1 : Int) * (990074349475000000000 : Int) = (51707204496722556749 : Int) * 247518587368750000000 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G014082P02AtanReduced * ((q11EdgeS005G014082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (51707204496722556749) (990074349475000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (990074349475000000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (990074349475000000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 990074349475000000000 + (51707204496722556749 : Int) * 1) * (990074349475000000000 : Int) = (1041781553971722556749 : Int) * 1 * 990074349475000000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G014082P02AtanReduced * ((q11EdgeS005G014082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1041781553971722556749) (990074349475000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (247518587368750000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (990074349475000000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1041781553971722556749 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1041781553971722556749 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-10172442345464943251 : Int) * 990074349475000000000 * (1041781553971722556749 : Int) = (-40689769381859773004 : Int) * 247518587368750000000 * (1041781553971722556749 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G014082P02AtanReduced - ((q11EdgeS005G014082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G014082P02AtanReduced * ((q11EdgeS005G014082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-40689769381859773004) (1041781553971722556749) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G014082P02AtanRatio = N3.frac (-40689769381859773004) (1041781553971722556749) := by simp only [q11EdgeS005G014082P02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (1041781553971722556749 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (1041781553971722556749 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-40689769381859773004 : Int) * 1041781553971722556749 = (-40689769381859773004 : Int) * 1041781553971722556749 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G014082P02AtanReduced - ((q11EdgeS005G014082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G014082P02AtanReduced * ((q11EdgeS005G014082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G014082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G014082P02AtanDown_exact : rdn q11EdgeS005G014082P02AtanRatio = q11EdgeS005G014082P02AtanDown := by
  have hBridge1 : q11EdgeS005G014082P02AtanRatio = N3.frac (-40689769381859773004) (1041781553971722556749) := by simp only [q11EdgeS005G014082P02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1041781553971722556749 : Nat) := by decide +kernel
  have hInt3 : (-42944583149 : Int) * 1041781553971722556749 ≤ (-40689769381859773004 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-40689769381859773004 : Int) * 1099511627776 < ((-42944583149 : Int)+1) * 1041781553971722556749 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G014082P02AtanRatio) = N3.frac (-42944583149) 1099511627776 := root129_rdn_cert (-42944583149 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G014082P02AtanDown = N3.frac (-42944583149) (1099511627776) := by simp only [q11EdgeS005G014082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-42944583149 : Int) * 1099511627776 = (-42944583149 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G014082P02AtanRatio) = q11EdgeS005G014082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G014082P02AtanUp_exact : rup q11EdgeS005G014082P02AtanRatio = q11EdgeS005G014082P02AtanUp := by
  have hBridge1 : q11EdgeS005G014082P02AtanRatio = N3.frac (-40689769381859773004) (1041781553971722556749) := by simp only [q11EdgeS005G014082P02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1041781553971722556749 : Nat) := by decide +kernel
  have hInt3 : ((-42944583148 : Int)-1) * 1041781553971722556749 < (-40689769381859773004 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-40689769381859773004 : Int) * 1099511627776 ≤ (-42944583148 : Int) * 1041781553971722556749 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G014082P02AtanRatio) = N3.frac (-42944583148) 1099511627776 := root129_rup_cert (-42944583148 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G014082P02AtanUp = N3.frac (-10736145787) (274877906944) := by simp only [q11EdgeS005G014082P02AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-42944583148 : Int) * 274877906944 = (-10736145787 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G014082P02AtanRatio) = q11EdgeS005G014082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G014082P02AtanH0 : Rat := ((8942950134415810609241499632055400118680564859256419135573023749049649473672216042925139572161003529686424267671955017119853 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS005G014082P02AtanH1 : Rat := ((2464809353966414468643273656789064740194985904460267215614900853725496038035239543081473172949938587 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS005G014082P02AtanH2 : Rat := ((1223092395881970683087045111163690235851161170157284638529893367552033480093 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS005G014082P02AtanH3 : Rat := ((144517201330434669607921370136871506292923869957935 : Rat) / (693 * 2 ^ 160))
def q11EdgeS005G014082P02AtanH4 : Rat := ((13281585880764348548962127 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G014082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G014082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G014082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G014082P02AtanP1 : Rat := ((1844237221841374756201 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G014082P02AtanP2 : Rat := ((3401210930425192126099280995214292187952401 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G014082P02AtanP3 : Rat := ((6272639797223873692403091951077487920661163437906851260767588601 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G014082P02AtanP4 : Rat := ((11568235793243801113458413916225083434617619359857946244316255909655417156289041664801 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G014082P02AtanP5 : Rat := ((21334571040937899911177435984717280032668358738902500948944696051251887001837676964437454902630872538181001 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G014082P02AtanP6 : Rat := ((39346010025716759273988061706508249754620868984662798589462528678477968443629243085002223952870543324434128254546166780385137201 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G014082P02AtanH6_exact : hsum (-q11EdgeS005G014082P02AtanDown ^ 2) 6 0 = q11EdgeS005G014082P02AtanH6 := by
  have hBridge1 : q11EdgeS005G014082P02AtanDown = N3.frac (-42944583149) (1099511627776) := by simp only [q11EdgeS005G014082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-42944583149 : Int) * (-42944583149 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1844237221841374756201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G014082P02AtanDown * q11EdgeS005G014082P02AtanDown) = N3.frac (1844237221841374756201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082P02AtanDown ^ 2) = (q11EdgeS005G014082P02AtanDown * q11EdgeS005G014082P02AtanDown) := pow_two q11EdgeS005G014082P02AtanDown
  have hBridge8 : (q11EdgeS005G014082P02AtanDown ^ 2) = N3.frac (1844237221841374756201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G014082P02AtanDown ^ 2)) = N3.frac (-1844237221841374756201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1844237221841374756201) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G014082P02AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G014082P02AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G014082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G014082P02AtanH5_exact : hsum (-q11EdgeS005G014082P02AtanDown ^ 2) 5 1 = q11EdgeS005G014082P02AtanH5 := by
  have hBridge1 : q11EdgeS005G014082P02AtanDown = N3.frac (-42944583149) (1099511627776) := by simp only [q11EdgeS005G014082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-42944583149 : Int) * (-42944583149 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1844237221841374756201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G014082P02AtanDown * q11EdgeS005G014082P02AtanDown) = N3.frac (1844237221841374756201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082P02AtanDown ^ 2) = (q11EdgeS005G014082P02AtanDown * q11EdgeS005G014082P02AtanDown) := pow_two q11EdgeS005G014082P02AtanDown
  have hBridge8 : (q11EdgeS005G014082P02AtanDown ^ 2) = N3.frac (1844237221841374756201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G014082P02AtanDown ^ 2)) = N3.frac (-1844237221841374756201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1844237221841374756201) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G014082P02AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G014082P02AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G014082P02AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G014082P02AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-1844237221841374756201 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G014082P02AtanDown ^ 2)) * q11EdgeS005G014082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G014082P02AtanDown ^ 2)) * q11EdgeS005G014082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G014082P02AtanDown ^ 2)) * q11EdgeS005G014082P02AtanH6)) = q11EdgeS005G014082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G014082P02AtanDown ^ 2) 5 0 q11EdgeS005G014082P02AtanH6 q11EdgeS005G014082P02AtanH5 q11EdgeS005G014082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_cdf550f3eb444fb5 : q11EdgeS005G014082P02AtanH4 = N3.frac (13281585880764348548962127) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G014082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082P02AtanH4_exact : hsum (-q11EdgeS005G014082P02AtanDown ^ 2) 4 2 = q11EdgeS005G014082P02AtanH4 := by
  have hBridge1 : q11EdgeS005G014082P02AtanDown = N3.frac (-42944583149) (1099511627776) := by simp only [q11EdgeS005G014082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-42944583149 : Int) * (-42944583149 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1844237221841374756201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G014082P02AtanDown * q11EdgeS005G014082P02AtanDown) = N3.frac (1844237221841374756201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082P02AtanDown ^ 2) = (q11EdgeS005G014082P02AtanDown * q11EdgeS005G014082P02AtanDown) := pow_two q11EdgeS005G014082P02AtanDown
  have hBridge8 : (q11EdgeS005G014082P02AtanDown ^ 2) = N3.frac (1844237221841374756201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G014082P02AtanDown ^ 2)) = N3.frac (-1844237221841374756201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1844237221841374756201) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G014082P02AtanH4 = N3.frac (13281585880764348548962127) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_cdf550f3eb444fb5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G014082P02AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G014082P02AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1844237221841374756201 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-1844237221841374756201 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G014082P02AtanDown ^ 2)) * q11EdgeS005G014082P02AtanH5) = N3.frac (-1844237221841374756201) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-1844237221841374756201 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13281585880764348548962127 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G014082P02AtanDown ^ 2)) * q11EdgeS005G014082P02AtanH5)) = N3.frac (13281585880764348548962127) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13281585880764348548962127 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13281585880764348548962127 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G014082P02AtanDown ^ 2)) * q11EdgeS005G014082P02AtanH5)) = q11EdgeS005G014082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G014082P02AtanDown ^ 2) 4 1 q11EdgeS005G014082P02AtanH5 q11EdgeS005G014082P02AtanH4 q11EdgeS005G014082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_20f6efa8e82c4e82 : q11EdgeS005G014082P02AtanH3 = N3.frac (144517201330434669607921370136871506292923869957935) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G014082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082P02AtanH3_exact : hsum (-q11EdgeS005G014082P02AtanDown ^ 2) 3 3 = q11EdgeS005G014082P02AtanH3 := by
  have hBridge1 : q11EdgeS005G014082P02AtanDown = N3.frac (-42944583149) (1099511627776) := by simp only [q11EdgeS005G014082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-42944583149 : Int) * (-42944583149 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1844237221841374756201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G014082P02AtanDown * q11EdgeS005G014082P02AtanDown) = N3.frac (1844237221841374756201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082P02AtanDown ^ 2) = (q11EdgeS005G014082P02AtanDown * q11EdgeS005G014082P02AtanDown) := pow_two q11EdgeS005G014082P02AtanDown
  have hBridge8 : (q11EdgeS005G014082P02AtanDown ^ 2) = N3.frac (1844237221841374756201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G014082P02AtanDown ^ 2)) = N3.frac (-1844237221841374756201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1844237221841374756201) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G014082P02AtanH3 = N3.frac (144517201330434669607921370136871506292923869957935) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_20f6efa8e82c4e82
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G014082P02AtanH4 = N3.frac (13281585880764348548962127) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_cdf550f3eb444fb5
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1844237221841374756201 : Int) * (13281585880764348548962127 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-24494395046388470606204043148644664716207399527 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G014082P02AtanDown ^ 2)) * q11EdgeS005G014082P02AtanH4) = N3.frac (-24494395046388470606204043148644664716207399527) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-24494395046388470606204043148644664716207399527 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144517201330434669607921370136871506292923869957935 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G014082P02AtanDown ^ 2)) * q11EdgeS005G014082P02AtanH4)) = N3.frac (144517201330434669607921370136871506292923869957935) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144517201330434669607921370136871506292923869957935 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144517201330434669607921370136871506292923869957935 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G014082P02AtanDown ^ 2)) * q11EdgeS005G014082P02AtanH4)) = q11EdgeS005G014082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G014082P02AtanDown ^ 2) 3 2 q11EdgeS005G014082P02AtanH4 q11EdgeS005G014082P02AtanH3 q11EdgeS005G014082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_932dd70f3b543812 : q11EdgeS005G014082P02AtanH2 = N3.frac (1223092395881970683087045111163690235851161170157284638529893367552033480093) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G014082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082P02AtanH2_exact : hsum (-q11EdgeS005G014082P02AtanDown ^ 2) 2 4 = q11EdgeS005G014082P02AtanH2 := by
  have hBridge1 : q11EdgeS005G014082P02AtanDown = N3.frac (-42944583149) (1099511627776) := by simp only [q11EdgeS005G014082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-42944583149 : Int) * (-42944583149 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1844237221841374756201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G014082P02AtanDown * q11EdgeS005G014082P02AtanDown) = N3.frac (1844237221841374756201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082P02AtanDown ^ 2) = (q11EdgeS005G014082P02AtanDown * q11EdgeS005G014082P02AtanDown) := pow_two q11EdgeS005G014082P02AtanDown
  have hBridge8 : (q11EdgeS005G014082P02AtanDown ^ 2) = N3.frac (1844237221841374756201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G014082P02AtanDown ^ 2)) = N3.frac (-1844237221841374756201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1844237221841374756201) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G014082P02AtanH2 = N3.frac (1223092395881970683087045111163690235851161170157284638529893367552033480093) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_932dd70f3b543812
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G014082P02AtanH3 = N3.frac (144517201330434669607921370136871506292923869957935) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_20f6efa8e82c4e82
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1844237221841374756201 : Int) * (144517201330434669607921370136871506292923869957935 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-266524001889931462836011370230459123457034075503859889675945988750404935 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G014082P02AtanDown ^ 2)) * q11EdgeS005G014082P02AtanH3) = N3.frac (-266524001889931462836011370230459123457034075503859889675945988750404935) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-266524001889931462836011370230459123457034075503859889675945988750404935 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1223092395881970683087045111163690235851161170157284638529893367552033480093 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G014082P02AtanDown ^ 2)) * q11EdgeS005G014082P02AtanH3)) = N3.frac (1223092395881970683087045111163690235851161170157284638529893367552033480093) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1223092395881970683087045111163690235851161170157284638529893367552033480093 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1223092395881970683087045111163690235851161170157284638529893367552033480093 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G014082P02AtanDown ^ 2)) * q11EdgeS005G014082P02AtanH3)) = q11EdgeS005G014082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G014082P02AtanDown ^ 2) 2 3 q11EdgeS005G014082P02AtanH3 q11EdgeS005G014082P02AtanH2 q11EdgeS005G014082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_936bbc1ff7f03c83 : q11EdgeS005G014082P02AtanH1 = N3.frac (2464809353966414468643273656789064740194985904460267215614900853725496038035239543081473172949938587) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G014082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082P02AtanH1_exact : hsum (-q11EdgeS005G014082P02AtanDown ^ 2) 1 5 = q11EdgeS005G014082P02AtanH1 := by
  have hBridge1 : q11EdgeS005G014082P02AtanDown = N3.frac (-42944583149) (1099511627776) := by simp only [q11EdgeS005G014082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-42944583149 : Int) * (-42944583149 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1844237221841374756201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G014082P02AtanDown * q11EdgeS005G014082P02AtanDown) = N3.frac (1844237221841374756201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082P02AtanDown ^ 2) = (q11EdgeS005G014082P02AtanDown * q11EdgeS005G014082P02AtanDown) := pow_two q11EdgeS005G014082P02AtanDown
  have hBridge8 : (q11EdgeS005G014082P02AtanDown ^ 2) = N3.frac (1844237221841374756201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G014082P02AtanDown ^ 2)) = N3.frac (-1844237221841374756201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1844237221841374756201) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G014082P02AtanH1 = N3.frac (2464809353966414468643273656789064740194985904460267215614900853725496038035239543081473172949938587) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_936bbc1ff7f03c83
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G014082P02AtanH2 = N3.frac (1223092395881970683087045111163690235851161170157284638529893367552033480093) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_932dd70f3b543812
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1844237221841374756201 : Int) * (1223092395881970683087045111163690235851161170157284638529893367552033480093 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-2255672522236676522976413836767952171137818861666733673932203309167745241400292195048037461806693 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G014082P02AtanDown ^ 2)) * q11EdgeS005G014082P02AtanH2) = N3.frac (-2255672522236676522976413836767952171137818861666733673932203309167745241400292195048037461806693) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-2255672522236676522976413836767952171137818861666733673932203309167745241400292195048037461806693 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2464809353966414468643273656789064740194985904460267215614900853725496038035239543081473172949938587 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G014082P02AtanDown ^ 2)) * q11EdgeS005G014082P02AtanH2)) = N3.frac (2464809353966414468643273656789064740194985904460267215614900853725496038035239543081473172949938587) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2464809353966414468643273656789064740194985904460267215614900853725496038035239543081473172949938587 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2464809353966414468643273656789064740194985904460267215614900853725496038035239543081473172949938587 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G014082P02AtanDown ^ 2)) * q11EdgeS005G014082P02AtanH2)) = q11EdgeS005G014082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G014082P02AtanDown ^ 2) 1 4 q11EdgeS005G014082P02AtanH2 q11EdgeS005G014082P02AtanH1 q11EdgeS005G014082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_6948bd5ddb770824 : q11EdgeS005G014082P02AtanH0 = N3.frac (8942950134415810609241499632055400118680564859256419135573023749049649473672216042925139572161003529686424267671955017119853) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G014082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082P02AtanH0_exact : hsum (-q11EdgeS005G014082P02AtanDown ^ 2) 0 6 = q11EdgeS005G014082P02AtanH0 := by
  have hBridge1 : q11EdgeS005G014082P02AtanDown = N3.frac (-42944583149) (1099511627776) := by simp only [q11EdgeS005G014082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-42944583149 : Int) * (-42944583149 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1844237221841374756201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G014082P02AtanDown * q11EdgeS005G014082P02AtanDown) = N3.frac (1844237221841374756201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082P02AtanDown ^ 2) = (q11EdgeS005G014082P02AtanDown * q11EdgeS005G014082P02AtanDown) := pow_two q11EdgeS005G014082P02AtanDown
  have hBridge8 : (q11EdgeS005G014082P02AtanDown ^ 2) = N3.frac (1844237221841374756201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G014082P02AtanDown ^ 2)) = N3.frac (-1844237221841374756201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1844237221841374756201) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G014082P02AtanH0 = N3.frac (8942950134415810609241499632055400118680564859256419135573023749049649473672216042925139572161003529686424267671955017119853) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6948bd5ddb770824
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G014082P02AtanH1 = N3.frac (2464809353966414468643273656789064740194985904460267215614900853725496038035239543081473172949938587) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_936bbc1ff7f03c83
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1844237221841374756201 : Int) * (2464809353966414468643273656789064740194985904460267215614900853725496038035239543081473172949938587 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-4545693155327653916260298935036025871865712896840336385210921363694536616138696466581576954674056238980223213615047427987 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G014082P02AtanDown ^ 2)) * q11EdgeS005G014082P02AtanH1) = N3.frac (-4545693155327653916260298935036025871865712896840336385210921363694536616138696466581576954674056238980223213615047427987) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-4545693155327653916260298935036025871865712896840336385210921363694536616138696466581576954674056238980223213615047427987 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8942950134415810609241499632055400118680564859256419135573023749049649473672216042925139572161003529686424267671955017119853 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G014082P02AtanDown ^ 2)) * q11EdgeS005G014082P02AtanH1)) = N3.frac (8942950134415810609241499632055400118680564859256419135573023749049649473672216042925139572161003529686424267671955017119853) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8942950134415810609241499632055400118680564859256419135573023749049649473672216042925139572161003529686424267671955017119853 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8942950134415810609241499632055400118680564859256419135573023749049649473672216042925139572161003529686424267671955017119853 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G014082P02AtanDown ^ 2)) * q11EdgeS005G014082P02AtanH1)) = q11EdgeS005G014082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G014082P02AtanDown ^ 2) 0 5 q11EdgeS005G014082P02AtanH1 q11EdgeS005G014082P02AtanH0 q11EdgeS005G014082P02AtanH1_exact hBridge33
theorem q11EdgeS005G014082P02AtanP0_exact : (q11EdgeS005G014082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G014082P02AtanP0 := by
  have hBridge1 : q11EdgeS005G014082P02AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G014082P02AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G014082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_84bacbc14ff55eb9 : q11EdgeS005G014082P02AtanP1 = N3.frac (1844237221841374756201) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G014082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082P02AtanP1_exact : (q11EdgeS005G014082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G014082P02AtanP1 := by
  have hBridge1 : q11EdgeS005G014082P02AtanP1 = N3.frac (1844237221841374756201) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_84bacbc14ff55eb9
  have hBridge2 : q11EdgeS005G014082P02AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G014082P02AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G014082P02AtanDown = N3.frac (-42944583149) (1099511627776) := by simp only [q11EdgeS005G014082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-42944583149 : Int) * (-42944583149 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1844237221841374756201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G014082P02AtanDown * q11EdgeS005G014082P02AtanDown) = N3.frac (1844237221841374756201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G014082P02AtanDown ^ 2) = (q11EdgeS005G014082P02AtanDown * q11EdgeS005G014082P02AtanDown) := pow_two q11EdgeS005G014082P02AtanDown
  have hBridge10 : (q11EdgeS005G014082P02AtanDown ^ 2) = N3.frac (1844237221841374756201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1844237221841374756201 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1844237221841374756201 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G014082P02AtanP0 * (q11EdgeS005G014082P02AtanDown ^ 2)) = N3.frac (1844237221841374756201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1844237221841374756201 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1844237221841374756201 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G014082P02AtanP0 * (q11EdgeS005G014082P02AtanDown ^ 2)) = q11EdgeS005G014082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G014082P02AtanDown ^ 2) 0 q11EdgeS005G014082P02AtanP0 q11EdgeS005G014082P02AtanP1 q11EdgeS005G014082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_6c156b4e4f592621 : q11EdgeS005G014082P02AtanP2 = N3.frac (3401210930425192126099280995214292187952401) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G014082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082P02AtanP2_exact : (q11EdgeS005G014082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G014082P02AtanP2 := by
  have hBridge1 : q11EdgeS005G014082P02AtanP2 = N3.frac (3401210930425192126099280995214292187952401) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6c156b4e4f592621
  have hBridge2 : q11EdgeS005G014082P02AtanP1 = N3.frac (1844237221841374756201) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_84bacbc14ff55eb9
  have hBridge3 : q11EdgeS005G014082P02AtanDown = N3.frac (-42944583149) (1099511627776) := by simp only [q11EdgeS005G014082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-42944583149 : Int) * (-42944583149 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1844237221841374756201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G014082P02AtanDown * q11EdgeS005G014082P02AtanDown) = N3.frac (1844237221841374756201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G014082P02AtanDown ^ 2) = (q11EdgeS005G014082P02AtanDown * q11EdgeS005G014082P02AtanDown) := pow_two q11EdgeS005G014082P02AtanDown
  have hBridge10 : (q11EdgeS005G014082P02AtanDown ^ 2) = N3.frac (1844237221841374756201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1844237221841374756201 : Int) * (1844237221841374756201 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (3401210930425192126099280995214292187952401 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G014082P02AtanP1 * (q11EdgeS005G014082P02AtanDown ^ 2)) = N3.frac (3401210930425192126099280995214292187952401) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3401210930425192126099280995214292187952401 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (3401210930425192126099280995214292187952401 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G014082P02AtanP1 * (q11EdgeS005G014082P02AtanDown ^ 2)) = q11EdgeS005G014082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G014082P02AtanDown ^ 2) 1 q11EdgeS005G014082P02AtanP1 q11EdgeS005G014082P02AtanP2 q11EdgeS005G014082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_ab08f51666eee34f : q11EdgeS005G014082P02AtanP3 = N3.frac (6272639797223873692403091951077487920661163437906851260767588601) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G014082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082P02AtanP3_exact : (q11EdgeS005G014082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G014082P02AtanP3 := by
  have hBridge1 : q11EdgeS005G014082P02AtanP3 = N3.frac (6272639797223873692403091951077487920661163437906851260767588601) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ab08f51666eee34f
  have hBridge2 : q11EdgeS005G014082P02AtanP2 = N3.frac (3401210930425192126099280995214292187952401) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6c156b4e4f592621
  have hBridge3 : q11EdgeS005G014082P02AtanDown = N3.frac (-42944583149) (1099511627776) := by simp only [q11EdgeS005G014082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-42944583149 : Int) * (-42944583149 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1844237221841374756201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G014082P02AtanDown * q11EdgeS005G014082P02AtanDown) = N3.frac (1844237221841374756201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G014082P02AtanDown ^ 2) = (q11EdgeS005G014082P02AtanDown * q11EdgeS005G014082P02AtanDown) := pow_two q11EdgeS005G014082P02AtanDown
  have hBridge10 : (q11EdgeS005G014082P02AtanDown ^ 2) = N3.frac (1844237221841374756201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3401210930425192126099280995214292187952401 : Int) * (1844237221841374756201 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (6272639797223873692403091951077487920661163437906851260767588601 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G014082P02AtanP2 * (q11EdgeS005G014082P02AtanDown ^ 2)) = N3.frac (6272639797223873692403091951077487920661163437906851260767588601) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6272639797223873692403091951077487920661163437906851260767588601 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (6272639797223873692403091951077487920661163437906851260767588601 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G014082P02AtanP2 * (q11EdgeS005G014082P02AtanDown ^ 2)) = q11EdgeS005G014082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G014082P02AtanDown ^ 2) 2 q11EdgeS005G014082P02AtanP2 q11EdgeS005G014082P02AtanP3 q11EdgeS005G014082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_961ad69fc831df75 : q11EdgeS005G014082P02AtanP4 = N3.frac (11568235793243801113458413916225083434617619359857946244316255909655417156289041664801) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G014082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082P02AtanP4_exact : (q11EdgeS005G014082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G014082P02AtanP4 := by
  have hBridge1 : q11EdgeS005G014082P02AtanP4 = N3.frac (11568235793243801113458413916225083434617619359857946244316255909655417156289041664801) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_961ad69fc831df75
  have hBridge2 : q11EdgeS005G014082P02AtanP3 = N3.frac (6272639797223873692403091951077487920661163437906851260767588601) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ab08f51666eee34f
  have hBridge3 : q11EdgeS005G014082P02AtanDown = N3.frac (-42944583149) (1099511627776) := by simp only [q11EdgeS005G014082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-42944583149 : Int) * (-42944583149 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1844237221841374756201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G014082P02AtanDown * q11EdgeS005G014082P02AtanDown) = N3.frac (1844237221841374756201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G014082P02AtanDown ^ 2) = (q11EdgeS005G014082P02AtanDown * q11EdgeS005G014082P02AtanDown) := pow_two q11EdgeS005G014082P02AtanDown
  have hBridge10 : (q11EdgeS005G014082P02AtanDown ^ 2) = N3.frac (1844237221841374756201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6272639797223873692403091951077487920661163437906851260767588601 : Int) * (1844237221841374756201 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (11568235793243801113458413916225083434617619359857946244316255909655417156289041664801 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G014082P02AtanP3 * (q11EdgeS005G014082P02AtanDown ^ 2)) = N3.frac (11568235793243801113458413916225083434617619359857946244316255909655417156289041664801) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11568235793243801113458413916225083434617619359857946244316255909655417156289041664801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (11568235793243801113458413916225083434617619359857946244316255909655417156289041664801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G014082P02AtanP3 * (q11EdgeS005G014082P02AtanDown ^ 2)) = q11EdgeS005G014082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G014082P02AtanDown ^ 2) 3 q11EdgeS005G014082P02AtanP3 q11EdgeS005G014082P02AtanP4 q11EdgeS005G014082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_dc0dbca8fa8e9ec7 : q11EdgeS005G014082P02AtanP5 = N3.frac (21334571040937899911177435984717280032668358738902500948944696051251887001837676964437454902630872538181001) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G014082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082P02AtanP5_exact : (q11EdgeS005G014082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G014082P02AtanP5 := by
  have hBridge1 : q11EdgeS005G014082P02AtanP5 = N3.frac (21334571040937899911177435984717280032668358738902500948944696051251887001837676964437454902630872538181001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_dc0dbca8fa8e9ec7
  have hBridge2 : q11EdgeS005G014082P02AtanP4 = N3.frac (11568235793243801113458413916225083434617619359857946244316255909655417156289041664801) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_961ad69fc831df75
  have hBridge3 : q11EdgeS005G014082P02AtanDown = N3.frac (-42944583149) (1099511627776) := by simp only [q11EdgeS005G014082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-42944583149 : Int) * (-42944583149 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1844237221841374756201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G014082P02AtanDown * q11EdgeS005G014082P02AtanDown) = N3.frac (1844237221841374756201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G014082P02AtanDown ^ 2) = (q11EdgeS005G014082P02AtanDown * q11EdgeS005G014082P02AtanDown) := pow_two q11EdgeS005G014082P02AtanDown
  have hBridge10 : (q11EdgeS005G014082P02AtanDown ^ 2) = N3.frac (1844237221841374756201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11568235793243801113458413916225083434617619359857946244316255909655417156289041664801 : Int) * (1844237221841374756201 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (21334571040937899911177435984717280032668358738902500948944696051251887001837676964437454902630872538181001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G014082P02AtanP4 * (q11EdgeS005G014082P02AtanDown ^ 2)) = N3.frac (21334571040937899911177435984717280032668358738902500948944696051251887001837676964437454902630872538181001) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (21334571040937899911177435984717280032668358738902500948944696051251887001837676964437454902630872538181001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (21334571040937899911177435984717280032668358738902500948944696051251887001837676964437454902630872538181001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G014082P02AtanP4 * (q11EdgeS005G014082P02AtanDown ^ 2)) = q11EdgeS005G014082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G014082P02AtanDown ^ 2) 4 q11EdgeS005G014082P02AtanP4 q11EdgeS005G014082P02AtanP5 q11EdgeS005G014082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_cba2c0c9752a2694 : q11EdgeS005G014082P02AtanP6 = N3.frac (39346010025716759273988061706508249754620868984662798589462528678477968443629243085002223952870543324434128254546166780385137201) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G014082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082P02AtanP6_exact : (q11EdgeS005G014082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G014082P02AtanP6 := by
  have hBridge1 : q11EdgeS005G014082P02AtanP6 = N3.frac (39346010025716759273988061706508249754620868984662798589462528678477968443629243085002223952870543324434128254546166780385137201) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_cba2c0c9752a2694
  have hBridge2 : q11EdgeS005G014082P02AtanP5 = N3.frac (21334571040937899911177435984717280032668358738902500948944696051251887001837676964437454902630872538181001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_dc0dbca8fa8e9ec7
  have hBridge3 : q11EdgeS005G014082P02AtanDown = N3.frac (-42944583149) (1099511627776) := by simp only [q11EdgeS005G014082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-42944583149 : Int) * (-42944583149 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1844237221841374756201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G014082P02AtanDown * q11EdgeS005G014082P02AtanDown) = N3.frac (1844237221841374756201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G014082P02AtanDown ^ 2) = (q11EdgeS005G014082P02AtanDown * q11EdgeS005G014082P02AtanDown) := pow_two q11EdgeS005G014082P02AtanDown
  have hBridge10 : (q11EdgeS005G014082P02AtanDown ^ 2) = N3.frac (1844237221841374756201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (21334571040937899911177435984717280032668358738902500948944696051251887001837676964437454902630872538181001 : Int) * (1844237221841374756201 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (39346010025716759273988061706508249754620868984662798589462528678477968443629243085002223952870543324434128254546166780385137201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G014082P02AtanP5 * (q11EdgeS005G014082P02AtanDown ^ 2)) = N3.frac (39346010025716759273988061706508249754620868984662798589462528678477968443629243085002223952870543324434128254546166780385137201) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (39346010025716759273988061706508249754620868984662798589462528678477968443629243085002223952870543324434128254546166780385137201 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (39346010025716759273988061706508249754620868984662798589462528678477968443629243085002223952870543324434128254546166780385137201 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G014082P02AtanP5 * (q11EdgeS005G014082P02AtanDown ^ 2)) = q11EdgeS005G014082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G014082P02AtanDown ^ 2) 5 q11EdgeS005G014082P02AtanP5 q11EdgeS005G014082P02AtanP6 q11EdgeS005G014082P02AtanP5_exact hBridge19
def q11EdgeS005G014082P02AtanSeries : QI := ⟨((-464289491093651948281632235135556529993519960433045824779191301857004521383845562542504937451460510302901640456540611052008172889200312996219529715566261509017 : Rat) / (3465 * 2 ^ 520)), ((-464289491082835088654048311747949117979620599314072277086434172763767292896986772320942847734451599462459550002610138439460933701577700440711176796920339293287 : Rat) / (3465 * 2 ^ 520))⟩
def q11EdgeS005G014082P02AtanShifted : QI := ⟨((233584014959165576142959347535157394538016131963112855565099044495491084830077530754277723696862131733087443153918712859983863700888192715199378136804555657038019192799351223 : Rat) / (330448150634765625 * 2 ^ 520)), ((233584014960197152266327653435727307894445389106876452594841831132628858508896291254960554206761441755541395905919751663613125757867762505906678380856006423271517671500820041 : Rat) / (330448150634765625 * 2 ^ 520))⟩
def q11EdgeS005G014082P02AtanPositive : QI := ⟨((233584014959165576142959347535157394538016131963112855565099044495491084830077530754277723696862131733087443153918712859983863700888192715199378136804555657038019192799351223 : Rat) / (330448150634765625 * 2 ^ 520)), ((233584014960197152266327653435727307894445389106876452594841831132628858508896291254960554206761441755541395905919751663613125757867762505906678380856006423271517671500820041 : Rat) / (330448150634765625 * 2 ^ 520))⟩
def q11EdgeS005G014082P02AtanValue : QI := ⟨((226434123117 : Rat) / 1099511627776), ((226434123119 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_eda3fce43ff824b8 : q11EdgeS005G014082P02AtanSeries.lo = N3.frac (-464289491093651948281632235135556529993519960433045824779191301857004521383845562542504937451460510302901640456540611052008172889200312996219529715566261509017) (((3465 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G014082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_227966f33f6ec088 : q11EdgeS005G014082P02AtanSeries.hi = N3.frac (-464289491082835088654048311747949117979620599314072277086434172763767292896986772320942847734451599462459550002610138439460933701577700440711176796920339293287) (((3465 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G014082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082P02AtanSeries_exact : atser q11EdgeS005G014082P02AtanRatio = q11EdgeS005G014082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G014082P02AtanRatio q11EdgeS005G014082P02AtanDown q11EdgeS005G014082P02AtanUp q11EdgeS005G014082P02AtanH0 q11EdgeS005G014082P02AtanP6 q11EdgeS005G014082P02AtanSeries
    q11EdgeS005G014082P02AtanDown_exact q11EdgeS005G014082P02AtanUp_exact q11EdgeS005G014082P02AtanH0_exact q11EdgeS005G014082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G014082P02AtanDown = N3.frac (-42944583149) (1099511627776) := by simp only [q11EdgeS005G014082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G014082P02AtanUp = N3.frac (-10736145787) (274877906944) := by simp only [q11EdgeS005G014082P02AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G014082P02AtanH0 = N3.frac (8942950134415810609241499632055400118680564859256419135573023749049649473672216042925139572161003529686424267671955017119853) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6948bd5ddb770824
  have hBridge7 : q11EdgeS005G014082P02AtanP6 = N3.frac (39346010025716759273988061706508249754620868984662798589462528678477968443629243085002223952870543324434128254546166780385137201) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_cba2c0c9752a2694
  have hInt8 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-42944583149 : Int) * 1 < (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge11 : q11EdgeS005G014082P02AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-42944583149 : Int) * (8942950134415810609241499632055400118680564859256419135573023749049649473672216042925139572161003529686424267671955017119853 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-384051265644780505248807928770256036171141985768624773879610422152414381551420568226490409539098501695901136859529704888091245657157097 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G014082P02AtanDown * q11EdgeS005G014082P02AtanH0) = N3.frac (-384051265644780505248807928770256036171141985768624773879610422152414381551420568226490409539098501695901136859529704888091245657157097) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G014082P02AtanDown) = N3.frac (42944583149) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-42944583149) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (42944583149 : Int) * (39346010025716759273988061706508249754620868984662798589462528678477968443629243085002223952870543324434128254546166780385137201 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1689697999130780996964597188788486366041774755082486759752213478052694202592034148991811281393968505028968304200688096559471146772117625949 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G014082P02AtanDown) * q11EdgeS005G014082P02AtanP6) = N3.frac (1689697999130780996964597188788486366041774755082486759752213478052694202592034148991811281393968505028968304200688096559471146772117625949) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1689697999130780996964597188788486366041774755082486759752213478052694202592034148991811281393968505028968304200688096559471146772117625949 : Int) * 1 * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (129976769163906230535738245291422028157059596544806673827093344465591861737848780691677790876459115771459100323129853581497780520932125073 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G014082P02AtanDown) * q11EdgeS005G014082P02AtanP6) / (13 : Rat)) = N3.frac (129976769163906230535738245291422028157059596544806673827093344465591861737848780691677790876459115771459100323129853581497780520932125073) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt32 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt33 : ((-384051265644780505248807928770256036171141985768624773879610422152414381551420568226490409539098501695901136859529704888091245657157097 : Int) * ((1 * 2 ^ 520 : Nat) : Int) - (129976769163906230535738245291422028157059596544806673827093344465591861737848780691677790876459115771459100323129853581497780520932125073 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (-464289491093651948281632235135556529993519960433045824779191301857004521383845562542504937451460510302901640456540611052008172889200312996219529715566261509017 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G014082P02AtanDown * q11EdgeS005G014082P02AtanH0) - (((-q11EdgeS005G014082P02AtanDown) * q11EdgeS005G014082P02AtanP6) / (13 : Rat))) = N3.frac (-464289491093651948281632235135556529993519960433045824779191301857004521383845562542504937451460510302901640456540611052008172889200312996219529715566261509017) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt37 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt38 : ((-384051265644780505248807928770256036171141985768624773879610422152414381551420568226490409539098501695901136859529704888091245657157097 : Int) * ((1 * 2 ^ 520 : Nat) : Int) + (129976769163906230535738245291422028157059596544806673827093344465591861737848780691677790876459115771459100323129853581497780520932125073 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (-464289491093651947380893224829686352380853920563491169650768297801494271762088685395953335608168460109574549682678938755796607649910427676439910705506634753127 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G014082P02AtanDown * q11EdgeS005G014082P02AtanH0) + (((-q11EdgeS005G014082P02AtanDown) * q11EdgeS005G014082P02AtanP6) / (13 : Rat))) = N3.frac (-464289491093651947380893224829686352380853920563491169650768297801494271762088685395953335608168460109574549682678938755796607649910427676439910705506634753127) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-10736145787 : Int) * 1099511627776 - (-42944583149 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := by decide +kernel
  have hBridge44 : (q11EdgeS005G014082P02AtanUp - q11EdgeS005G014082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt48 : ((-464289491093651947380893224829686352380853920563491169650768297801494271762088685395953335608168460109574549682678938755796607649910427676439910705506634753127 : Int) * 1099511627776 + (1 : Int) * ((3465 * 2 ^ 520 : Nat) : Int)) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (-464289491082835088654048311747949117979620599314072277086434172763767292896986772320942847734451599462459550002610138439460933701577700440711176796920339293287 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G014082P02AtanDown * q11EdgeS005G014082P02AtanH0) + (((-q11EdgeS005G014082P02AtanDown) * q11EdgeS005G014082P02AtanP6) / (13 : Rat))) + (q11EdgeS005G014082P02AtanUp - q11EdgeS005G014082P02AtanDown)) = N3.frac (-464289491082835088654048311747949117979620599314072277086434172763767292896986772320942847734451599462459550002610138439460933701577700440711176796920339293287) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G014082P02AtanSeries.lo = N3.frac (-464289491093651948281632235135556529993519960433045824779191301857004521383845562542504937451460510302901640456540611052008172889200312996219529715566261509017) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_eda3fce43ff824b8
  have hBridge53 : q11EdgeS005G014082P02AtanSeries.hi = N3.frac (-464289491082835088654048311747949117979620599314072277086434172763767292896986772320942847734451599462459550002610138439460933701577700440711176796920339293287) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_227966f33f6ec088
  have hInt54 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt55 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt56 : (-464289491093651948281632235135556529993519960433045824779191301857004521383845562542504937451460510302901640456540611052008172889200312996219529715566261509017 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) = (-464289491093651948281632235135556529993519960433045824779191301857004521383845562542504937451460510302901640456540611052008172889200312996219529715566261509017 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G014082P02AtanDown * q11EdgeS005G014082P02AtanH0) - (((-q11EdgeS005G014082P02AtanDown) * q11EdgeS005G014082P02AtanP6) / (13 : Rat))) = q11EdgeS005G014082P02AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt59 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt60 : (-464289491082835088654048311747949117979620599314072277086434172763767292896986772320942847734451599462459550002610138439460933701577700440711176796920339293287 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) = (-464289491082835088654048311747949117979620599314072277086434172763767292896986772320942847734451599462459550002610138439460933701577700440711176796920339293287 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G014082P02AtanDown * q11EdgeS005G014082P02AtanH0) + (((-q11EdgeS005G014082P02AtanDown) * q11EdgeS005G014082P02AtanP6) / (13 : Rat))) + (q11EdgeS005G014082P02AtanUp - q11EdgeS005G014082P02AtanDown)) = q11EdgeS005G014082P02AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_c05e80306692671c : q11EdgeS005G014082P02AtanShifted.lo = N3.frac (233584014959165576142959347535157394538016131963112855565099044495491084830077530754277723696862131733087443153918712859983863700888192715199378136804555657038019192799351223) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G014082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4d18c333c1607b68 : q11EdgeS005G014082P02AtanShifted.hi = N3.frac (233584014960197152266327653435727307894445389106876452594841831132628858508896291254960554206761441755541395905919751663613125757867762505906678380856006423271517671500820041) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G014082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082P02AtanShifted_exact : atanS q11EdgeS005G014082P02AtanReduced = q11EdgeS005G014082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G014082P02AtanReduced q11EdgeS005G014082P02AtanRatio q11EdgeS005G014082P02AtanIndex q11EdgeS005G014082P02AtanSeries q11EdgeS005G014082P02AtanShifted
    q11EdgeS005G014082P02AtanIndex_exact q11EdgeS005G014082P02AtanRatio_exact q11EdgeS005G014082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G014082P02AtanSeries.lo = N3.frac (-464289491093651948281632235135556529993519960433045824779191301857004521383845562542504937451460510302901640456540611052008172889200312996219529715566261509017) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_eda3fce43ff824b8
  have hBridge9 : q11EdgeS005G014082P02AtanSeries.hi = N3.frac (-464289491082835088654048311747949117979620599314072277086434172763767292896986772320942847734451599462459550002610138439460933701577700440711176796920339293287) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_227966f33f6ec088
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt12 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt13 : ((244978663126864154172 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) + (-464289491093651948281632235135556529993519960433045824779191301857004521383845562542504937451460510302901640456540611052008172889200312996219529715566261509017 : Int) * 1000000000000000000000) * (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) = (233584014959165576142959347535157394538016131963112855565099044495491084830077530754277723696862131733087443153918712859983863700888192715199378136804555657038019192799351223 : Int) * 1000000000000000000000 * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G014082P02AtanSeries.lo) = N3.frac (233584014959165576142959347535157394538016131963112855565099044495491084830077530754277723696862131733087443153918712859983863700888192715199378136804555657038019192799351223) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt17 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt18 : ((244978663126864154174 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) + (-464289491082835088654048311747949117979620599314072277086434172763767292896986772320942847734451599462459550002610138439460933701577700440711176796920339293287 : Int) * 1000000000000000000000) * (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) = (233584014960197152266327653435727307894445389106876452594841831132628858508896291254960554206761441755541395905919751663613125757867762505906678380856006423271517671500820041 : Int) * 1000000000000000000000 * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G014082P02AtanSeries.hi) = N3.frac (233584014960197152266327653435727307894445389106876452594841831132628858508896291254960554206761441755541395905919751663613125757867762505906678380856006423271517671500820041) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G014082P02AtanShifted.lo = N3.frac (233584014959165576142959347535157394538016131963112855565099044495491084830077530754277723696862131733087443153918712859983863700888192715199378136804555657038019192799351223) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c05e80306692671c
  have hBridge21 : q11EdgeS005G014082P02AtanShifted.hi = N3.frac (233584014960197152266327653435727307894445389106876452594841831132628858508896291254960554206761441755541395905919751663613125757867762505906678380856006423271517671500820041) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4d18c333c1607b68
  have hInt22 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt23 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt24 : (233584014959165576142959347535157394538016131963112855565099044495491084830077530754277723696862131733087443153918712859983863700888192715199378136804555657038019192799351223 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) = (233584014959165576142959347535157394538016131963112855565099044495491084830077530754277723696862131733087443153918712859983863700888192715199378136804555657038019192799351223 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G014082P02AtanSeries.lo) = q11EdgeS005G014082P02AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt27 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt28 : (233584014960197152266327653435727307894445389106876452594841831132628858508896291254960554206761441755541395905919751663613125757867762505906678380856006423271517671500820041 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) = (233584014960197152266327653435727307894445389106876452594841831132628858508896291254960554206761441755541395905919751663613125757867762505906678380856006423271517671500820041 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G014082P02AtanSeries.hi) = q11EdgeS005G014082P02AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G014082P02AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_77dd365066f78eaa : q11EdgeS005G014082P02AtanPositive.lo = N3.frac (233584014959165576142959347535157394538016131963112855565099044495491084830077530754277723696862131733087443153918712859983863700888192715199378136804555657038019192799351223) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G014082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7f7590eaf735f0a6 : q11EdgeS005G014082P02AtanPositive.hi = N3.frac (233584014960197152266327653435727307894445389106876452594841831132628858508896291254960554206761441755541395905919751663613125757867762505906678380856006423271517671500820041) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G014082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082P02AtanPositive_exact : atanP q11EdgeS005G014082P02AtanMagnitude = q11EdgeS005G014082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G014082P02AtanMagnitude q11EdgeS005G014082P02AtanReduced q11EdgeS005G014082P02AtanShifted q11EdgeS005G014082P02AtanPositive
    q11EdgeS005G014082P02AtanReduced_exact q11EdgeS005G014082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G014082P02AtanMagnitude = N3.frac (51707204496722556749) (247518587368750000000) := by simp only [q11EdgeS005G014082P02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (247518587368750000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (51707204496722556749 : Int) * 1 ≤ (1 : Int) * 247518587368750000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G014082P02AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G014082P02AtanShifted.lo = N3.frac (233584014959165576142959347535157394538016131963112855565099044495491084830077530754277723696862131733087443153918712859983863700888192715199378136804555657038019192799351223) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c05e80306692671c
  have hBridge10 : q11EdgeS005G014082P02AtanShifted.hi = N3.frac (233584014960197152266327653435727307894445389106876452594841831132628858508896291254960554206761441755541395905919751663613125757867762505906678380856006423271517671500820041) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4d18c333c1607b68
  have hBridge11 : q11EdgeS005G014082P02AtanPositive.lo = N3.frac (233584014959165576142959347535157394538016131963112855565099044495491084830077530754277723696862131733087443153918712859983863700888192715199378136804555657038019192799351223) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_77dd365066f78eaa
  have hBridge12 : q11EdgeS005G014082P02AtanPositive.hi = N3.frac (233584014960197152266327653435727307894445389106876452594841831132628858508896291254960554206761441755541395905919751663613125757867762505906678380856006423271517671500820041) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7f7590eaf735f0a6
  have hInt13 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt14 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt15 : (233584014959165576142959347535157394538016131963112855565099044495491084830077530754277723696862131733087443153918712859983863700888192715199378136804555657038019192799351223 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) = (233584014959165576142959347535157394538016131963112855565099044495491084830077530754277723696862131733087443153918712859983863700888192715199378136804555657038019192799351223 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G014082P02AtanShifted.lo = q11EdgeS005G014082P02AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt18 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt19 : (233584014960197152266327653435727307894445389106876452594841831132628858508896291254960554206761441755541395905919751663613125757867762505906678380856006423271517671500820041 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) = (233584014960197152266327653435727307894445389106876452594841831132628858508896291254960554206761441755541395905919751663613125757867762505906678380856006423271517671500820041 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G014082P02AtanShifted.hi = q11EdgeS005G014082P02AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G014082P02AtanValue_exact : atanI q11EdgeS005G014082P02AtanArgument = q11EdgeS005G014082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G014082P02AtanArgument q11EdgeS005G014082P02AtanMagnitude q11EdgeS005G014082P02AtanPositive q11EdgeS005G014082P02AtanValue
    q11EdgeS005G014082P02AtanMagnitude_exact q11EdgeS005G014082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G014082P02AtanArgument = N3.frac (51707204496722556749) (247518587368750000000) := by simp only [q11EdgeS005G014082P02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (247518587368750000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 247518587368750000000 ≤ (51707204496722556749 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G014082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G014082P02AtanPositive.lo = N3.frac (233584014959165576142959347535157394538016131963112855565099044495491084830077530754277723696862131733087443153918712859983863700888192715199378136804555657038019192799351223) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_77dd365066f78eaa
  have hBridge10 : q11EdgeS005G014082P02AtanPositive.hi = N3.frac (233584014960197152266327653435727307894445389106876452594841831132628858508896291254960554206761441755541395905919751663613125757867762505906678380856006423271517671500820041) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7f7590eaf735f0a6
  have hInt11 : 0 < ((330448150634765625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt12 : (226434123117 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) ≤ (233584014959165576142959347535157394538016131963112855565099044495491084830077530754277723696862131733087443153918712859983863700888192715199378136804555657038019192799351223 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 484768217200809933096706209713304609782617284610616683250012933448207079155801717634649348104482567329587285748575671664892767000821153863413101238731945393544241357466370048 rfl
  have hInt13 : (233584014959165576142959347535157394538016131963112855565099044495491084830077530754277723696862131733087443153918712859983863700888192715199378136804555657038019192799351223 : Int) * 1099511627776 < ((226434123117 : Int)+1) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 649461628435203224862864020237458496460449184343305266305947525597103281298418015632403738886443223123194950301623892939801012392328134829565233570986838606455758642533629951 rfl
  have hBridge14 : (rdn q11EdgeS005G014082P02AtanPositive.lo) = N3.frac (226434123117) 1099511627776 := root129_rdn_cert (226434123117 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((330448150634765625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt16 : ((226434123119 : Int)-1) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) < (233584014960197152266327653435727307894445389106876452594841831132628858508896291254960554206761441755541395905919751663613125757867762505906678380856006423271517671500820041 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 484768314144338587840267020381357700669539832762104755687667065577599889694053717802102705761173477234862065919725647755479830164451194873807459504729530209815888198753058815 rfl
  have hInt17 : (233584014960197152266327653435727307894445389106876452594841831132628858508896291254960554206761441755541395905919751663613125757867762505906678380856006423271517671500820041 : Int) * 1099511627776 ≤ (226434123119 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 649461531491674570119303209569405405573526636191817193868293393467710470760166015464950381229752313217920170130473916849213949228698093819170875304989253790184111801246941184 rfl
  have hBridge18 : (rup q11EdgeS005G014082P02AtanPositive.hi) = N3.frac (226434123119) 1099511627776 := root129_rup_cert (226434123119 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G014082P02AtanValue.lo = N3.frac (226434123117) (1099511627776) := by simp only [q11EdgeS005G014082P02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G014082P02AtanValue.hi = N3.frac (226434123119) (1099511627776) := by simp only [q11EdgeS005G014082P02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (226434123117 : Int) * 1099511627776 = (226434123117 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G014082P02AtanPositive.lo) = q11EdgeS005G014082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (226434123119 : Int) * 1099511627776 = (226434123119 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G014082P02AtanPositive.hi) = q11EdgeS005G014082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G014082P02 : EV := ⟨⟨((11336698845 : Rat) / 549755813888), ((11336698847 : Rat) / 549755813888)⟩, ⟨((230835763901 : Rat) / 2199023255552), ((3606808811 : Rat) / 34359738368)⟩, ⟨((226434123117 : Rat) / 1099511627776), ((226434123119 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G014082P02AtU_exact : edge q11EdgeS005G014082P02U q11EdgeS005G014082Y = q11EdgeS005G014082P02 := by
  refine q11Edge082_exact q11EdgeS005G014082P02U q11EdgeS005G014082Y q11EdgeS005G014082P02LogArgument q11EdgeS005G014082P02AtanArgument q11EdgeS005G014082P02LogValue q11EdgeS005G014082P02AtanValue q11EdgeS005G014082P02
    q11EdgeS005G014082P02LogArgument_exact q11EdgeS005G014082P02AtanArgument_exact q11EdgeS005G014082P02LogValue_exact q11EdgeS005G014082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G014082P02U = N3.frac (51707204496722556749) (227664057987200005000) := by simp only [q11EdgeS005G014082P02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 227664057987200005000 ≤ (51707204496722556749 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G014082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (45532811597440001 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 45532811597440001 ≤ (49503717473750000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G014082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G014082P02LogValue.lo = N3.frac (230835763901) (1099511627776) := by simp only [q11EdgeS005G014082P02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G014082P02LogValue.hi = N3.frac (3606808811) (17179869184) := by simp only [q11EdgeS005G014082P02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (230835763901 : Int) * (2199023255552 : Int) = (230835763901 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082P02LogValue.lo) = N3.frac (230835763901) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (3606808811 : Int) * (34359738368 : Int) = (3606808811 : Int) * 2 * 17179869184 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082P02LogValue.hi) = N3.frac (3606808811) (34359738368) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G014082P02AtanValue.lo = N3.frac (226434123117) (1099511627776) := by simp only [q11EdgeS005G014082P02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G014082P02AtanValue.hi = N3.frac (226434123119) (1099511627776) := by simp only [q11EdgeS005G014082P02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((230835763901 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1968187491651 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082P02LogValue.lo) - (1 : Rat)) = N3.frac (-1968187491651) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (227664057987200005000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (29449326939246580196473569280000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (51707204496722556749 : Int) * (-1968187491651 : Int) * (29449326939246580196473569280000 : Int) = (-5986439595217039812840341835447 : Int) * 227664057987200005000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G014082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082P02LogValue.lo) - (1 : Rat))) = N3.frac (-5986439595217039812840341835447) (29449326939246580196473569280000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (45532811597440001 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (184058293370291126227959808 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (49503717473750000 : Int) * (226434123117 : Int) * (184058293370291126227959808 : Int) = (41210775210295190131171875 : Int) * 45532811597440001 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G014082Y * q11EdgeS005G014082P02AtanValue.lo) = N3.frac (41210775210295190131171875) (184058293370291126227959808) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (29449326939246580196473569280000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (184058293370291126227959808 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (29449326939246580196473569280000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-5986439595217039812840341835447 : Int) * 184058293370291126227959808 + (41210775210295190131171875 : Int) * 29449326939246580196473569280000) * (29449326939246580196473569280000 : Int) = (607284438430190608147158164553 : Int) * 29449326939246580196473569280000 * 184058293370291126227959808 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G014082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G014082Y * q11EdgeS005G014082P02AtanValue.lo)) = N3.frac (607284438430190608147158164553) (29449326939246580196473569280000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((3606808811 : Int) * 1 - (1 : Int) * 34359738368) * (34359738368 : Int) = (-30752929557 : Int) * 34359738368 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082P02LogValue.hi) - (1 : Rat)) = N3.frac (-30752929557) (34359738368) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (227664057987200005000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (7822477468237372864688291840000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (51707204496722556749 : Int) * (-30752929557 : Int) * (7822477468237372864688291840000 : Int) = (-1590148017477102425074931930193 : Int) * 227664057987200005000 * 34359738368 := by decide +kernel
  have hBridge67 : (q11EdgeS005G014082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082P02LogValue.hi) - (1 : Rat))) = N3.frac (-1590148017477102425074931930193) (7822477468237372864688291840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (45532811597440001 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (3128990987294949145875316736 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (49503717473750000 : Int) * (226434123119 : Int) * (3128990987294949145875316736 : Int) = (700583178581206196914140625 : Int) * 45532811597440001 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G014082Y * q11EdgeS005G014082P02AtanValue.hi) = N3.frac (700583178581206196914140625) (3128990987294949145875316736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (7822477468237372864688291840000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (3128990987294949145875316736 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (7822477468237372864688291840000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-1590148017477102425074931930193 : Int) * 3128990987294949145875316736 + (700583178581206196914140625 : Int) * 7822477468237372864688291840000) * (7822477468237372864688291840000 : Int) = (161309928975913067210419632307 : Int) * 7822477468237372864688291840000 * 3128990987294949145875316736 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G014082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G014082Y * q11EdgeS005G014082P02AtanValue.hi)) = N3.frac (161309928975913067210419632307) (7822477468237372864688291840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (29449326939246580196473569280000 : Nat) := by decide +kernel
  have hInt79 : (22673397690 : Int) * 29449326939246580196473569280000 ≤ (607284438430190608147158164553 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (607284438430190608147158164553 : Int) * 1099511627776 < ((22673397690 : Int)+1) * 29449326939246580196473569280000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G014082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G014082Y * q11EdgeS005G014082P02AtanValue.lo))) = N3.frac (22673397690) 1099511627776 := root129_rdn_cert (22673397690 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (7822477468237372864688291840000 : Nat) := by decide +kernel
  have hInt83 : ((22673397694 : Int)-1) * 7822477468237372864688291840000 < (161309928975913067210419632307 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (161309928975913067210419632307 : Int) * 1099511627776 ≤ (22673397694 : Int) * 7822477468237372864688291840000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G014082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G014082Y * q11EdgeS005G014082P02AtanValue.hi))) = N3.frac (22673397694) 1099511627776 := root129_rup_cert (22673397694 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G014082P02.g.lo = N3.frac (11336698845) (549755813888) := by simp only [q11EdgeS005G014082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (22673397690 : Int) * 549755813888 = (11336698845 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G014082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G014082Y * q11EdgeS005G014082P02AtanValue.lo))) = q11EdgeS005G014082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G014082P02.g.hi = N3.frac (11336698847) (549755813888) := by simp only [q11EdgeS005G014082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (22673397694 : Int) * 549755813888 = (11336698847 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G014082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G014082Y * q11EdgeS005G014082P02AtanValue.hi))) = q11EdgeS005G014082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G014082P02.l.lo = N3.frac (230835763901) (2199023255552) := by simp only [q11EdgeS005G014082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (230835763901 : Int) * 2199023255552 = (230835763901 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082P02LogValue.lo) = q11EdgeS005G014082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G014082P02.l.hi = N3.frac (3606808811) (34359738368) := by simp only [q11EdgeS005G014082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (3606808811 : Int) * 34359738368 = (3606808811 : Int) * 34359738368 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082P02LogValue.hi) = q11EdgeS005G014082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G014082P02.a.lo = N3.frac (226434123117) (1099511627776) := by simp only [q11EdgeS005G014082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (226434123117 : Int) * 1099511627776 = (226434123117 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G014082P02AtanValue.lo = q11EdgeS005G014082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G014082P02.a.hi = N3.frac (226434123119) (1099511627776) := by simp only [q11EdgeS005G014082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (226434123119 : Int) * 1099511627776 = (226434123119 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G014082P02AtanValue.hi = q11EdgeS005G014082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G014082P02_exact : edge (q11EdgeS005G014082X - pinnedEdge 2) q11EdgeS005G014082Y = q11EdgeS005G014082P02 := by
  rw [q11EdgeS005G014082P02U_exact]
  exact q11EdgeS005G014082P02AtU_exact

end Li2Lean.P0.Q11Data
end
