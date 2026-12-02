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

def q11EdgeS005G014082F02U : Rat := ((734699378458322571749 : Rat) / 227664057987200005000)
def q11EdgeS005G014082F02LogArgument : Rat := ((601048627800067028033237486518617252919001 : Rat) / 51830923299199166392004419872000025000000)
def q11EdgeS005G014082F02AtanArgument : Rat := ((734699378458322571749 : Rat) / 247518587368750000000)
theorem q11EdgeS005G014082F02U_exact : q11EdgeS005G014082X + frequencyEdge 2 = q11EdgeS005G014082F02U := by
  have hBridge1 : q11EdgeS005G014082X = N3.frac (165539233490322559249) (227664057987200005000) := by simp only [q11EdgeS005G014082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (227664057987200005000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (227664057987200005000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((165539233490322559249 : Int) * 2 + (5 : Int) * 227664057987200005000) * (227664057987200005000 : Int) = (734699378458322571749 : Int) * 227664057987200005000 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeS005G014082X + frequencyEdge 2) = N3.frac (734699378458322571749) (227664057987200005000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G014082F02U = N3.frac (734699378458322571749) (227664057987200005000) := by simp only [q11EdgeS005G014082F02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (227664057987200005000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (227664057987200005000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (734699378458322571749 : Int) * 227664057987200005000 = (734699378458322571749 : Int) * 227664057987200005000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G014082X + frequencyEdge 2) = q11EdgeS005G014082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G014082F02LogArgument_exact : q11EdgeS005G014082F02U ^ 2 + q11EdgeS005G014082Y ^ 2 = q11EdgeS005G014082F02LogArgument := by
  have hBridge1 : q11EdgeS005G014082F02U = N3.frac (734699378458322571749) (227664057987200005000) := by simp only [q11EdgeS005G014082F02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (227664057987200005000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (227664057987200005000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (51830923299199166392004419872000025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (734699378458322571749 : Int) * (734699378458322571749 : Int) * (51830923299199166392004419872000025000000 : Int) = (539783176707045500984760924018617252919001 : Int) * 227664057987200005000 * 227664057987200005000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G014082F02U * q11EdgeS005G014082F02U) = N3.frac (539783176707045500984760924018617252919001) (51830923299199166392004419872000025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082F02U ^ 2) = (q11EdgeS005G014082F02U * q11EdgeS005G014082F02U) := pow_two q11EdgeS005G014082F02U
  have hBridge8 : (q11EdgeS005G014082F02U ^ 2) = N3.frac (539783176707045500984760924018617252919001) (51830923299199166392004419872000025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((539783176707045500984760924018617252919001 : Int) * 2073236931967966655680176794880001 + (2450618043720861081939062500000000 : Int) * 51830923299199166392004419872000025000000) * (51830923299199166392004419872000025000000 : Int) = (601048627800067028033237486518617252919001 : Int) * 51830923299199166392004419872000025000000 * 2073236931967966655680176794880001 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G014082F02U ^ 2) + (q11EdgeS005G014082Y ^ 2)) = N3.frac (601048627800067028033237486518617252919001) (51830923299199166392004419872000025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G014082F02LogArgument = N3.frac (601048627800067028033237486518617252919001) (51830923299199166392004419872000025000000) := by simp only [q11EdgeS005G014082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (51830923299199166392004419872000025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (51830923299199166392004419872000025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (601048627800067028033237486518617252919001 : Int) * 51830923299199166392004419872000025000000 = (601048627800067028033237486518617252919001 : Int) * 51830923299199166392004419872000025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G014082F02U ^ 2) + (q11EdgeS005G014082Y ^ 2)) = q11EdgeS005G014082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G014082F02AtanArgument_exact : q11EdgeS005G014082F02U / q11EdgeS005G014082Y = q11EdgeS005G014082F02AtanArgument := by
  have hBridge1 : q11EdgeS005G014082F02U = N3.frac (734699378458322571749) (227664057987200005000) := by simp only [q11EdgeS005G014082F02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G014082Y = N3.frac (49503717473750000) (45532811597440001) := by simp only [q11EdgeS005G014082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (227664057987200005000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (45532811597440001 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (247518587368750000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (49503717473750000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (734699378458322571749 : Int) * 45532811597440001 * (247518587368750000000 : Int) = (734699378458322571749 : Int) * 227664057987200005000 * (49503717473750000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G014082F02U / q11EdgeS005G014082Y) = N3.frac (734699378458322571749) (247518587368750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G014082F02AtanArgument = N3.frac (734699378458322571749) (247518587368750000000) := by simp only [q11EdgeS005G014082F02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (247518587368750000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (247518587368750000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (734699378458322571749 : Int) * 247518587368750000000 = (734699378458322571749 : Int) * 247518587368750000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G014082F02U / q11EdgeS005G014082Y) = q11EdgeS005G014082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G014082F02LogK : Int := 4
def q11EdgeS005G014082F02LogDown : Rat := ((796893911321 : Rat) / 1099511627776)
def q11EdgeS005G014082F02LogUp : Rat := ((398446955661 : Rat) / 549755813888)
def q11EdgeS005G014082F02LogY : Rat := ((-302617716455 : Rat) / 1896405539097)
theorem q11EdgeS005G014082F02LogK_exact : logRed q11EdgeS005G014082F02LogArgument = q11EdgeS005G014082F02LogK := by
  have hBridge1 : q11EdgeS005G014082F02LogArgument = N3.frac (601048627800067028033237486518617252919001) (51830923299199166392004419872000025000000) := by simp only [q11EdgeS005G014082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (51830923299199166392004419872000025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-3782690153362105315666290408914416918999 : Int) * 601048627800067028033237486518617252919001 + (43865333305884738810333265373666519921349 : Int) * 51830923299199166392004419872000025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G014082F02LogArgument.num = (601048627800067028033237486518617252919001 : Int) ∧ q11EdgeS005G014082F02LogArgument.den = (51830923299199166392004419872000025000000 : Nat) := N3.canonical hInt2 (-3782690153362105315666290408914416918999) (43865333305884738810333265373666519921349) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 138 ≤ 601048627800067028033237486518617252919001 := by decide +kernel
  have hInt6 : (601048627800067028033237486518617252919001 : Nat) < 2 ^ (138 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 601048627800067028033237486518617252919001 = 138 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 135 ≤ 51830923299199166392004419872000025000000 := by decide +kernel
  have hInt9 : (51830923299199166392004419872000025000000 : Nat) < 2 ^ (135 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 51830923299199166392004419872000025000000 = 135 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 3) = 8 := by decide +kernel
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (51830923299199166392004419872000025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (414647386393593331136035358976000200000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (601048627800067028033237486518617252919001 : Int) * 1 * (414647386393593331136035358976000200000000 : Int) = (601048627800067028033237486518617252919001 : Int) * 51830923299199166392004419872000025000000 * (8 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G014082F02LogArgument / pow2z (3 : Int)) = N3.frac (601048627800067028033237486518617252919001) (414647386393593331136035358976000200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (414647386393593331136035358976000200000000 : Int) := by decide +kernel
  have hInt41 : (4 : Int) * 414647386393593331136035358976000200000000 < (601048627800067028033237486518617252919001 : Int) * 3 := by decide +kernel
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS005G014082F02LogArgument / pow2z (3 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (138 : Int) - 135 = 3 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G014082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G014082F02LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 601048627800067028033237486518617252919001 : Int) - (Nat.log2 51830923299199166392004419872000025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS005G014082F02LogArgument (3) he hBridge42
theorem q11EdgeS005G014082F02LogDown_exact : rdn (q11EdgeS005G014082F02LogArgument / pow2z q11EdgeS005G014082F02LogK) = q11EdgeS005G014082F02LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 4) = 16 := by decide +kernel
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G014082F02LogK = pow2z (4 : Int) := by simp only [q11EdgeS005G014082F02LogK]
  have hBridge8 : pow2z q11EdgeS005G014082F02LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G014082F02LogArgument = N3.frac (601048627800067028033237486518617252919001) (51830923299199166392004419872000025000000) := by simp only [q11EdgeS005G014082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (51830923299199166392004419872000025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (829294772787186662272070717952000400000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (16 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (601048627800067028033237486518617252919001 : Int) * 1 * (829294772787186662272070717952000400000000 : Int) = (601048627800067028033237486518617252919001 : Int) * 51830923299199166392004419872000025000000 * (16 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G014082F02LogArgument / pow2z q11EdgeS005G014082F02LogK) = N3.frac (601048627800067028033237486518617252919001) (829294772787186662272070717952000400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (829294772787186662272070717952000400000000 : Nat) := by decide +kernel
  have hInt17 : (796893911321 : Int) * 829294772787186662272070717952000400000000 ≤ (601048627800067028033237486518617252919001 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (601048627800067028033237486518617252919001 : Int) * 1099511627776 < ((796893911321 : Int)+1) * 829294772787186662272070717952000400000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G014082F02LogArgument / pow2z q11EdgeS005G014082F02LogK)) = N3.frac (796893911321) 1099511627776 := root129_rdn_cert (796893911321 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G014082F02LogDown = N3.frac (796893911321) (1099511627776) := by simp only [q11EdgeS005G014082F02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (796893911321 : Int) * 1099511627776 = (796893911321 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G014082F02LogArgument / pow2z q11EdgeS005G014082F02LogK)) = q11EdgeS005G014082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G014082F02LogUp_exact : rup (q11EdgeS005G014082F02LogArgument / pow2z q11EdgeS005G014082F02LogK) = q11EdgeS005G014082F02LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 4) = 16 := by decide +kernel
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G014082F02LogK = pow2z (4 : Int) := by simp only [q11EdgeS005G014082F02LogK]
  have hBridge8 : pow2z q11EdgeS005G014082F02LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G014082F02LogArgument = N3.frac (601048627800067028033237486518617252919001) (51830923299199166392004419872000025000000) := by simp only [q11EdgeS005G014082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (51830923299199166392004419872000025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (829294772787186662272070717952000400000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (16 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (601048627800067028033237486518617252919001 : Int) * 1 * (829294772787186662272070717952000400000000 : Int) = (601048627800067028033237486518617252919001 : Int) * 51830923299199166392004419872000025000000 * (16 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G014082F02LogArgument / pow2z q11EdgeS005G014082F02LogK) = N3.frac (601048627800067028033237486518617252919001) (829294772787186662272070717952000400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (829294772787186662272070717952000400000000 : Nat) := by decide +kernel
  have hInt17 : ((796893911322 : Int)-1) * 829294772787186662272070717952000400000000 < (601048627800067028033237486518617252919001 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (601048627800067028033237486518617252919001 : Int) * 1099511627776 ≤ (796893911322 : Int) * 829294772787186662272070717952000400000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G014082F02LogArgument / pow2z q11EdgeS005G014082F02LogK)) = N3.frac (796893911322) 1099511627776 := root129_rup_cert (796893911322 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G014082F02LogUp = N3.frac (398446955661) (549755813888) := by simp only [q11EdgeS005G014082F02LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (796893911322 : Int) * 549755813888 = (398446955661 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G014082F02LogArgument / pow2z q11EdgeS005G014082F02LogK)) = q11EdgeS005G014082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G014082F02LogY_exact : logCoordinate q11EdgeS005G014082F02LogDown = q11EdgeS005G014082F02LogY := by
  have hBridge1 : q11EdgeS005G014082F02LogDown = N3.frac (796893911321) (1099511627776) := by simp only [q11EdgeS005G014082F02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((796893911321 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-302617716455 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G014082F02LogDown - (1 : Rat)) = N3.frac (-302617716455) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((796893911321 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1896405539097 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G014082F02LogDown + (1 : Rat)) = N3.frac (1896405539097) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1896405539097 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1896405539097 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-302617716455 : Int) * 1099511627776 * (1896405539097 : Int) = (-302617716455 : Int) * 1099511627776 * (1896405539097 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G014082F02LogDown - (1 : Rat)) / (q11EdgeS005G014082F02LogDown + (1 : Rat))) = N3.frac (-302617716455) (1896405539097) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G014082F02LogDown = ((q11EdgeS005G014082F02LogDown - (1 : Rat)) / (q11EdgeS005G014082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G014082F02LogDown = N3.frac (-302617716455) (1896405539097) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G014082F02LogY = N3.frac (-302617716455) (1896405539097) := by simp only [q11EdgeS005G014082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1896405539097 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1896405539097 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-302617716455 : Int) * 1896405539097 = (-302617716455 : Int) * 1896405539097 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G014082F02LogDown = q11EdgeS005G014082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G014082F02LogH0 : Rat := ((15574324993675820553831257169977789226755350743642502534423723948640096164139938087867784783165799557627933746576890811644916 : Rat) / 15441220402775452184665830018311337947656578220631220928751206328986729566424567512673995743988536119751651792260611358038591)
def q11EdgeS005G014082F02LogH1 : Rat := ((1453464187257843527194208813702466774712313521646044649438517249850188436532853931248964139968193413 : Rat) / 4293576365699271796609525454797198737269324986957089741035860156839905143251215153598894263467245999)
def q11EdgeS005G014082F02LogH2 : Rat := ((1216023022018650409632690929526689480541360807333509614968095243338049263136 : Rat) / 5969346180946241775996441686225224599497031271627238207505552642423978342555)
def q11EdgeS005G014082F02LogH3 : Rat := ((48382605133910636169892620123338747919684842336797 : Rat) / 331966554620011847732552692659304259386688208276879)
def q11EdgeS005G014082F02LogH4 : Rat := ((1495707073952132005601212 : Rat) / 13186631218631871717109833)
def q11EdgeS005G014082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G014082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G014082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G014082F02LogP1 : Rat := ((91577482312438777767025 : Rat) / 3596353968717783195575409)
def q11EdgeS005G014082F02LogP2 : Rat := ((8386435266685037191741454114652435445177350625 : Rat) / 12933761868312149911657897116596269846234605517281)
def q11EdgeS005G014082F02LogP3 : Rat := ((768008627299261777641380937654714419016004366522572524712342988140625 : Rat) / 46514385825555130722050194957599152723353490428264193824718592018888142929)
def q11EdgeS005G014082F02LogP4 : Rat := ((70332296482298530883153545436553001669911032653375562924262196921177210192917259494187890625 : Rat) / 167282196066205394673098394342748002750752921569756743157241304811944356230566824166190685589632961)
def q11EdgeS005G014082F02LogP5 : Rat := ((6440854637100893781055822757816368942533646660313939699827724324527976970620081405231272925106970368614232431640625 : Rat) / 601605989718524111090876494219922257700905644959657958263034012817664788302255877117168665350202705964350069828335507456049)
def q11EdgeS005G014082F02LogP6 : Rat := ((589837251606096383009430156181418969735490015229356159255550912923643866432407510731876303916839181727454766977629479128114609394775390625 : Rat) / 2163588088728604059802815376667036981744435556891025752736140111365580652124806429489641457914367077164294836913443019130951878156033879306332699041)
theorem q11EdgeS005G014082F02LogH6_exact : hsum (q11EdgeS005G014082F02LogY ^ 2) 6 0 = q11EdgeS005G014082F02LogH6 := by
  have hBridge1 : q11EdgeS005G014082F02LogY = N3.frac (-302617716455) (1896405539097) := by simp only [q11EdgeS005G014082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1896405539097 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1896405539097 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3596353968717783195575409 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-302617716455 : Int) * (-302617716455 : Int) * (3596353968717783195575409 : Int) = (91577482312438777767025 : Int) * 1896405539097 * 1896405539097 := by decide +kernel
  have hBridge6 : (q11EdgeS005G014082F02LogY * q11EdgeS005G014082F02LogY) = N3.frac (91577482312438777767025) (3596353968717783195575409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082F02LogY ^ 2) = (q11EdgeS005G014082F02LogY * q11EdgeS005G014082F02LogY) := pow_two q11EdgeS005G014082F02LogY
  have hBridge8 : (q11EdgeS005G014082F02LogY ^ 2) = N3.frac (91577482312438777767025) (3596353968717783195575409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G014082F02LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G014082F02LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G014082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G014082F02LogH5_exact : hsum (q11EdgeS005G014082F02LogY ^ 2) 5 1 = q11EdgeS005G014082F02LogH5 := by
  have hBridge1 : q11EdgeS005G014082F02LogY = N3.frac (-302617716455) (1896405539097) := by simp only [q11EdgeS005G014082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1896405539097 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1896405539097 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3596353968717783195575409 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-302617716455 : Int) * (-302617716455 : Int) * (3596353968717783195575409 : Int) = (91577482312438777767025 : Int) * 1896405539097 * 1896405539097 := by decide +kernel
  have hBridge6 : (q11EdgeS005G014082F02LogY * q11EdgeS005G014082F02LogY) = N3.frac (91577482312438777767025) (3596353968717783195575409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082F02LogY ^ 2) = (q11EdgeS005G014082F02LogY * q11EdgeS005G014082F02LogY) := pow_two q11EdgeS005G014082F02LogY
  have hBridge8 : (q11EdgeS005G014082F02LogY ^ 2) = N3.frac (91577482312438777767025) (3596353968717783195575409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G014082F02LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G014082F02LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G014082F02LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G014082F02LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3596353968717783195575409 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (91577482312438777767025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3596353968717783195575409 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G014082F02LogY ^ 2) * q11EdgeS005G014082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G014082F02LogY ^ 2) * q11EdgeS005G014082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G014082F02LogY ^ 2) * q11EdgeS005G014082F02LogH6)) = q11EdgeS005G014082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G014082F02LogY ^ 2) 5 0 q11EdgeS005G014082F02LogH6 q11EdgeS005G014082F02LogH5 q11EdgeS005G014082F02LogH6_exact hBridge32
theorem q11EdgeS005G014082F02LogH4_exact : hsum (q11EdgeS005G014082F02LogY ^ 2) 4 2 = q11EdgeS005G014082F02LogH4 := by
  have hBridge1 : q11EdgeS005G014082F02LogY = N3.frac (-302617716455) (1896405539097) := by simp only [q11EdgeS005G014082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1896405539097 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1896405539097 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3596353968717783195575409 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-302617716455 : Int) * (-302617716455 : Int) * (3596353968717783195575409 : Int) = (91577482312438777767025 : Int) * 1896405539097 * 1896405539097 := by decide +kernel
  have hBridge6 : (q11EdgeS005G014082F02LogY * q11EdgeS005G014082F02LogY) = N3.frac (91577482312438777767025) (3596353968717783195575409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082F02LogY ^ 2) = (q11EdgeS005G014082F02LogY * q11EdgeS005G014082F02LogY) := pow_two q11EdgeS005G014082F02LogY
  have hBridge8 : (q11EdgeS005G014082F02LogY ^ 2) = N3.frac (91577482312438777767025) (3596353968717783195575409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G014082F02LogH4 = N3.frac (1495707073952132005601212) (13186631218631871717109833) := by simp only [q11EdgeS005G014082F02LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G014082F02LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G014082F02LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3596353968717783195575409 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (39559893655895615151329499 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (91577482312438777767025 : Int) * (1 : Int) * (39559893655895615151329499 : Int) = (91577482312438777767025 : Int) * 3596353968717783195575409 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G014082F02LogY ^ 2) * q11EdgeS005G014082F02LogH5) = N3.frac (91577482312438777767025) (39559893655895615151329499) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (39559893655895615151329499 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (13186631218631871717109833 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 39559893655895615151329499 + (91577482312438777767025 : Int) * 9) * (13186631218631871717109833 : Int) = (1495707073952132005601212 : Int) * 9 * 39559893655895615151329499 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G014082F02LogY ^ 2) * q11EdgeS005G014082F02LogH5)) = N3.frac (1495707073952132005601212) (13186631218631871717109833) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13186631218631871717109833 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (13186631218631871717109833 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1495707073952132005601212 : Int) * 13186631218631871717109833 = (1495707073952132005601212 : Int) * 13186631218631871717109833 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G014082F02LogY ^ 2) * q11EdgeS005G014082F02LogH5)) = q11EdgeS005G014082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G014082F02LogY ^ 2) 4 1 q11EdgeS005G014082F02LogH5 q11EdgeS005G014082F02LogH4 q11EdgeS005G014082F02LogH5_exact hBridge32
theorem q11EdgeS005G014082F02LogH3_exact : hsum (q11EdgeS005G014082F02LogY ^ 2) 3 3 = q11EdgeS005G014082F02LogH3 := by
  have hBridge1 : q11EdgeS005G014082F02LogY = N3.frac (-302617716455) (1896405539097) := by simp only [q11EdgeS005G014082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1896405539097 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1896405539097 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3596353968717783195575409 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-302617716455 : Int) * (-302617716455 : Int) * (3596353968717783195575409 : Int) = (91577482312438777767025 : Int) * 1896405539097 * 1896405539097 := by decide +kernel
  have hBridge6 : (q11EdgeS005G014082F02LogY * q11EdgeS005G014082F02LogY) = N3.frac (91577482312438777767025) (3596353968717783195575409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082F02LogY ^ 2) = (q11EdgeS005G014082F02LogY * q11EdgeS005G014082F02LogY) := pow_two q11EdgeS005G014082F02LogY
  have hBridge8 : (q11EdgeS005G014082F02LogY ^ 2) = N3.frac (91577482312438777767025) (3596353968717783195575409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G014082F02LogH3 = N3.frac (48382605133910636169892620123338747919684842336797) (331966554620011847732552692659304259386688208276879) := by simp only [q11EdgeS005G014082F02LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G014082F02LogH4 = N3.frac (1495707073952132005601212) (13186631218631871717109833) := by simp only [q11EdgeS005G014082F02LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3596353968717783195575409 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (13186631218631871717109833 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (47423793517144549676078956094186322769526886896697 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (91577482312438777767025 : Int) * (1495707073952132005601212 : Int) * (47423793517144549676078956094186322769526886896697 : Int) = (136973088109440927687666289878917878593993634300 : Int) * 3596353968717783195575409 * 13186631218631871717109833 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G014082F02LogY ^ 2) * q11EdgeS005G014082F02LogH4) = N3.frac (136973088109440927687666289878917878593993634300) (47423793517144549676078956094186322769526886896697) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (47423793517144549676078956094186322769526886896697 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (331966554620011847732552692659304259386688208276879 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 47423793517144549676078956094186322769526886896697 + (136973088109440927687666289878917878593993634300 : Int) * 7) * (331966554620011847732552692659304259386688208276879 : Int) = (48382605133910636169892620123338747919684842336797 : Int) * 7 * 47423793517144549676078956094186322769526886896697 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G014082F02LogY ^ 2) * q11EdgeS005G014082F02LogH4)) = N3.frac (48382605133910636169892620123338747919684842336797) (331966554620011847732552692659304259386688208276879) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (331966554620011847732552692659304259386688208276879 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (331966554620011847732552692659304259386688208276879 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (48382605133910636169892620123338747919684842336797 : Int) * 331966554620011847732552692659304259386688208276879 = (48382605133910636169892620123338747919684842336797 : Int) * 331966554620011847732552692659304259386688208276879 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G014082F02LogY ^ 2) * q11EdgeS005G014082F02LogH4)) = q11EdgeS005G014082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G014082F02LogY ^ 2) 3 2 q11EdgeS005G014082F02LogH4 q11EdgeS005G014082F02LogH3 q11EdgeS005G014082F02LogH4_exact hBridge32
theorem q11EdgeS005G014082F02LogH2_exact : hsum (q11EdgeS005G014082F02LogY ^ 2) 2 4 = q11EdgeS005G014082F02LogH2 := by
  have hBridge1 : q11EdgeS005G014082F02LogY = N3.frac (-302617716455) (1896405539097) := by simp only [q11EdgeS005G014082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1896405539097 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1896405539097 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3596353968717783195575409 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-302617716455 : Int) * (-302617716455 : Int) * (3596353968717783195575409 : Int) = (91577482312438777767025 : Int) * 1896405539097 * 1896405539097 := by decide +kernel
  have hBridge6 : (q11EdgeS005G014082F02LogY * q11EdgeS005G014082F02LogY) = N3.frac (91577482312438777767025) (3596353968717783195575409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082F02LogY ^ 2) = (q11EdgeS005G014082F02LogY * q11EdgeS005G014082F02LogY) := pow_two q11EdgeS005G014082F02LogY
  have hBridge8 : (q11EdgeS005G014082F02LogY ^ 2) = N3.frac (91577482312438777767025) (3596353968717783195575409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G014082F02LogH2 = N3.frac (1216023022018650409632690929526689480541360807333509614968095243338049263136) (5969346180946241775996441686225224599497031271627238207505552642423978342555) := by simp only [q11EdgeS005G014082F02LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G014082F02LogH3 = N3.frac (48382605133910636169892620123338747919684842336797) (331966554620011847732552692659304259386688208276879) := by simp only [q11EdgeS005G014082F02LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3596353968717783195575409 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (331966554620011847732552692659304259386688208276879 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1193869236189248355199288337245044919899406254325447641501110528484795668511 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (91577482312438777767025 : Int) * (48382605133910636169892620123338747919684842336797 : Int) * (1193869236189248355199288337245044919899406254325447641501110528484795668511 : Int) = (4430757165880410886680518456328912128390910601612394693396942970650718925 : Int) * 3596353968717783195575409 * 331966554620011847732552692659304259386688208276879 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G014082F02LogY ^ 2) * q11EdgeS005G014082F02LogH3) = N3.frac (4430757165880410886680518456328912128390910601612394693396942970650718925) (1193869236189248355199288337245044919899406254325447641501110528484795668511) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1193869236189248355199288337245044919899406254325447641501110528484795668511 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (5969346180946241775996441686225224599497031271627238207505552642423978342555 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1193869236189248355199288337245044919899406254325447641501110528484795668511 + (4430757165880410886680518456328912128390910601612394693396942970650718925 : Int) * 5) * (5969346180946241775996441686225224599497031271627238207505552642423978342555 : Int) = (1216023022018650409632690929526689480541360807333509614968095243338049263136 : Int) * 5 * 1193869236189248355199288337245044919899406254325447641501110528484795668511 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G014082F02LogY ^ 2) * q11EdgeS005G014082F02LogH3)) = N3.frac (1216023022018650409632690929526689480541360807333509614968095243338049263136) (5969346180946241775996441686225224599497031271627238207505552642423978342555) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5969346180946241775996441686225224599497031271627238207505552642423978342555 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (5969346180946241775996441686225224599497031271627238207505552642423978342555 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1216023022018650409632690929526689480541360807333509614968095243338049263136 : Int) * 5969346180946241775996441686225224599497031271627238207505552642423978342555 = (1216023022018650409632690929526689480541360807333509614968095243338049263136 : Int) * 5969346180946241775996441686225224599497031271627238207505552642423978342555 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G014082F02LogY ^ 2) * q11EdgeS005G014082F02LogH3)) = q11EdgeS005G014082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G014082F02LogY ^ 2) 2 3 q11EdgeS005G014082F02LogH3 q11EdgeS005G014082F02LogH2 q11EdgeS005G014082F02LogH3_exact hBridge32
theorem q11EdgeS005G014082F02LogH1_exact : hsum (q11EdgeS005G014082F02LogY ^ 2) 1 5 = q11EdgeS005G014082F02LogH1 := by
  have hBridge1 : q11EdgeS005G014082F02LogY = N3.frac (-302617716455) (1896405539097) := by simp only [q11EdgeS005G014082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1896405539097 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1896405539097 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3596353968717783195575409 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-302617716455 : Int) * (-302617716455 : Int) * (3596353968717783195575409 : Int) = (91577482312438777767025 : Int) * 1896405539097 * 1896405539097 := by decide +kernel
  have hBridge6 : (q11EdgeS005G014082F02LogY * q11EdgeS005G014082F02LogY) = N3.frac (91577482312438777767025) (3596353968717783195575409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082F02LogY ^ 2) = (q11EdgeS005G014082F02LogY * q11EdgeS005G014082F02LogY) := pow_two q11EdgeS005G014082F02LogY
  have hBridge8 : (q11EdgeS005G014082F02LogY ^ 2) = N3.frac (91577482312438777767025) (3596353968717783195575409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G014082F02LogH1 = N3.frac (1453464187257843527194208813702466774712313521646044649438517249850188436532853931248964139968193413) (4293576365699271796609525454797198737269324986957089741035860156839905143251215153598894263467245999) := by simp only [q11EdgeS005G014082F02LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G014082F02LogH2 = N3.frac (1216023022018650409632690929526689480541360807333509614968095243338049263136) (5969346180946241775996441686225224599497031271627238207505552642423978342555) := by simp only [q11EdgeS005G014082F02LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3596353968717783195575409 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (5969346180946241775996441686225224599497031271627238207505552642423978342555 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (4293576365699271796609525454797198737269324986957089741035860156839905143251215153598894263467245999 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (91577482312438777767025 : Int) * (1216023022018650409632690929526689480541360807333509614968095243338049263136 : Int) * (4293576365699271796609525454797198737269324986957089741035860156839905143251215153598894263467245999 : Int) = (22272065358086261657700328770067195622538525993681402426563864236886722115782213382666052145778080 : Int) * 3596353968717783195575409 * 5969346180946241775996441686225224599497031271627238207505552642423978342555 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G014082F02LogY ^ 2) * q11EdgeS005G014082F02LogH2) = N3.frac (22272065358086261657700328770067195622538525993681402426563864236886722115782213382666052145778080) (4293576365699271796609525454797198737269324986957089741035860156839905143251215153598894263467245999) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (4293576365699271796609525454797198737269324986957089741035860156839905143251215153598894263467245999 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (4293576365699271796609525454797198737269324986957089741035860156839905143251215153598894263467245999 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 4293576365699271796609525454797198737269324986957089741035860156839905143251215153598894263467245999 + (22272065358086261657700328770067195622538525993681402426563864236886722115782213382666052145778080 : Int) * 3) * (4293576365699271796609525454797198737269324986957089741035860156839905143251215153598894263467245999 : Int) = (1453464187257843527194208813702466774712313521646044649438517249850188436532853931248964139968193413 : Int) * 3 * 4293576365699271796609525454797198737269324986957089741035860156839905143251215153598894263467245999 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G014082F02LogY ^ 2) * q11EdgeS005G014082F02LogH2)) = N3.frac (1453464187257843527194208813702466774712313521646044649438517249850188436532853931248964139968193413) (4293576365699271796609525454797198737269324986957089741035860156839905143251215153598894263467245999) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4293576365699271796609525454797198737269324986957089741035860156839905143251215153598894263467245999 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (4293576365699271796609525454797198737269324986957089741035860156839905143251215153598894263467245999 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1453464187257843527194208813702466774712313521646044649438517249850188436532853931248964139968193413 : Int) * 4293576365699271796609525454797198737269324986957089741035860156839905143251215153598894263467245999 = (1453464187257843527194208813702466774712313521646044649438517249850188436532853931248964139968193413 : Int) * 4293576365699271796609525454797198737269324986957089741035860156839905143251215153598894263467245999 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G014082F02LogY ^ 2) * q11EdgeS005G014082F02LogH2)) = q11EdgeS005G014082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G014082F02LogY ^ 2) 1 4 q11EdgeS005G014082F02LogH2 q11EdgeS005G014082F02LogH1 q11EdgeS005G014082F02LogH2_exact hBridge32
theorem q11EdgeS005G014082F02LogH0_exact : hsum (q11EdgeS005G014082F02LogY ^ 2) 0 6 = q11EdgeS005G014082F02LogH0 := by
  have hBridge1 : q11EdgeS005G014082F02LogY = N3.frac (-302617716455) (1896405539097) := by simp only [q11EdgeS005G014082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1896405539097 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1896405539097 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3596353968717783195575409 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-302617716455 : Int) * (-302617716455 : Int) * (3596353968717783195575409 : Int) = (91577482312438777767025 : Int) * 1896405539097 * 1896405539097 := by decide +kernel
  have hBridge6 : (q11EdgeS005G014082F02LogY * q11EdgeS005G014082F02LogY) = N3.frac (91577482312438777767025) (3596353968717783195575409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082F02LogY ^ 2) = (q11EdgeS005G014082F02LogY * q11EdgeS005G014082F02LogY) := pow_two q11EdgeS005G014082F02LogY
  have hBridge8 : (q11EdgeS005G014082F02LogY ^ 2) = N3.frac (91577482312438777767025) (3596353968717783195575409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G014082F02LogH0 = N3.frac (15574324993675820553831257169977789226755350743642502534423723948640096164139938087867784783165799557627933746576890811644916) (15441220402775452184665830018311337947656578220631220928751206328986729566424567512673995743988536119751651792260611358038591) := by simp only [q11EdgeS005G014082F02LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G014082F02LogH1 = N3.frac (1453464187257843527194208813702466774712313521646044649438517249850188436532853931248964139968193413) (4293576365699271796609525454797198737269324986957089741035860156839905143251215153598894263467245999) := by simp only [q11EdgeS005G014082F02LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3596353968717783195575409 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (4293576365699271796609525454797198737269324986957089741035860156839905143251215153598894263467245999 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (15441220402775452184665830018311337947656578220631220928751206328986729566424567512673995743988536119751651792260611358038591 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (91577482312438777767025 : Int) * (1453464187257843527194208813702466774712313521646044649438517249850188436532853931248964139968193413 : Int) * (15441220402775452184665830018311337947656578220631220928751206328986729566424567512673995743988536119751651792260611358038591 : Int) = (133104590900368369165427151666451279098772523011281605672517619653366597715370575193789039177263437876281954316279453606325 : Int) * 3596353968717783195575409 * 4293576365699271796609525454797198737269324986957089741035860156839905143251215153598894263467245999 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G014082F02LogY ^ 2) * q11EdgeS005G014082F02LogH1) = N3.frac (133104590900368369165427151666451279098772523011281605672517619653366597715370575193789039177263437876281954316279453606325) (15441220402775452184665830018311337947656578220631220928751206328986729566424567512673995743988536119751651792260611358038591) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (15441220402775452184665830018311337947656578220631220928751206328986729566424567512673995743988536119751651792260611358038591 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (15441220402775452184665830018311337947656578220631220928751206328986729566424567512673995743988536119751651792260611358038591 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 15441220402775452184665830018311337947656578220631220928751206328986729566424567512673995743988536119751651792260611358038591 + (133104590900368369165427151666451279098772523011281605672517619653366597715370575193789039177263437876281954316279453606325 : Int) * 1) * (15441220402775452184665830018311337947656578220631220928751206328986729566424567512673995743988536119751651792260611358038591 : Int) = (15574324993675820553831257169977789226755350743642502534423723948640096164139938087867784783165799557627933746576890811644916 : Int) * 1 * 15441220402775452184665830018311337947656578220631220928751206328986729566424567512673995743988536119751651792260611358038591 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G014082F02LogY ^ 2) * q11EdgeS005G014082F02LogH1)) = N3.frac (15574324993675820553831257169977789226755350743642502534423723948640096164139938087867784783165799557627933746576890811644916) (15441220402775452184665830018311337947656578220631220928751206328986729566424567512673995743988536119751651792260611358038591) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (15441220402775452184665830018311337947656578220631220928751206328986729566424567512673995743988536119751651792260611358038591 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (15441220402775452184665830018311337947656578220631220928751206328986729566424567512673995743988536119751651792260611358038591 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (15574324993675820553831257169977789226755350743642502534423723948640096164139938087867784783165799557627933746576890811644916 : Int) * 15441220402775452184665830018311337947656578220631220928751206328986729566424567512673995743988536119751651792260611358038591 = (15574324993675820553831257169977789226755350743642502534423723948640096164139938087867784783165799557627933746576890811644916 : Int) * 15441220402775452184665830018311337947656578220631220928751206328986729566424567512673995743988536119751651792260611358038591 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G014082F02LogY ^ 2) * q11EdgeS005G014082F02LogH1)) = q11EdgeS005G014082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G014082F02LogY ^ 2) 0 5 q11EdgeS005G014082F02LogH1 q11EdgeS005G014082F02LogH0 q11EdgeS005G014082F02LogH1_exact hBridge32
theorem q11EdgeS005G014082F02LogP0_exact : (q11EdgeS005G014082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G014082F02LogP0 := by
  have hBridge1 : q11EdgeS005G014082F02LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G014082F02LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G014082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G014082F02LogP1_exact : (q11EdgeS005G014082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G014082F02LogP1 := by
  have hBridge1 : q11EdgeS005G014082F02LogP1 = N3.frac (91577482312438777767025) (3596353968717783195575409) := by simp only [q11EdgeS005G014082F02LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G014082F02LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G014082F02LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G014082F02LogY = N3.frac (-302617716455) (1896405539097) := by simp only [q11EdgeS005G014082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1896405539097 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1896405539097 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3596353968717783195575409 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-302617716455 : Int) * (-302617716455 : Int) * (3596353968717783195575409 : Int) = (91577482312438777767025 : Int) * 1896405539097 * 1896405539097 := by decide +kernel
  have hBridge8 : (q11EdgeS005G014082F02LogY * q11EdgeS005G014082F02LogY) = N3.frac (91577482312438777767025) (3596353968717783195575409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G014082F02LogY ^ 2) = (q11EdgeS005G014082F02LogY * q11EdgeS005G014082F02LogY) := pow_two q11EdgeS005G014082F02LogY
  have hBridge10 : (q11EdgeS005G014082F02LogY ^ 2) = N3.frac (91577482312438777767025) (3596353968717783195575409) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3596353968717783195575409 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3596353968717783195575409 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (91577482312438777767025 : Int) * (3596353968717783195575409 : Int) = (91577482312438777767025 : Int) * 1 * 3596353968717783195575409 := by decide +kernel
  have hBridge15 : (q11EdgeS005G014082F02LogP0 * (q11EdgeS005G014082F02LogY ^ 2)) = N3.frac (91577482312438777767025) (3596353968717783195575409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3596353968717783195575409 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3596353968717783195575409 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (91577482312438777767025 : Int) * 3596353968717783195575409 = (91577482312438777767025 : Int) * 3596353968717783195575409 := by decide +kernel
  have hBridge19 : (q11EdgeS005G014082F02LogP0 * (q11EdgeS005G014082F02LogY ^ 2)) = q11EdgeS005G014082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G014082F02LogY ^ 2) 0 q11EdgeS005G014082F02LogP0 q11EdgeS005G014082F02LogP1 q11EdgeS005G014082F02LogP0_exact hBridge19
theorem q11EdgeS005G014082F02LogP2_exact : (q11EdgeS005G014082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G014082F02LogP2 := by
  have hBridge1 : q11EdgeS005G014082F02LogP2 = N3.frac (8386435266685037191741454114652435445177350625) (12933761868312149911657897116596269846234605517281) := by simp only [q11EdgeS005G014082F02LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G014082F02LogP1 = N3.frac (91577482312438777767025) (3596353968717783195575409) := by simp only [q11EdgeS005G014082F02LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G014082F02LogY = N3.frac (-302617716455) (1896405539097) := by simp only [q11EdgeS005G014082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1896405539097 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1896405539097 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3596353968717783195575409 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-302617716455 : Int) * (-302617716455 : Int) * (3596353968717783195575409 : Int) = (91577482312438777767025 : Int) * 1896405539097 * 1896405539097 := by decide +kernel
  have hBridge8 : (q11EdgeS005G014082F02LogY * q11EdgeS005G014082F02LogY) = N3.frac (91577482312438777767025) (3596353968717783195575409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G014082F02LogY ^ 2) = (q11EdgeS005G014082F02LogY * q11EdgeS005G014082F02LogY) := pow_two q11EdgeS005G014082F02LogY
  have hBridge10 : (q11EdgeS005G014082F02LogY ^ 2) = N3.frac (91577482312438777767025) (3596353968717783195575409) := hBridge9.trans hBridge8
  have hInt11 : (3596353968717783195575409 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3596353968717783195575409 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (12933761868312149911657897116596269846234605517281 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (91577482312438777767025 : Int) * (91577482312438777767025 : Int) * (12933761868312149911657897116596269846234605517281 : Int) = (8386435266685037191741454114652435445177350625 : Int) * 3596353968717783195575409 * 3596353968717783195575409 := by decide +kernel
  have hBridge15 : (q11EdgeS005G014082F02LogP1 * (q11EdgeS005G014082F02LogY ^ 2)) = N3.frac (8386435266685037191741454114652435445177350625) (12933761868312149911657897116596269846234605517281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12933761868312149911657897116596269846234605517281 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (12933761868312149911657897116596269846234605517281 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8386435266685037191741454114652435445177350625 : Int) * 12933761868312149911657897116596269846234605517281 = (8386435266685037191741454114652435445177350625 : Int) * 12933761868312149911657897116596269846234605517281 := by decide +kernel
  have hBridge19 : (q11EdgeS005G014082F02LogP1 * (q11EdgeS005G014082F02LogY ^ 2)) = q11EdgeS005G014082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G014082F02LogY ^ 2) 1 q11EdgeS005G014082F02LogP1 q11EdgeS005G014082F02LogP2 q11EdgeS005G014082F02LogP1_exact hBridge19
theorem q11EdgeS005G014082F02LogP3_exact : (q11EdgeS005G014082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G014082F02LogP3 := by
  have hBridge1 : q11EdgeS005G014082F02LogP3 = N3.frac (768008627299261777641380937654714419016004366522572524712342988140625) (46514385825555130722050194957599152723353490428264193824718592018888142929) := by simp only [q11EdgeS005G014082F02LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G014082F02LogP2 = N3.frac (8386435266685037191741454114652435445177350625) (12933761868312149911657897116596269846234605517281) := by simp only [q11EdgeS005G014082F02LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G014082F02LogY = N3.frac (-302617716455) (1896405539097) := by simp only [q11EdgeS005G014082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1896405539097 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1896405539097 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3596353968717783195575409 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-302617716455 : Int) * (-302617716455 : Int) * (3596353968717783195575409 : Int) = (91577482312438777767025 : Int) * 1896405539097 * 1896405539097 := by decide +kernel
  have hBridge8 : (q11EdgeS005G014082F02LogY * q11EdgeS005G014082F02LogY) = N3.frac (91577482312438777767025) (3596353968717783195575409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G014082F02LogY ^ 2) = (q11EdgeS005G014082F02LogY * q11EdgeS005G014082F02LogY) := pow_two q11EdgeS005G014082F02LogY
  have hBridge10 : (q11EdgeS005G014082F02LogY ^ 2) = N3.frac (91577482312438777767025) (3596353968717783195575409) := hBridge9.trans hBridge8
  have hInt11 : (12933761868312149911657897116596269846234605517281 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3596353968717783195575409 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (46514385825555130722050194957599152723353490428264193824718592018888142929 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (8386435266685037191741454114652435445177350625 : Int) * (91577482312438777767025 : Int) * (46514385825555130722050194957599152723353490428264193824718592018888142929 : Int) = (768008627299261777641380937654714419016004366522572524712342988140625 : Int) * 12933761868312149911657897116596269846234605517281 * 3596353968717783195575409 := by decide +kernel
  have hBridge15 : (q11EdgeS005G014082F02LogP2 * (q11EdgeS005G014082F02LogY ^ 2)) = N3.frac (768008627299261777641380937654714419016004366522572524712342988140625) (46514385825555130722050194957599152723353490428264193824718592018888142929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (46514385825555130722050194957599152723353490428264193824718592018888142929 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (46514385825555130722050194957599152723353490428264193824718592018888142929 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (768008627299261777641380937654714419016004366522572524712342988140625 : Int) * 46514385825555130722050194957599152723353490428264193824718592018888142929 = (768008627299261777641380937654714419016004366522572524712342988140625 : Int) * 46514385825555130722050194957599152723353490428264193824718592018888142929 := by decide +kernel
  have hBridge19 : (q11EdgeS005G014082F02LogP2 * (q11EdgeS005G014082F02LogY ^ 2)) = q11EdgeS005G014082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G014082F02LogY ^ 2) 2 q11EdgeS005G014082F02LogP2 q11EdgeS005G014082F02LogP3 q11EdgeS005G014082F02LogP2_exact hBridge19
theorem q11EdgeS005G014082F02LogP4_exact : (q11EdgeS005G014082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G014082F02LogP4 := by
  have hBridge1 : q11EdgeS005G014082F02LogP4 = N3.frac (70332296482298530883153545436553001669911032653375562924262196921177210192917259494187890625) (167282196066205394673098394342748002750752921569756743157241304811944356230566824166190685589632961) := by simp only [q11EdgeS005G014082F02LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G014082F02LogP3 = N3.frac (768008627299261777641380937654714419016004366522572524712342988140625) (46514385825555130722050194957599152723353490428264193824718592018888142929) := by simp only [q11EdgeS005G014082F02LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G014082F02LogY = N3.frac (-302617716455) (1896405539097) := by simp only [q11EdgeS005G014082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1896405539097 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1896405539097 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3596353968717783195575409 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-302617716455 : Int) * (-302617716455 : Int) * (3596353968717783195575409 : Int) = (91577482312438777767025 : Int) * 1896405539097 * 1896405539097 := by decide +kernel
  have hBridge8 : (q11EdgeS005G014082F02LogY * q11EdgeS005G014082F02LogY) = N3.frac (91577482312438777767025) (3596353968717783195575409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G014082F02LogY ^ 2) = (q11EdgeS005G014082F02LogY * q11EdgeS005G014082F02LogY) := pow_two q11EdgeS005G014082F02LogY
  have hBridge10 : (q11EdgeS005G014082F02LogY ^ 2) = N3.frac (91577482312438777767025) (3596353968717783195575409) := hBridge9.trans hBridge8
  have hInt11 : (46514385825555130722050194957599152723353490428264193824718592018888142929 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3596353968717783195575409 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (167282196066205394673098394342748002750752921569756743157241304811944356230566824166190685589632961 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (768008627299261777641380937654714419016004366522572524712342988140625 : Int) * (91577482312438777767025 : Int) * (167282196066205394673098394342748002750752921569756743157241304811944356230566824166190685589632961 : Int) = (70332296482298530883153545436553001669911032653375562924262196921177210192917259494187890625 : Int) * 46514385825555130722050194957599152723353490428264193824718592018888142929 * 3596353968717783195575409 := by decide +kernel
  have hBridge15 : (q11EdgeS005G014082F02LogP3 * (q11EdgeS005G014082F02LogY ^ 2)) = N3.frac (70332296482298530883153545436553001669911032653375562924262196921177210192917259494187890625) (167282196066205394673098394342748002750752921569756743157241304811944356230566824166190685589632961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (167282196066205394673098394342748002750752921569756743157241304811944356230566824166190685589632961 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (167282196066205394673098394342748002750752921569756743157241304811944356230566824166190685589632961 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (70332296482298530883153545436553001669911032653375562924262196921177210192917259494187890625 : Int) * 167282196066205394673098394342748002750752921569756743157241304811944356230566824166190685589632961 = (70332296482298530883153545436553001669911032653375562924262196921177210192917259494187890625 : Int) * 167282196066205394673098394342748002750752921569756743157241304811944356230566824166190685589632961 := by decide +kernel
  have hBridge19 : (q11EdgeS005G014082F02LogP3 * (q11EdgeS005G014082F02LogY ^ 2)) = q11EdgeS005G014082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G014082F02LogY ^ 2) 3 q11EdgeS005G014082F02LogP3 q11EdgeS005G014082F02LogP4 q11EdgeS005G014082F02LogP3_exact hBridge19
theorem q11EdgeS005G014082F02LogP5_exact : (q11EdgeS005G014082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G014082F02LogP5 := by
  have hBridge1 : q11EdgeS005G014082F02LogP5 = N3.frac (6440854637100893781055822757816368942533646660313939699827724324527976970620081405231272925106970368614232431640625) (601605989718524111090876494219922257700905644959657958263034012817664788302255877117168665350202705964350069828335507456049) := by simp only [q11EdgeS005G014082F02LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G014082F02LogP4 = N3.frac (70332296482298530883153545436553001669911032653375562924262196921177210192917259494187890625) (167282196066205394673098394342748002750752921569756743157241304811944356230566824166190685589632961) := by simp only [q11EdgeS005G014082F02LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G014082F02LogY = N3.frac (-302617716455) (1896405539097) := by simp only [q11EdgeS005G014082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1896405539097 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1896405539097 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3596353968717783195575409 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-302617716455 : Int) * (-302617716455 : Int) * (3596353968717783195575409 : Int) = (91577482312438777767025 : Int) * 1896405539097 * 1896405539097 := by decide +kernel
  have hBridge8 : (q11EdgeS005G014082F02LogY * q11EdgeS005G014082F02LogY) = N3.frac (91577482312438777767025) (3596353968717783195575409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G014082F02LogY ^ 2) = (q11EdgeS005G014082F02LogY * q11EdgeS005G014082F02LogY) := pow_two q11EdgeS005G014082F02LogY
  have hBridge10 : (q11EdgeS005G014082F02LogY ^ 2) = N3.frac (91577482312438777767025) (3596353968717783195575409) := hBridge9.trans hBridge8
  have hInt11 : (167282196066205394673098394342748002750752921569756743157241304811944356230566824166190685589632961 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3596353968717783195575409 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (601605989718524111090876494219922257700905644959657958263034012817664788302255877117168665350202705964350069828335507456049 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (70332296482298530883153545436553001669911032653375562924262196921177210192917259494187890625 : Int) * (91577482312438777767025 : Int) * (601605989718524111090876494219922257700905644959657958263034012817664788302255877117168665350202705964350069828335507456049 : Int) = (6440854637100893781055822757816368942533646660313939699827724324527976970620081405231272925106970368614232431640625 : Int) * 167282196066205394673098394342748002750752921569756743157241304811944356230566824166190685589632961 * 3596353968717783195575409 := by decide +kernel
  have hBridge15 : (q11EdgeS005G014082F02LogP4 * (q11EdgeS005G014082F02LogY ^ 2)) = N3.frac (6440854637100893781055822757816368942533646660313939699827724324527976970620081405231272925106970368614232431640625) (601605989718524111090876494219922257700905644959657958263034012817664788302255877117168665350202705964350069828335507456049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (601605989718524111090876494219922257700905644959657958263034012817664788302255877117168665350202705964350069828335507456049 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (601605989718524111090876494219922257700905644959657958263034012817664788302255877117168665350202705964350069828335507456049 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (6440854637100893781055822757816368942533646660313939699827724324527976970620081405231272925106970368614232431640625 : Int) * 601605989718524111090876494219922257700905644959657958263034012817664788302255877117168665350202705964350069828335507456049 = (6440854637100893781055822757816368942533646660313939699827724324527976970620081405231272925106970368614232431640625 : Int) * 601605989718524111090876494219922257700905644959657958263034012817664788302255877117168665350202705964350069828335507456049 := by decide +kernel
  have hBridge19 : (q11EdgeS005G014082F02LogP4 * (q11EdgeS005G014082F02LogY ^ 2)) = q11EdgeS005G014082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G014082F02LogY ^ 2) 4 q11EdgeS005G014082F02LogP4 q11EdgeS005G014082F02LogP5 q11EdgeS005G014082F02LogP4_exact hBridge19
theorem q11EdgeS005G014082F02LogP6_exact : (q11EdgeS005G014082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G014082F02LogP6 := by
  have hBridge1 : q11EdgeS005G014082F02LogP6 = N3.frac (589837251606096383009430156181418969735490015229356159255550912923643866432407510731876303916839181727454766977629479128114609394775390625) (2163588088728604059802815376667036981744435556891025752736140111365580652124806429489641457914367077164294836913443019130951878156033879306332699041) := by simp only [q11EdgeS005G014082F02LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G014082F02LogP5 = N3.frac (6440854637100893781055822757816368942533646660313939699827724324527976970620081405231272925106970368614232431640625) (601605989718524111090876494219922257700905644959657958263034012817664788302255877117168665350202705964350069828335507456049) := by simp only [q11EdgeS005G014082F02LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G014082F02LogY = N3.frac (-302617716455) (1896405539097) := by simp only [q11EdgeS005G014082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1896405539097 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1896405539097 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3596353968717783195575409 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-302617716455 : Int) * (-302617716455 : Int) * (3596353968717783195575409 : Int) = (91577482312438777767025 : Int) * 1896405539097 * 1896405539097 := by decide +kernel
  have hBridge8 : (q11EdgeS005G014082F02LogY * q11EdgeS005G014082F02LogY) = N3.frac (91577482312438777767025) (3596353968717783195575409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G014082F02LogY ^ 2) = (q11EdgeS005G014082F02LogY * q11EdgeS005G014082F02LogY) := pow_two q11EdgeS005G014082F02LogY
  have hBridge10 : (q11EdgeS005G014082F02LogY ^ 2) = N3.frac (91577482312438777767025) (3596353968717783195575409) := hBridge9.trans hBridge8
  have hInt11 : (601605989718524111090876494219922257700905644959657958263034012817664788302255877117168665350202705964350069828335507456049 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3596353968717783195575409 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2163588088728604059802815376667036981744435556891025752736140111365580652124806429489641457914367077164294836913443019130951878156033879306332699041 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (6440854637100893781055822757816368942533646660313939699827724324527976970620081405231272925106970368614232431640625 : Int) * (91577482312438777767025 : Int) * (2163588088728604059802815376667036981744435556891025752736140111365580652124806429489641457914367077164294836913443019130951878156033879306332699041 : Int) = (589837251606096383009430156181418969735490015229356159255550912923643866432407510731876303916839181727454766977629479128114609394775390625 : Int) * 601605989718524111090876494219922257700905644959657958263034012817664788302255877117168665350202705964350069828335507456049 * 3596353968717783195575409 := by decide +kernel
  have hBridge15 : (q11EdgeS005G014082F02LogP5 * (q11EdgeS005G014082F02LogY ^ 2)) = N3.frac (589837251606096383009430156181418969735490015229356159255550912923643866432407510731876303916839181727454766977629479128114609394775390625) (2163588088728604059802815376667036981744435556891025752736140111365580652124806429489641457914367077164294836913443019130951878156033879306332699041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2163588088728604059802815376667036981744435556891025752736140111365580652124806429489641457914367077164294836913443019130951878156033879306332699041 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2163588088728604059802815376667036981744435556891025752736140111365580652124806429489641457914367077164294836913443019130951878156033879306332699041 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (589837251606096383009430156181418969735490015229356159255550912923643866432407510731876303916839181727454766977629479128114609394775390625 : Int) * 2163588088728604059802815376667036981744435556891025752736140111365580652124806429489641457914367077164294836913443019130951878156033879306332699041 = (589837251606096383009430156181418969735490015229356159255550912923643866432407510731876303916839181727454766977629479128114609394775390625 : Int) * 2163588088728604059802815376667036981744435556891025752736140111365580652124806429489641457914367077164294836913443019130951878156033879306332699041 := by decide +kernel
  have hBridge19 : (q11EdgeS005G014082F02LogP5 * (q11EdgeS005G014082F02LogY ^ 2)) = q11EdgeS005G014082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G014082F02LogY ^ 2) 5 q11EdgeS005G014082F02LogP5 q11EdgeS005G014082F02LogP6 q11EdgeS005G014082F02LogP5_exact hBridge19
def q11EdgeS005G014082F02LogPositive : QI := ⟨((673640234475 : Rat) / 274877906944), ((2694560938099 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G014082F02LogPositive_exact : logPos q11EdgeS005G014082F02LogArgument q11EdgeS005G014082F02LogK = q11EdgeS005G014082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G014082F02LogArgument q11EdgeS005G014082F02LogK q11EdgeS005G014082F02LogDown q11EdgeS005G014082F02LogUp q11EdgeS005G014082F02LogY q11EdgeS005G014082F02LogH0 q11EdgeS005G014082F02LogP6 q11EdgeS005G014082F02LogPositive
    q11EdgeS005G014082F02LogDown_exact q11EdgeS005G014082F02LogUp_exact q11EdgeS005G014082F02LogY_exact q11EdgeS005G014082F02LogH0_exact q11EdgeS005G014082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G014082F02LogDown = N3.frac (796893911321) (1099511627776) := by simp only [q11EdgeS005G014082F02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G014082F02LogUp = N3.frac (398446955661) (549755813888) := by simp only [q11EdgeS005G014082F02LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G014082F02LogY = N3.frac (-302617716455) (1896405539097) := by simp only [q11EdgeS005G014082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G014082F02LogH0 = N3.frac (15574324993675820553831257169977789226755350743642502534423723948640096164139938087867784783165799557627933746576890811644916) (15441220402775452184665830018311337947656578220631220928751206328986729566424567512673995743988536119751651792260611358038591) := by simp only [q11EdgeS005G014082F02LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G014082F02LogP6 = N3.frac (589837251606096383009430156181418969735490015229356159255550912923643866432407510731876303916839181727454766977629479128114609394775390625) (2163588088728604059802815376667036981744435556891025752736140111365580652124806429489641457914367077164294836913443019130951878156033879306332699041) := by simp only [q11EdgeS005G014082F02LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (796893911321 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G014082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1896405539097 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-302617716455 : Int) * 1 < (0 : Int) * 1896405539097 := by decide +kernel
  have hBridge16 : q11EdgeS005G014082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G014082F02LogY) = N3.frac (302617716455) (1896405539097) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-302617716455) (1896405539097))
  have hInt18 : (1896405539097 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (15441220402775452184665830018311337947656578220631220928751206328986729566424567512673995743988536119751651792260611358038591 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (29282815902240976875299149772670678222213026788314499533017740465311157221174331024657601278891663437165487766858210934759975449885292327 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-302617716455 : Int) * (15574324993675820553831257169977789226755350743642502534423723948640096164139938087867784783165799557627933746576890811644916 : Int) * (29282815902240976875299149772670678222213026788314499533017740465311157221174331024657601278891663437165487766858210934759975449885292327 : Int) = (-4713066664914209132548768446180524358870004430993680225848857370714761603843632923215628171041031587783614486909131370493856002230292780 : Int) * 1896405539097 * 15441220402775452184665830018311337947656578220631220928751206328986729566424567512673995743988536119751651792260611358038591 := by decide +kernel
  have hBridge22 : (q11EdgeS005G014082F02LogY * q11EdgeS005G014082F02LogH0) = N3.frac (-4713066664914209132548768446180524358870004430993680225848857370714761603843632923215628171041031587783614486909131370493856002230292780) (29282815902240976875299149772670678222213026788314499533017740465311157221174331024657601278891663437165487766858210934759975449885292327) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (29282815902240976875299149772670678222213026788314499533017740465311157221174331024657601278891663437165487766858210934759975449885292327 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (29282815902240976875299149772670678222213026788314499533017740465311157221174331024657601278891663437165487766858210934759975449885292327 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-4713066664914209132548768446180524358870004430993680225848857370714761603843632923215628171041031587783614486909131370493856002230292780 : Int) * (29282815902240976875299149772670678222213026788314499533017740465311157221174331024657601278891663437165487766858210934759975449885292327 : Int) = (-9426133329828418265097536892361048717740008861987360451697714741429523207687265846431256342082063175567228973818262740987712004460585560 : Int) * 1 * 29282815902240976875299149772670678222213026788314499533017740465311157221174331024657601278891663437165487766858210934759975449885292327 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G014082F02LogY * q11EdgeS005G014082F02LogH0)) = N3.frac (-9426133329828418265097536892361048717740008861987360451697714741429523207687265846431256342082063175567228973818262740987712004460585560) (29282815902240976875299149772670678222213026788314499533017740465311157221174331024657601278891663437165487766858210934759975449885292327) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1896405539097 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (2163588088728604059802815376667036981744435556891025752736140111365580652124806429489641457914367077164294836913443019130951878156033879306332699041 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (4103040435789216251354620921906613382434692059745901105898890010689169593443176355443075227573336334231302748236691604221424080933258087169322094530886659905977 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (302617716455 : Int) * (589837251606096383009430156181418969735490015229356159255550912923643866432407510731876303916839181727454766977629479128114609394775390625 : Int) * (4103040435789216251354620921906613382434692059745901105898890010689169593443176355443075227573336334231302748236691604221424080933258087169322094530886659905977 : Int) = (178495202161130168582948814594435011322972743779160933993804130051943654637442188505671312868839445395833123762074375042841127484571218318568115234375 : Int) * 1896405539097 * 2163588088728604059802815376667036981744435556891025752736140111365580652124806429489641457914367077164294836913443019130951878156033879306332699041 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G014082F02LogY) * q11EdgeS005G014082F02LogP6) = N3.frac (178495202161130168582948814594435011322972743779160933993804130051943654637442188505671312868839445395833123762074375042841127484571218318568115234375) (4103040435789216251354620921906613382434692059745901105898890010689169593443176355443075227573336334231302748236691604221424080933258087169322094530886659905977) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1896405539097 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1896405539097 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (3596353968717783195575409 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-302617716455 : Int) * (-302617716455 : Int) * (3596353968717783195575409 : Int) = (91577482312438777767025 : Int) * 1896405539097 * 1896405539097 := by decide +kernel
  have hBridge37 : (q11EdgeS005G014082F02LogY * q11EdgeS005G014082F02LogY) = N3.frac (91577482312438777767025) (3596353968717783195575409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G014082F02LogY ^ 2) = (q11EdgeS005G014082F02LogY * q11EdgeS005G014082F02LogY) := pow_two q11EdgeS005G014082F02LogY
  have hBridge39 : (q11EdgeS005G014082F02LogY ^ 2) = N3.frac (91577482312438777767025) (3596353968717783195575409) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (3596353968717783195575409 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (3596353968717783195575409 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 3596353968717783195575409 - (91577482312438777767025 : Int) * 1) * (3596353968717783195575409 : Int) = (3504776486405344417808384 : Int) * 1 * 3596353968717783195575409 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G014082F02LogY ^ 2)) = N3.frac (3504776486405344417808384) (3596353968717783195575409) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4103040435789216251354620921906613382434692059745901105898890010689169593443176355443075227573336334231302748236691604221424080933258087169322094530886659905977 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (3596353968717783195575409 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (3998560699866649730723461244976398332614748272365489878187483223770490356582679332638542504430896178521473224298919234060085757401264644812684316282173786161152 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (3504776486405344417808384 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (178495202161130168582948814594435011322972743779160933993804130051943654637442188505671312868839445395833123762074375042841127484571218318568115234375 : Int) * 3596353968717783195575409 * (3998560699866649730723461244976398332614748272365489878187483223770490356582679332638542504430896178521473224298919234060085757401264644812684316282173786161152 : Int) = (178495202161130168582948814594435011322972743779160933993804130051943654637442188505671312868839445395833123762074375042841127484571218318568115234375 : Int) * 4103040435789216251354620921906613382434692059745901105898890010689169593443176355443075227573336334231302748236691604221424080933258087169322094530886659905977 * (3504776486405344417808384 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G014082F02LogY) * q11EdgeS005G014082F02LogP6) / ((1 : Rat) - (q11EdgeS005G014082F02LogY ^ 2))) = N3.frac (178495202161130168582948814594435011322972743779160933993804130051943654637442188505671312868839445395833123762074375042841127484571218318568115234375) (3998560699866649730723461244976398332614748272365489878187483223770490356582679332638542504430896178521473224298919234060085757401264644812684316282173786161152) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (3998560699866649730723461244976398332614748272365489878187483223770490356582679332638542504430896178521473224298919234060085757401264644812684316282173786161152 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (1999280349933324865361730622488199166307374136182744939093741611885245178291339666319271252215448089260736612149459617030042878700632322406342158141086893080576 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (178495202161130168582948814594435011322972743779160933993804130051943654637442188505671312868839445395833123762074375042841127484571218318568115234375 : Int) * (1999280349933324865361730622488199166307374136182744939093741611885245178291339666319271252215448089260736612149459617030042878700632322406342158141086893080576 : Int) = (178495202161130168582948814594435011322972743779160933993804130051943654637442188505671312868839445395833123762074375042841127484571218318568115234375 : Int) * 1 * 3998560699866649730723461244976398332614748272365489878187483223770490356582679332638542504430896178521473224298919234060085757401264644812684316282173786161152 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G014082F02LogY) * q11EdgeS005G014082F02LogP6) / ((1 : Rat) - (q11EdgeS005G014082F02LogY ^ 2)))) = N3.frac (178495202161130168582948814594435011322972743779160933993804130051943654637442188505671312868839445395833123762074375042841127484571218318568115234375) (1999280349933324865361730622488199166307374136182744939093741611885245178291339666319271252215448089260736612149459617030042878700632322406342158141086893080576) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS005G014082F02LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS005G014082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS005G014082F02LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G014082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((398446955661 : Int) * 1099511627776 - (796893911321 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge71 : (q11EdgeS005G014082F02LogUp - q11EdgeS005G014082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (796893911321 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (796893911321 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 1099511627776 * (796893911321 : Int) = (1 : Int) * 1099511627776 * (796893911321 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G014082F02LogUp - q11EdgeS005G014082F02LogDown) / q11EdgeS005G014082F02LogDown) = N3.frac (1) (796893911321) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (29282815902240976875299149772670678222213026788314499533017740465311157221174331024657601278891663437165487766858210934759975449885292327 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (1999280349933324865361730622488199166307374136182744939093741611885245178291339666319271252215448089260736612149459617030042878700632322406342158141086893080576 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (153944586944866014632853257931591335805667808486071360310218104115163878728433154306583886420589502873076719135508390511313301659948688825288346176863690767204352 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-9426133329828418265097536892361048717740008861987360451697714741429523207687265846431256342082063175567228973818262740987712004460585560 : Int) * 1999280349933324865361730622488199166307374136182744939093741611885245178291339666319271252215448089260736612149459617030042878700632322406342158141086893080576 - (178495202161130168582948814594435011322972743779160933993804130051943654637442188505671312868839445395833123762074375042841127484571218318568115234375 : Int) * 29282815902240976875299149772670678222213026788314499533017740465311157221174331024657601278891663437165487766858210934759975449885292327) * (153944586944866014632853257931591335805667808486071360310218104115163878728433154306583886420589502873076719135508390511313301659948688825288346176863690767204352 : Int) = (-49554735691900660481682422092281026491998979517049254666038085137396148310963488974503372452041199810882844811246086313878605252763230844364579101995771649049435 : Int) * 29282815902240976875299149772670678222213026788314499533017740465311157221174331024657601278891663437165487766858210934759975449885292327 * 1999280349933324865361730622488199166307374136182744939093741611885245178291339666319271252215448089260736612149459617030042878700632322406342158141086893080576 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G014082F02LogY * q11EdgeS005G014082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G014082F02LogY) * q11EdgeS005G014082F02LogP6) / ((1 : Rat) - (q11EdgeS005G014082F02LogY ^ 2))))) = N3.frac (-49554735691900660481682422092281026491998979517049254666038085137396148310963488974503372452041199810882844811246086313878605252763230844364579101995771649049435) (153944586944866014632853257931591335805667808486071360310218104115163878728433154306583886420589502873076719135508390511313301659948688825288346176863690767204352) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G014082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (153944586944866014632853257931591335805667808486071360310218104115163878728433154306583886420589502873076719135508390511313301659948688825288346176863690767204352 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (73406499359543807331492070165439289000352768176112823634251644189435901035515381959239905557913543163812980239633746390968943433737129604953930939132542976000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-49554735691900660481682422092281026491998979517049254666038085137396148310963488974503372452041199810882844811246086313878605252763230844364579101995771649049435 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 153944586944866014632853257931591335805667808486071360310218104115163878728433154306583886420589502873076719135508390511313301659948688825288346176863690767204352) * (73406499359543807331492070165439289000352768176112823634251644189435901035515381959239905557913543163812980239633746390968943433737129604953930939132542976000000000000000000000 : Int) = (179896492920540004291716813753558307398211182663992177994406907943096866829405047528728485673261696364207627058840391437334770785043598994947077454523923571902318297962583535593 : Int) * 153944586944866014632853257931591335805667808486071360310218104115163878728433154306583886420589502873076719135508390511313301659948688825288346176863690767204352 * 250000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G014082F02LogY * q11EdgeS005G014082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G014082F02LogY) * q11EdgeS005G014082F02LogP6) / ((1 : Rat) - (q11EdgeS005G014082F02LogY ^ 2))))) + ((q11EdgeS005G014082F02LogK : Rat) * L2.lo)) = N3.frac (179896492920540004291716813753558307398211182663992177994406907943096866829405047528728485673261696364207627058840391437334770785043598994947077454523923571902318297962583535593) (73406499359543807331492070165439289000352768176112823634251644189435901035515381959239905557913543163812980239633746390968943433737129604953930939132542976000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (29282815902240976875299149772670678222213026788314499533017740465311157221174331024657601278891663437165487766858210934759975449885292327 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (1999280349933324865361730622488199166307374136182744939093741611885245178291339666319271252215448089260736612149459617030042878700632322406342158141086893080576 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (153944586944866014632853257931591335805667808486071360310218104115163878728433154306583886420589502873076719135508390511313301659948688825288346176863690767204352 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-9426133329828418265097536892361048717740008861987360451697714741429523207687265846431256342082063175567228973818262740987712004460585560 : Int) * 1999280349933324865361730622488199166307374136182744939093741611885245178291339666319271252215448089260736612149459617030042878700632322406342158141086893080576 + (178495202161130168582948814594435011322972743779160933993804130051943654637442188505671312868839445395833123762074375042841127484571218318568115234375 : Int) * 29282815902240976875299149772670678222213026788314499533017740465311157221174331024657601278891663437165487766858210934759975449885292327) * (153944586944866014632853257931591335805667808486071360310218104115163878728433154306583886420589502873076719135508390511313301659948688825288346176863690767204352 : Int) = (-49554735664412399348868376130506909044455987773311452124047301302350312282964166160337275422167817629081570220287785254519151496165697211740611480936281902955685 : Int) * 29282815902240976875299149772670678222213026788314499533017740465311157221174331024657601278891663437165487766858210934759975449885292327 * 1999280349933324865361730622488199166307374136182744939093741611885245178291339666319271252215448089260736612149459617030042878700632322406342158141086893080576 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G014082F02LogY * q11EdgeS005G014082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G014082F02LogY) * q11EdgeS005G014082F02LogP6) / ((1 : Rat) - (q11EdgeS005G014082F02LogY ^ 2))))) = N3.frac (-49554735664412399348868376130506909044455987773311452124047301302350312282964166160337275422167817629081570220287785254519151496165697211740611480936281902955685) (153944586944866014632853257931591335805667808486071360310218104115163878728433154306583886420589502873076719135508390511313301659948688825288346176863690767204352) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (153944586944866014632853257931591335805667808486071360310218104115163878728433154306583886420589502873076719135508390511313301659948688825288346176863690767204352 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (796893911321 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (153944586944866014632853257931591335805667808486071360310218104115163878728433154306583886420589502873076719135508390511313301659948688825288346176863690767204352 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-49554735664412399348868376130506909044455987773311452124047301302350312282964166160337275422167817629081570220287785254519151496165697211740611480936281902955685 : Int) * 796893911321 + (1 : Int) * 153944586944866014632853257931591335805667808486071360310218104115163878728433154306583886420589502873076719135508390511313301659948688825288346176863690767204352) * (153944586944866014632853257931591335805667808486071360310218104115163878728433154306583886420589502873076719135508390511313301659948688825288346176863690767204352 : Int) = (-49554735664219218569397148643084697790455000026686103970496991889808485516905167515505749548812682806030335706998060243218987776024082592860068426862633665707173 : Int) * 153944586944866014632853257931591335805667808486071360310218104115163878728433154306583886420589502873076719135508390511313301659948688825288346176863690767204352 * 796893911321 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G014082F02LogY * q11EdgeS005G014082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G014082F02LogY) * q11EdgeS005G014082F02LogP6) / ((1 : Rat) - (q11EdgeS005G014082F02LogY ^ 2))))) + ((q11EdgeS005G014082F02LogUp - q11EdgeS005G014082F02LogDown) / q11EdgeS005G014082F02LogDown)) = N3.frac (-49554735664219218569397148643084697790455000026686103970496991889808485516905167515505749548812682806030335706998060243218987776024082592860068426862633665707173) (153944586944866014632853257931591335805667808486071360310218104115163878728433154306583886420589502873076719135508390511313301659948688825288346176863690767204352) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G014082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (153944586944866014632853257931591335805667808486071360310218104115163878728433154306583886420589502873076719135508390511313301659948688825288346176863690767204352 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (73406499359543807331492070165439289000352768176112823634251644189435901035515381959239905557913543163812980239633746390968943433737129604953930939132542976000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-49554735664219218569397148643084697790455000026686103970496991889808485516905167515505749548812682806030335706998060243218987776024082592860068426862633665707173 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 153944586944866014632853257931591335805667808486071360310218104115163878728433154306583886420589502873076719135508390511313301659948688825288346176863690767204352) * (73406499359543807331492070165439289000352768176112823634251644189435901035515381959239905557913543163812980239633746390968943433737129604953930939132542976000000000000000000000 : Int) = (179896492933739544388429427716197063558983216604350109149975872177225794172439407401288165857693845117411421848121466000433642184580295340061672811356872608807328227956906676247 : Int) * 153944586944866014632853257931591335805667808486071360310218104115163878728433154306583886420589502873076719135508390511313301659948688825288346176863690767204352 * 125000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G014082F02LogY * q11EdgeS005G014082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G014082F02LogY) * q11EdgeS005G014082F02LogP6) / ((1 : Rat) - (q11EdgeS005G014082F02LogY ^ 2))))) + ((q11EdgeS005G014082F02LogUp - q11EdgeS005G014082F02LogDown) / q11EdgeS005G014082F02LogDown)) + ((q11EdgeS005G014082F02LogK : Rat) * L2.hi)) = N3.frac (179896492933739544388429427716197063558983216604350109149975872177225794172439407401288165857693845117411421848121466000433642184580295340061672811356872608807328227956906676247) (73406499359543807331492070165439289000352768176112823634251644189435901035515381959239905557913543163812980239633746390968943433737129604953930939132542976000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (73406499359543807331492070165439289000352768176112823634251644189435901035515381959239905557913543163812980239633746390968943433737129604953930939132542976000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (2694560937900 : Int) * 73406499359543807331492070165439289000352768176112823634251644189435901035515381959239905557913543163812980239633746390968943433737129604953930939132542976000000000000000000000 ≤ (179896492920540004291716813753558307398211182663992177994406907943096866829405047528728485673261696364207627058840391437334770785043598994947077454523923571902318297962583535593 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (179896492920540004291716813753558307398211182663992177994406907943096866829405047528728485673261696364207627058840391437334770785043598994947077454523923571902318297962583535593 : Int) * 1099511627776 < ((2694560937900 : Int)+1) * 73406499359543807331492070165439289000352768176112823634251644189435901035515381959239905557913543163812980239633746390968943433737129604953930939132542976000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G014082F02LogY * q11EdgeS005G014082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G014082F02LogY) * q11EdgeS005G014082F02LogP6) / ((1 : Rat) - (q11EdgeS005G014082F02LogY ^ 2))))) + ((q11EdgeS005G014082F02LogK : Rat) * L2.lo))) = N3.frac (2694560937900) 1099511627776 := root129_rdn_cert (2694560937900 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (73406499359543807331492070165439289000352768176112823634251644189435901035515381959239905557913543163812980239633746390968943433737129604953930939132542976000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((2694560938099 : Int)-1) * 73406499359543807331492070165439289000352768176112823634251644189435901035515381959239905557913543163812980239633746390968943433737129604953930939132542976000000000000000000000 < (179896492933739544388429427716197063558983216604350109149975872177225794172439407401288165857693845117411421848121466000433642184580295340061672811356872608807328227956906676247 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (179896492933739544388429427716197063558983216604350109149975872177225794172439407401288165857693845117411421848121466000433642184580295340061672811356872608807328227956906676247 : Int) * 1099511627776 ≤ (2694560938099 : Int) * 73406499359543807331492070165439289000352768176112823634251644189435901035515381959239905557913543163812980239633746390968943433737129604953930939132542976000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G014082F02LogY * q11EdgeS005G014082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G014082F02LogY) * q11EdgeS005G014082F02LogP6) / ((1 : Rat) - (q11EdgeS005G014082F02LogY ^ 2))))) + ((q11EdgeS005G014082F02LogUp - q11EdgeS005G014082F02LogDown) / q11EdgeS005G014082F02LogDown)) + ((q11EdgeS005G014082F02LogK : Rat) * L2.hi))) = N3.frac (2694560938099) 1099511627776 := root129_rup_cert (2694560938099 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G014082F02LogPositive.lo = N3.frac (673640234475) (274877906944) := by simp only [q11EdgeS005G014082F02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G014082F02LogPositive.hi = N3.frac (2694560938099) (1099511627776) := by simp only [q11EdgeS005G014082F02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (2694560937900 : Int) * 274877906944 = (673640234475 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G014082F02LogY * q11EdgeS005G014082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G014082F02LogY) * q11EdgeS005G014082F02LogP6) / ((1 : Rat) - (q11EdgeS005G014082F02LogY ^ 2))))) + ((q11EdgeS005G014082F02LogK : Rat) * L2.lo))) = q11EdgeS005G014082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (2694560938099 : Int) * 1099511627776 = (2694560938099 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G014082F02LogY * q11EdgeS005G014082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G014082F02LogY) * q11EdgeS005G014082F02LogP6) / ((1 : Rat) - (q11EdgeS005G014082F02LogY ^ 2))))) + ((q11EdgeS005G014082F02LogUp - q11EdgeS005G014082F02LogDown) / q11EdgeS005G014082F02LogDown)) + ((q11EdgeS005G014082F02LogK : Rat) * L2.hi))) = q11EdgeS005G014082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G014082F02LogValue : QI := ⟨((673640234475 : Rat) / 274877906944), ((2694560938099 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G014082F02LogValue_exact : logI q11EdgeS005G014082F02LogArgument = q11EdgeS005G014082F02LogValue := by
  refine q11LogI082_exact q11EdgeS005G014082F02LogArgument q11EdgeS005G014082F02LogK q11EdgeS005G014082F02LogPositive q11EdgeS005G014082F02LogValue q11EdgeS005G014082F02LogK_exact q11EdgeS005G014082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G014082F02LogArgument = N3.frac (601048627800067028033237486518617252919001) (51830923299199166392004419872000025000000) := by simp only [q11EdgeS005G014082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (51830923299199166392004419872000025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 51830923299199166392004419872000025000000 < (601048627800067028033237486518617252919001 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G014082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G014082F02LogPositive.lo = N3.frac (673640234475) (274877906944) := by simp only [q11EdgeS005G014082F02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G014082F02LogPositive.hi = N3.frac (2694560938099) (1099511627776) := by simp only [q11EdgeS005G014082F02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G014082F02LogValue.lo = N3.frac (673640234475) (274877906944) := by simp only [q11EdgeS005G014082F02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G014082F02LogValue.hi = N3.frac (2694560938099) (1099511627776) := by simp only [q11EdgeS005G014082F02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (673640234475 : Int) * 274877906944 = (673640234475 : Int) * 274877906944 := by decide +kernel
  have hBridge16 : q11EdgeS005G014082F02LogPositive.lo = q11EdgeS005G014082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2694560938099 : Int) * 1099511627776 = (2694560938099 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G014082F02LogPositive.hi = q11EdgeS005G014082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G014082F02AtanMagnitude : Rat := ((734699378458322571749 : Rat) / 247518587368750000000)
def q11EdgeS005G014082F02AtanReduced : Rat := ((247518587368750000000 : Rat) / 734699378458322571749)
def q11EdgeS005G014082F02AtanRatio : Rat := ((255374971016677428251 : Rat) / 3186316101202040286996)
def q11EdgeS005G014082F02AtanDown : Rat := ((11015375639 : Rat) / 137438953472)
def q11EdgeS005G014082F02AtanUp : Rat := ((88123005113 : Rat) / 1099511627776)
def q11EdgeS005G014082F02AtanIndex : Nat := 1
theorem q11EdgeS005G014082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G014082F02AtanArgument = q11EdgeS005G014082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS005G014082F02AtanArgument = N3.frac (734699378458322571749) (247518587368750000000) := by simp only [q11EdgeS005G014082F02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (247518587368750000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 247518587368750000000 ≤ (734699378458322571749 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G014082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G014082F02AtanMagnitude = N3.frac (734699378458322571749) (247518587368750000000) := by simp only [q11EdgeS005G014082F02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (247518587368750000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (247518587368750000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (734699378458322571749 : Int) * 247518587368750000000 = (734699378458322571749 : Int) * 247518587368750000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G014082F02AtanArgument = q11EdgeS005G014082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G014082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS005G014082F02AtanMagnitude = q11EdgeS005G014082F02AtanReduced := by
  have hBridge1 : q11EdgeS005G014082F02AtanMagnitude = N3.frac (734699378458322571749) (247518587368750000000) := by simp only [q11EdgeS005G014082F02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (247518587368750000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 247518587368750000000 < (734699378458322571749 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G014082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (247518587368750000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (734699378458322571749 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (734699378458322571749 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 247518587368750000000 * (734699378458322571749 : Int) = (247518587368750000000 : Int) * 1 * (734699378458322571749 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G014082F02AtanMagnitude) = N3.frac (247518587368750000000) (734699378458322571749) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G014082F02AtanReduced = N3.frac (247518587368750000000) (734699378458322571749) := by simp only [q11EdgeS005G014082F02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (734699378458322571749 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (734699378458322571749 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (247518587368750000000 : Int) * 734699378458322571749 = (247518587368750000000 : Int) * 734699378458322571749 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G014082F02AtanMagnitude) = q11EdgeS005G014082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G014082F02AtanIndex_exact : atIdx q11EdgeS005G014082F02AtanReduced = q11EdgeS005G014082F02AtanIndex := by
  have hBridge1 : q11EdgeS005G014082F02AtanReduced = N3.frac (247518587368750000000) (734699378458322571749) := by simp only [q11EdgeS005G014082F02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (734699378458322571749 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 734699378458322571749 ≤ (247518587368750000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G014082F02AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (734699378458322571749 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (247518587368750000000 : Int) * 8 < (3 : Int) * 734699378458322571749 := by decide +kernel
  have hBridge25 : q11EdgeS005G014082F02AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G014082F02AtanIndex]
theorem q11EdgeS005G014082F02AtanRatio_exact : (q11EdgeS005G014082F02AtanReduced - (q11EdgeS005G014082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS005G014082F02AtanReduced * ((q11EdgeS005G014082F02AtanIndex : Rat) / 4)) = q11EdgeS005G014082F02AtanRatio := by
  have hBridge1 : q11EdgeS005G014082F02AtanReduced = N3.frac (247518587368750000000) (734699378458322571749) := by simp only [q11EdgeS005G014082F02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G014082F02AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G014082F02AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G014082F02AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G014082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (734699378458322571749 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2938797513833290286996 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((247518587368750000000 : Int) * 4 - (1 : Int) * 734699378458322571749) * (2938797513833290286996 : Int) = (255374971016677428251 : Int) * 734699378458322571749 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G014082F02AtanReduced - ((q11EdgeS005G014082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (255374971016677428251) (2938797513833290286996) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (734699378458322571749 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (734699378458322571749 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (247518587368750000000 : Int) * (1 : Int) * (734699378458322571749 : Int) = (61879646842187500000 : Int) * 734699378458322571749 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G014082F02AtanReduced * ((q11EdgeS005G014082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (61879646842187500000) (734699378458322571749) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (734699378458322571749 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (734699378458322571749 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 734699378458322571749 + (61879646842187500000 : Int) * 1) * (734699378458322571749 : Int) = (796579025300510071749 : Int) * 1 * 734699378458322571749 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G014082F02AtanReduced * ((q11EdgeS005G014082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (796579025300510071749) (734699378458322571749) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2938797513833290286996 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (734699378458322571749 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (3186316101202040286996 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (796579025300510071749 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (255374971016677428251 : Int) * 734699378458322571749 * (3186316101202040286996 : Int) = (255374971016677428251 : Int) * 2938797513833290286996 * (796579025300510071749 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G014082F02AtanReduced - ((q11EdgeS005G014082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G014082F02AtanReduced * ((q11EdgeS005G014082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (255374971016677428251) (3186316101202040286996) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G014082F02AtanRatio = N3.frac (255374971016677428251) (3186316101202040286996) := by simp only [q11EdgeS005G014082F02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (3186316101202040286996 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (3186316101202040286996 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (255374971016677428251 : Int) * 3186316101202040286996 = (255374971016677428251 : Int) * 3186316101202040286996 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G014082F02AtanReduced - ((q11EdgeS005G014082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G014082F02AtanReduced * ((q11EdgeS005G014082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G014082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G014082F02AtanDown_exact : rdn q11EdgeS005G014082F02AtanRatio = q11EdgeS005G014082F02AtanDown := by
  have hBridge1 : q11EdgeS005G014082F02AtanRatio = N3.frac (255374971016677428251) (3186316101202040286996) := by simp only [q11EdgeS005G014082F02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (3186316101202040286996 : Nat) := by decide +kernel
  have hInt3 : (88123005112 : Int) * 3186316101202040286996 ≤ (255374971016677428251 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (255374971016677428251 : Int) * 1099511627776 < ((88123005112 : Int)+1) * 3186316101202040286996 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G014082F02AtanRatio) = N3.frac (88123005112) 1099511627776 := root129_rdn_cert (88123005112 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G014082F02AtanDown = N3.frac (11015375639) (137438953472) := by simp only [q11EdgeS005G014082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (88123005112 : Int) * 137438953472 = (11015375639 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G014082F02AtanRatio) = q11EdgeS005G014082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G014082F02AtanUp_exact : rup q11EdgeS005G014082F02AtanRatio = q11EdgeS005G014082F02AtanUp := by
  have hBridge1 : q11EdgeS005G014082F02AtanRatio = N3.frac (255374971016677428251) (3186316101202040286996) := by simp only [q11EdgeS005G014082F02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (3186316101202040286996 : Nat) := by decide +kernel
  have hInt3 : ((88123005113 : Int)-1) * 3186316101202040286996 < (255374971016677428251 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (255374971016677428251 : Int) * 1099511627776 ≤ (88123005113 : Int) * 3186316101202040286996 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G014082F02AtanRatio) = N3.frac (88123005113) 1099511627776 := root129_rup_cert (88123005113 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G014082F02AtanUp = N3.frac (88123005113) (1099511627776) := by simp only [q11EdgeS005G014082F02AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (88123005113 : Int) * 1099511627776 = (88123005113 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G014082F02AtanRatio) = q11EdgeS005G014082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G014082F02AtanH0 : Rat := ((8315230656350642168923285672449882388021931585973615595506622192583716945727112417140125821362591276945220787210837 : Rat) / (3465 * 2 ^ 370))
def q11EdgeS005G014082F02AtanH1 : Rat := ((146484372854180802444371069637223262091275121102896011509066079562580935338397037935494087163 : Rat) / (3465 * 2 ^ 296))
def q11EdgeS005G014082F02AtanH2 : Rat := ((4649486233039598569189021568411793096300198420673071770667369540036277 : Rat) / (3465 * 2 ^ 222))
def q11EdgeS005G014082F02AtanH3 : Rat := ((35148822446219890850955338137578416402723098399 : Rat) / (693 * 2 ^ 148))
def q11EdgeS005G014082F02AtanH4 : Rat := ((206692078742049917477735 : Rat) / (99 * 2 ^ 74))
def q11EdgeS005G014082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G014082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G014082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G014082F02AtanP1 : Rat := ((121338500468274658321 : Rat) / (1 * 2 ^ 74))
def q11EdgeS005G014082F02AtanP2 : Rat := ((14723031695889489476646472625649294539041 : Rat) / (1 * 2 ^ 148))
def q11EdgeS005G014082F02AtanP3 : Rat := ((1786470588326109455703971883539099003111229519544115470010161 : Rat) / (1 * 2 ^ 222))
def q11EdgeS005G014082F02AtanP4 : Rat := ((216767662318166536539861149083833682675874312983306374180557583903678464673199681 : Rat) / (1 * 2 ^ 296))
def q11EdgeS005G014082F02AtanP5 : Rat := ((26302263095699653301023283727488194489381235265761101385705992940758468349509361912906949546081195601 : Rat) / (1 * 2 ^ 370))
def q11EdgeS005G014082F02AtanP6 : Rat := ((3191477162954235646274016586542664234204758565370746407272682005846334889522651471423049155254405910989496414581443245921 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS005G014082F02AtanH6_exact : hsum (-q11EdgeS005G014082F02AtanDown ^ 2) 6 0 = q11EdgeS005G014082F02AtanH6 := by
  have hBridge1 : q11EdgeS005G014082F02AtanDown = N3.frac (11015375639) (137438953472) := by simp only [q11EdgeS005G014082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11015375639 : Int) * (11015375639 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (121338500468274658321 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G014082F02AtanDown * q11EdgeS005G014082F02AtanDown) = N3.frac (121338500468274658321) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082F02AtanDown ^ 2) = (q11EdgeS005G014082F02AtanDown * q11EdgeS005G014082F02AtanDown) := pow_two q11EdgeS005G014082F02AtanDown
  have hBridge8 : (q11EdgeS005G014082F02AtanDown ^ 2) = N3.frac (121338500468274658321) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G014082F02AtanDown ^ 2)) = N3.frac (-121338500468274658321) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (121338500468274658321) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G014082F02AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G014082F02AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G014082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G014082F02AtanH5_exact : hsum (-q11EdgeS005G014082F02AtanDown ^ 2) 5 1 = q11EdgeS005G014082F02AtanH5 := by
  have hBridge1 : q11EdgeS005G014082F02AtanDown = N3.frac (11015375639) (137438953472) := by simp only [q11EdgeS005G014082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11015375639 : Int) * (11015375639 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (121338500468274658321 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G014082F02AtanDown * q11EdgeS005G014082F02AtanDown) = N3.frac (121338500468274658321) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082F02AtanDown ^ 2) = (q11EdgeS005G014082F02AtanDown * q11EdgeS005G014082F02AtanDown) := pow_two q11EdgeS005G014082F02AtanDown
  have hBridge8 : (q11EdgeS005G014082F02AtanDown ^ 2) = N3.frac (121338500468274658321) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G014082F02AtanDown ^ 2)) = N3.frac (-121338500468274658321) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (121338500468274658321) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G014082F02AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G014082F02AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G014082F02AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G014082F02AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-121338500468274658321 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G014082F02AtanDown ^ 2)) * q11EdgeS005G014082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G014082F02AtanDown ^ 2)) * q11EdgeS005G014082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G014082F02AtanDown ^ 2)) * q11EdgeS005G014082F02AtanH6)) = q11EdgeS005G014082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G014082F02AtanDown ^ 2) 5 0 q11EdgeS005G014082F02AtanH6 q11EdgeS005G014082F02AtanH5 q11EdgeS005G014082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_d1d948391097b3c8 : q11EdgeS005G014082F02AtanH4 = N3.frac (206692078742049917477735) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS005G014082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082F02AtanH4_exact : hsum (-q11EdgeS005G014082F02AtanDown ^ 2) 4 2 = q11EdgeS005G014082F02AtanH4 := by
  have hBridge1 : q11EdgeS005G014082F02AtanDown = N3.frac (11015375639) (137438953472) := by simp only [q11EdgeS005G014082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11015375639 : Int) * (11015375639 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (121338500468274658321 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G014082F02AtanDown * q11EdgeS005G014082F02AtanDown) = N3.frac (121338500468274658321) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082F02AtanDown ^ 2) = (q11EdgeS005G014082F02AtanDown * q11EdgeS005G014082F02AtanDown) := pow_two q11EdgeS005G014082F02AtanDown
  have hBridge8 : (q11EdgeS005G014082F02AtanDown ^ 2) = N3.frac (121338500468274658321) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G014082F02AtanDown ^ 2)) = N3.frac (-121338500468274658321) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (121338500468274658321) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G014082F02AtanH4 = N3.frac (206692078742049917477735) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_d1d948391097b3c8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G014082F02AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G014082F02AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-121338500468274658321 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-121338500468274658321 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G014082F02AtanDown ^ 2)) * q11EdgeS005G014082F02AtanH5) = N3.frac (-121338500468274658321) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-121338500468274658321 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (206692078742049917477735 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G014082F02AtanDown ^ 2)) * q11EdgeS005G014082F02AtanH5)) = N3.frac (206692078742049917477735) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (206692078742049917477735 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (206692078742049917477735 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G014082F02AtanDown ^ 2)) * q11EdgeS005G014082F02AtanH5)) = q11EdgeS005G014082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G014082F02AtanDown ^ 2) 4 1 q11EdgeS005G014082F02AtanH5 q11EdgeS005G014082F02AtanH4 q11EdgeS005G014082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_a01bebe81b25ecbb : q11EdgeS005G014082F02AtanH3 = N3.frac (35148822446219890850955338137578416402723098399) (((693 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS005G014082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082F02AtanH3_exact : hsum (-q11EdgeS005G014082F02AtanDown ^ 2) 3 3 = q11EdgeS005G014082F02AtanH3 := by
  have hBridge1 : q11EdgeS005G014082F02AtanDown = N3.frac (11015375639) (137438953472) := by simp only [q11EdgeS005G014082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11015375639 : Int) * (11015375639 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (121338500468274658321 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G014082F02AtanDown * q11EdgeS005G014082F02AtanDown) = N3.frac (121338500468274658321) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082F02AtanDown ^ 2) = (q11EdgeS005G014082F02AtanDown * q11EdgeS005G014082F02AtanDown) := pow_two q11EdgeS005G014082F02AtanDown
  have hBridge8 : (q11EdgeS005G014082F02AtanDown ^ 2) = N3.frac (121338500468274658321) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G014082F02AtanDown ^ 2)) = N3.frac (-121338500468274658321) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (121338500468274658321) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G014082F02AtanH3 = N3.frac (35148822446219890850955338137578416402723098399) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_a01bebe81b25ecbb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G014082F02AtanH4 = N3.frac (206692078742049917477735) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_d1d948391097b3c8
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-121338500468274658321 : Int) * (206692078742049917477735 : Int) * (((99 * 2 ^ 148 : Nat) : Int) : Int) = (-25079706893230886462462800899512603249982935 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G014082F02AtanDown ^ 2)) * q11EdgeS005G014082F02AtanH4) = N3.frac (-25079706893230886462462800899512603249982935) (((99 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 148 : Nat) : Int) + (-25079706893230886462462800899512603249982935 : Int) * 7) * (((693 * 2 ^ 148 : Nat) : Int) : Int) = (35148822446219890850955338137578416402723098399 : Int) * 7 * ((99 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G014082F02AtanDown ^ 2)) * q11EdgeS005G014082F02AtanH4)) = N3.frac (35148822446219890850955338137578416402723098399) (((693 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (35148822446219890850955338137578416402723098399 : Int) * ((693 * 2 ^ 148 : Nat) : Int) = (35148822446219890850955338137578416402723098399 : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G014082F02AtanDown ^ 2)) * q11EdgeS005G014082F02AtanH4)) = q11EdgeS005G014082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G014082F02AtanDown ^ 2) 3 2 q11EdgeS005G014082F02AtanH4 q11EdgeS005G014082F02AtanH3 q11EdgeS005G014082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_743e31b3033e33cb : q11EdgeS005G014082F02AtanH2 = N3.frac (4649486233039598569189021568411793096300198420673071770667369540036277) (((3465 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS005G014082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082F02AtanH2_exact : hsum (-q11EdgeS005G014082F02AtanDown ^ 2) 2 4 = q11EdgeS005G014082F02AtanH2 := by
  have hBridge1 : q11EdgeS005G014082F02AtanDown = N3.frac (11015375639) (137438953472) := by simp only [q11EdgeS005G014082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11015375639 : Int) * (11015375639 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (121338500468274658321 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G014082F02AtanDown * q11EdgeS005G014082F02AtanDown) = N3.frac (121338500468274658321) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082F02AtanDown ^ 2) = (q11EdgeS005G014082F02AtanDown * q11EdgeS005G014082F02AtanDown) := pow_two q11EdgeS005G014082F02AtanDown
  have hBridge8 : (q11EdgeS005G014082F02AtanDown ^ 2) = N3.frac (121338500468274658321) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G014082F02AtanDown ^ 2)) = N3.frac (-121338500468274658321) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (121338500468274658321) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G014082F02AtanH2 = N3.frac (4649486233039598569189021568411793096300198420673071770667369540036277) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_743e31b3033e33cb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G014082F02AtanH3 = N3.frac (35148822446219890850955338137578416402723098399) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_a01bebe81b25ecbb
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-121338500468274658321 : Int) * (35148822446219890850955338137578416402723098399 : Int) * (((693 * 2 ^ 222 : Nat) : Int) : Int) = (-4264905408849955047407759082871583581487370106416482336766187128079 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G014082F02AtanDown ^ 2)) * q11EdgeS005G014082F02AtanH3) = N3.frac (-4264905408849955047407759082871583581487370106416482336766187128079) (((693 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 222 : Nat) : Int) + (-4264905408849955047407759082871583581487370106416482336766187128079 : Int) * 5) * (((3465 * 2 ^ 222 : Nat) : Int) : Int) = (4649486233039598569189021568411793096300198420673071770667369540036277 : Int) * 5 * ((693 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G014082F02AtanDown ^ 2)) * q11EdgeS005G014082F02AtanH3)) = N3.frac (4649486233039598569189021568411793096300198420673071770667369540036277) (((3465 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (4649486233039598569189021568411793096300198420673071770667369540036277 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) = (4649486233039598569189021568411793096300198420673071770667369540036277 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G014082F02AtanDown ^ 2)) * q11EdgeS005G014082F02AtanH3)) = q11EdgeS005G014082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G014082F02AtanDown ^ 2) 2 3 q11EdgeS005G014082F02AtanH3 q11EdgeS005G014082F02AtanH2 q11EdgeS005G014082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_f2f8f47d5d11f2c8 : q11EdgeS005G014082F02AtanH1 = N3.frac (146484372854180802444371069637223262091275121102896011509066079562580935338397037935494087163) (((3465 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS005G014082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082F02AtanH1_exact : hsum (-q11EdgeS005G014082F02AtanDown ^ 2) 1 5 = q11EdgeS005G014082F02AtanH1 := by
  have hBridge1 : q11EdgeS005G014082F02AtanDown = N3.frac (11015375639) (137438953472) := by simp only [q11EdgeS005G014082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11015375639 : Int) * (11015375639 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (121338500468274658321 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G014082F02AtanDown * q11EdgeS005G014082F02AtanDown) = N3.frac (121338500468274658321) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082F02AtanDown ^ 2) = (q11EdgeS005G014082F02AtanDown * q11EdgeS005G014082F02AtanDown) := pow_two q11EdgeS005G014082F02AtanDown
  have hBridge8 : (q11EdgeS005G014082F02AtanDown ^ 2) = N3.frac (121338500468274658321) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G014082F02AtanDown ^ 2)) = N3.frac (-121338500468274658321) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (121338500468274658321) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G014082F02AtanH1 = N3.frac (146484372854180802444371069637223262091275121102896011509066079562580935338397037935494087163) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_f2f8f47d5d11f2c8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G014082F02AtanH2 = N3.frac (4649486233039598569189021568411793096300198420673071770667369540036277) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_743e31b3033e33cb
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-121338500468274658321 : Int) * (4649486233039598569189021568411793096300198420673071770667369540036277 : Int) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (-564161687464911908132353494828723909627753564863761583730309125188464738268830542119910917 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G014082F02AtanDown ^ 2)) * q11EdgeS005G014082F02AtanH2) = N3.frac (-564161687464911908132353494828723909627753564863761583730309125188464738268830542119910917) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) + (-564161687464911908132353494828723909627753564863761583730309125188464738268830542119910917 : Int) * 3) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (146484372854180802444371069637223262091275121102896011509066079562580935338397037935494087163 : Int) * 3 * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G014082F02AtanDown ^ 2)) * q11EdgeS005G014082F02AtanH2)) = N3.frac (146484372854180802444371069637223262091275121102896011509066079562580935338397037935494087163) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (146484372854180802444371069637223262091275121102896011509066079562580935338397037935494087163 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) = (146484372854180802444371069637223262091275121102896011509066079562580935338397037935494087163 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G014082F02AtanDown ^ 2)) * q11EdgeS005G014082F02AtanH2)) = q11EdgeS005G014082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G014082F02AtanDown ^ 2) 1 4 q11EdgeS005G014082F02AtanH2 q11EdgeS005G014082F02AtanH1 q11EdgeS005G014082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_a9d34e1a797038ea : q11EdgeS005G014082F02AtanH0 = N3.frac (8315230656350642168923285672449882388021931585973615595506622192583716945727112417140125821362591276945220787210837) (((3465 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS005G014082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082F02AtanH0_exact : hsum (-q11EdgeS005G014082F02AtanDown ^ 2) 0 6 = q11EdgeS005G014082F02AtanH0 := by
  have hBridge1 : q11EdgeS005G014082F02AtanDown = N3.frac (11015375639) (137438953472) := by simp only [q11EdgeS005G014082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11015375639 : Int) * (11015375639 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (121338500468274658321 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G014082F02AtanDown * q11EdgeS005G014082F02AtanDown) = N3.frac (121338500468274658321) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082F02AtanDown ^ 2) = (q11EdgeS005G014082F02AtanDown * q11EdgeS005G014082F02AtanDown) := pow_two q11EdgeS005G014082F02AtanDown
  have hBridge8 : (q11EdgeS005G014082F02AtanDown ^ 2) = N3.frac (121338500468274658321) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G014082F02AtanDown ^ 2)) = N3.frac (-121338500468274658321) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (121338500468274658321) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G014082F02AtanH0 = N3.frac (8315230656350642168923285672449882388021931585973615595506622192583716945727112417140125821362591276945220787210837) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_a9d34e1a797038ea
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G014082F02AtanH1 = N3.frac (146484372854180802444371069637223262091275121102896011509066079562580935338397037935494087163) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_f2f8f47d5d11f2c8
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-121338500468274658321 : Int) * (146484372854180802444371069637223262091275121102896011509066079562580935338397037935494087163 : Int) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (-17774194144161936945053801854171679031370206760928636942159340968005828823536677620032416746309644404569617233323 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G014082F02AtanDown ^ 2)) * q11EdgeS005G014082F02AtanH1) = N3.frac (-17774194144161936945053801854171679031370206760928636942159340968005828823536677620032416746309644404569617233323) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) + (-17774194144161936945053801854171679031370206760928636942159340968005828823536677620032416746309644404569617233323 : Int) * 1) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (8315230656350642168923285672449882388021931585973615595506622192583716945727112417140125821362591276945220787210837 : Int) * 1 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G014082F02AtanDown ^ 2)) * q11EdgeS005G014082F02AtanH1)) = N3.frac (8315230656350642168923285672449882388021931585973615595506622192583716945727112417140125821362591276945220787210837) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8315230656350642168923285672449882388021931585973615595506622192583716945727112417140125821362591276945220787210837 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) = (8315230656350642168923285672449882388021931585973615595506622192583716945727112417140125821362591276945220787210837 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G014082F02AtanDown ^ 2)) * q11EdgeS005G014082F02AtanH1)) = q11EdgeS005G014082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G014082F02AtanDown ^ 2) 0 5 q11EdgeS005G014082F02AtanH1 q11EdgeS005G014082F02AtanH0 q11EdgeS005G014082F02AtanH1_exact hBridge33
theorem q11EdgeS005G014082F02AtanP0_exact : (q11EdgeS005G014082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G014082F02AtanP0 := by
  have hBridge1 : q11EdgeS005G014082F02AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G014082F02AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G014082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_4efe2fb68416313b : q11EdgeS005G014082F02AtanP1 = N3.frac (121338500468274658321) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS005G014082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082F02AtanP1_exact : (q11EdgeS005G014082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G014082F02AtanP1 := by
  have hBridge1 : q11EdgeS005G014082F02AtanP1 = N3.frac (121338500468274658321) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_4efe2fb68416313b
  have hBridge2 : q11EdgeS005G014082F02AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G014082F02AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G014082F02AtanDown = N3.frac (11015375639) (137438953472) := by simp only [q11EdgeS005G014082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11015375639 : Int) * (11015375639 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (121338500468274658321 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G014082F02AtanDown * q11EdgeS005G014082F02AtanDown) = N3.frac (121338500468274658321) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G014082F02AtanDown ^ 2) = (q11EdgeS005G014082F02AtanDown * q11EdgeS005G014082F02AtanDown) := pow_two q11EdgeS005G014082F02AtanDown
  have hBridge10 : (q11EdgeS005G014082F02AtanDown ^ 2) = N3.frac (121338500468274658321) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (121338500468274658321 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (121338500468274658321 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G014082F02AtanP0 * (q11EdgeS005G014082F02AtanDown ^ 2)) = N3.frac (121338500468274658321) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (121338500468274658321 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (121338500468274658321 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G014082F02AtanP0 * (q11EdgeS005G014082F02AtanDown ^ 2)) = q11EdgeS005G014082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G014082F02AtanDown ^ 2) 0 q11EdgeS005G014082F02AtanP0 q11EdgeS005G014082F02AtanP1 q11EdgeS005G014082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_b2ea4a3e9473e66e : q11EdgeS005G014082F02AtanP2 = N3.frac (14723031695889489476646472625649294539041) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS005G014082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082F02AtanP2_exact : (q11EdgeS005G014082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G014082F02AtanP2 := by
  have hBridge1 : q11EdgeS005G014082F02AtanP2 = N3.frac (14723031695889489476646472625649294539041) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_b2ea4a3e9473e66e
  have hBridge2 : q11EdgeS005G014082F02AtanP1 = N3.frac (121338500468274658321) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_4efe2fb68416313b
  have hBridge3 : q11EdgeS005G014082F02AtanDown = N3.frac (11015375639) (137438953472) := by simp only [q11EdgeS005G014082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11015375639 : Int) * (11015375639 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (121338500468274658321 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G014082F02AtanDown * q11EdgeS005G014082F02AtanDown) = N3.frac (121338500468274658321) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G014082F02AtanDown ^ 2) = (q11EdgeS005G014082F02AtanDown * q11EdgeS005G014082F02AtanDown) := pow_two q11EdgeS005G014082F02AtanDown
  have hBridge10 : (q11EdgeS005G014082F02AtanDown ^ 2) = N3.frac (121338500468274658321) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (121338500468274658321 : Int) * (121338500468274658321 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (14723031695889489476646472625649294539041 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G014082F02AtanP1 * (q11EdgeS005G014082F02AtanDown ^ 2)) = N3.frac (14723031695889489476646472625649294539041) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14723031695889489476646472625649294539041 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (14723031695889489476646472625649294539041 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G014082F02AtanP1 * (q11EdgeS005G014082F02AtanDown ^ 2)) = q11EdgeS005G014082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G014082F02AtanDown ^ 2) 1 q11EdgeS005G014082F02AtanP1 q11EdgeS005G014082F02AtanP2 q11EdgeS005G014082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_bc99207148928b4e : q11EdgeS005G014082F02AtanP3 = N3.frac (1786470588326109455703971883539099003111229519544115470010161) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS005G014082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082F02AtanP3_exact : (q11EdgeS005G014082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G014082F02AtanP3 := by
  have hBridge1 : q11EdgeS005G014082F02AtanP3 = N3.frac (1786470588326109455703971883539099003111229519544115470010161) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_bc99207148928b4e
  have hBridge2 : q11EdgeS005G014082F02AtanP2 = N3.frac (14723031695889489476646472625649294539041) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_b2ea4a3e9473e66e
  have hBridge3 : q11EdgeS005G014082F02AtanDown = N3.frac (11015375639) (137438953472) := by simp only [q11EdgeS005G014082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11015375639 : Int) * (11015375639 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (121338500468274658321 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G014082F02AtanDown * q11EdgeS005G014082F02AtanDown) = N3.frac (121338500468274658321) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G014082F02AtanDown ^ 2) = (q11EdgeS005G014082F02AtanDown * q11EdgeS005G014082F02AtanDown) := pow_two q11EdgeS005G014082F02AtanDown
  have hBridge10 : (q11EdgeS005G014082F02AtanDown ^ 2) = N3.frac (121338500468274658321) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (14723031695889489476646472625649294539041 : Int) * (121338500468274658321 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (1786470588326109455703971883539099003111229519544115470010161 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G014082F02AtanP2 * (q11EdgeS005G014082F02AtanDown ^ 2)) = N3.frac (1786470588326109455703971883539099003111229519544115470010161) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1786470588326109455703971883539099003111229519544115470010161 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (1786470588326109455703971883539099003111229519544115470010161 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G014082F02AtanP2 * (q11EdgeS005G014082F02AtanDown ^ 2)) = q11EdgeS005G014082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G014082F02AtanDown ^ 2) 2 q11EdgeS005G014082F02AtanP2 q11EdgeS005G014082F02AtanP3 q11EdgeS005G014082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_29b39071bc6a93b3 : q11EdgeS005G014082F02AtanP4 = N3.frac (216767662318166536539861149083833682675874312983306374180557583903678464673199681) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS005G014082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082F02AtanP4_exact : (q11EdgeS005G014082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G014082F02AtanP4 := by
  have hBridge1 : q11EdgeS005G014082F02AtanP4 = N3.frac (216767662318166536539861149083833682675874312983306374180557583903678464673199681) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_29b39071bc6a93b3
  have hBridge2 : q11EdgeS005G014082F02AtanP3 = N3.frac (1786470588326109455703971883539099003111229519544115470010161) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_bc99207148928b4e
  have hBridge3 : q11EdgeS005G014082F02AtanDown = N3.frac (11015375639) (137438953472) := by simp only [q11EdgeS005G014082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11015375639 : Int) * (11015375639 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (121338500468274658321 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G014082F02AtanDown * q11EdgeS005G014082F02AtanDown) = N3.frac (121338500468274658321) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G014082F02AtanDown ^ 2) = (q11EdgeS005G014082F02AtanDown * q11EdgeS005G014082F02AtanDown) := pow_two q11EdgeS005G014082F02AtanDown
  have hBridge10 : (q11EdgeS005G014082F02AtanDown ^ 2) = N3.frac (121338500468274658321) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1786470588326109455703971883539099003111229519544115470010161 : Int) * (121338500468274658321 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (216767662318166536539861149083833682675874312983306374180557583903678464673199681 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G014082F02AtanP3 * (q11EdgeS005G014082F02AtanDown ^ 2)) = N3.frac (216767662318166536539861149083833682675874312983306374180557583903678464673199681) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (216767662318166536539861149083833682675874312983306374180557583903678464673199681 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (216767662318166536539861149083833682675874312983306374180557583903678464673199681 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G014082F02AtanP3 * (q11EdgeS005G014082F02AtanDown ^ 2)) = q11EdgeS005G014082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G014082F02AtanDown ^ 2) 3 q11EdgeS005G014082F02AtanP3 q11EdgeS005G014082F02AtanP4 q11EdgeS005G014082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_b7804efda5bd1f98 : q11EdgeS005G014082F02AtanP5 = N3.frac (26302263095699653301023283727488194489381235265761101385705992940758468349509361912906949546081195601) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS005G014082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082F02AtanP5_exact : (q11EdgeS005G014082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G014082F02AtanP5 := by
  have hBridge1 : q11EdgeS005G014082F02AtanP5 = N3.frac (26302263095699653301023283727488194489381235265761101385705992940758468349509361912906949546081195601) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_b7804efda5bd1f98
  have hBridge2 : q11EdgeS005G014082F02AtanP4 = N3.frac (216767662318166536539861149083833682675874312983306374180557583903678464673199681) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_29b39071bc6a93b3
  have hBridge3 : q11EdgeS005G014082F02AtanDown = N3.frac (11015375639) (137438953472) := by simp only [q11EdgeS005G014082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11015375639 : Int) * (11015375639 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (121338500468274658321 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G014082F02AtanDown * q11EdgeS005G014082F02AtanDown) = N3.frac (121338500468274658321) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G014082F02AtanDown ^ 2) = (q11EdgeS005G014082F02AtanDown * q11EdgeS005G014082F02AtanDown) := pow_two q11EdgeS005G014082F02AtanDown
  have hBridge10 : (q11EdgeS005G014082F02AtanDown ^ 2) = N3.frac (121338500468274658321) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (216767662318166536539861149083833682675874312983306374180557583903678464673199681 : Int) * (121338500468274658321 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (26302263095699653301023283727488194489381235265761101385705992940758468349509361912906949546081195601 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G014082F02AtanP4 * (q11EdgeS005G014082F02AtanDown ^ 2)) = N3.frac (26302263095699653301023283727488194489381235265761101385705992940758468349509361912906949546081195601) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (26302263095699653301023283727488194489381235265761101385705992940758468349509361912906949546081195601 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (26302263095699653301023283727488194489381235265761101385705992940758468349509361912906949546081195601 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G014082F02AtanP4 * (q11EdgeS005G014082F02AtanDown ^ 2)) = q11EdgeS005G014082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G014082F02AtanDown ^ 2) 4 q11EdgeS005G014082F02AtanP4 q11EdgeS005G014082F02AtanP5 q11EdgeS005G014082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_fa1a401a71ee8138 : q11EdgeS005G014082F02AtanP6 = N3.frac (3191477162954235646274016586542664234204758565370746407272682005846334889522651471423049155254405910989496414581443245921) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS005G014082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082F02AtanP6_exact : (q11EdgeS005G014082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G014082F02AtanP6 := by
  have hBridge1 : q11EdgeS005G014082F02AtanP6 = N3.frac (3191477162954235646274016586542664234204758565370746407272682005846334889522651471423049155254405910989496414581443245921) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_fa1a401a71ee8138
  have hBridge2 : q11EdgeS005G014082F02AtanP5 = N3.frac (26302263095699653301023283727488194489381235265761101385705992940758468349509361912906949546081195601) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_b7804efda5bd1f98
  have hBridge3 : q11EdgeS005G014082F02AtanDown = N3.frac (11015375639) (137438953472) := by simp only [q11EdgeS005G014082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11015375639 : Int) * (11015375639 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (121338500468274658321 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G014082F02AtanDown * q11EdgeS005G014082F02AtanDown) = N3.frac (121338500468274658321) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G014082F02AtanDown ^ 2) = (q11EdgeS005G014082F02AtanDown * q11EdgeS005G014082F02AtanDown) := pow_two q11EdgeS005G014082F02AtanDown
  have hBridge10 : (q11EdgeS005G014082F02AtanDown ^ 2) = N3.frac (121338500468274658321) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (26302263095699653301023283727488194489381235265761101385705992940758468349509361912906949546081195601 : Int) * (121338500468274658321 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (3191477162954235646274016586542664234204758565370746407272682005846334889522651471423049155254405910989496414581443245921 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G014082F02AtanP5 * (q11EdgeS005G014082F02AtanDown ^ 2)) = N3.frac (3191477162954235646274016586542664234204758565370746407272682005846334889522651471423049155254405910989496414581443245921) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3191477162954235646274016586542664234204758565370746407272682005846334889522651471423049155254405910989496414581443245921 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (3191477162954235646274016586542664234204758565370746407272682005846334889522651471423049155254405910989496414581443245921 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G014082F02AtanP5 * (q11EdgeS005G014082F02AtanDown ^ 2)) = q11EdgeS005G014082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G014082F02AtanDown ^ 2) 5 q11EdgeS005G014082F02AtanP5 q11EdgeS005G014082F02AtanP6 q11EdgeS005G014082F02AtanP5_exact hBridge19
def q11EdgeS005G014082F02AtanSeries : QI := ⟨((22492443790198017375264180671069643366606417674323461353222044976515533060269920813400271286797040387426008929149081764798046486292749568142940917521 : Rat) / (45045 * 2 ^ 481)), ((22492443790454045769879532233105674901776597657138230632847656177596029143454929692701697131823327809388905260328269760291498746266673759124149154031 : Rat) / (45045 * 2 ^ 481))⟩
def q11EdgeS005G014082F02AtanShifted : QI := ⟨((8715613664026084349719851206971813052662555094493102651561701908392476799337706714873311632462046881590758779857796357716805274435331444932136389288002274350225473 : Rat) / (4295825958251953125 * 2 ^ 481)), ((8715613664050501120195031662735817475367300975733842663215162755715500651223198255809469366849142599154022967177472564196548266495361355620013095675321282533369791 : Rat) / (4295825958251953125 * 2 ^ 481))⟩
def q11EdgeS005G014082F02AtanPositive : QI := ⟨((33414678355342475478948278183132314006852300507081074732025068528022269983728798747942508437827805966251226326508471092423070321114754173270849550507428429170366529 : Rat) / (4295825958251953125 * 2 ^ 481)), ((33414678355366892249557563523472146857885163803956001656446364614122782186950245646665154581233548250547201531830175760207377220905233532857352063764705877000824767 : Rat) / (4295825958251953125 * 2 ^ 481))⟩
def q11EdgeS005G014082F02AtanValue : QI := ⟨((684908448829 : Rat) / 549755813888), ((342454224415 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_483e8ecf8127b347 : q11EdgeS005G014082F02AtanSeries.lo = N3.frac (22492443790198017375264180671069643366606417674323461353222044976515533060269920813400271286797040387426008929149081764798046486292749568142940917521) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G014082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4eb303d137032392 : q11EdgeS005G014082F02AtanSeries.hi = N3.frac (22492443790454045769879532233105674901776597657138230632847656177596029143454929692701697131823327809388905260328269760291498746266673759124149154031) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G014082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082F02AtanSeries_exact : atser q11EdgeS005G014082F02AtanRatio = q11EdgeS005G014082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G014082F02AtanRatio q11EdgeS005G014082F02AtanDown q11EdgeS005G014082F02AtanUp q11EdgeS005G014082F02AtanH0 q11EdgeS005G014082F02AtanP6 q11EdgeS005G014082F02AtanSeries
    q11EdgeS005G014082F02AtanDown_exact q11EdgeS005G014082F02AtanUp_exact q11EdgeS005G014082F02AtanH0_exact q11EdgeS005G014082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G014082F02AtanDown = N3.frac (11015375639) (137438953472) := by simp only [q11EdgeS005G014082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G014082F02AtanUp = N3.frac (88123005113) (1099511627776) := by simp only [q11EdgeS005G014082F02AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G014082F02AtanH0 = N3.frac (8315230656350642168923285672449882388021931585973615595506622192583716945727112417140125821362591276945220787210837) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_a9d34e1a797038ea
  have hBridge7 : q11EdgeS005G014082F02AtanP6 = N3.frac (3191477162954235646274016586542664234204758565370746407272682005846334889522651471423049155254405910989496414581443245921) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_fa1a401a71ee8138
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (137438953472 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 137438953472 ≤ (11015375639 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G014082F02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (11015375639 : Int) * (8315230656350642168923285672449882388021931585973615595506622192583716945727112417140125821362591276945220787210837 : Int) * (((3465 * 2 ^ 407 : Nat) : Int) : Int) = (91595389204630844389563683856142167905431930589858399327494123963363442112033919261579748022032353737976287396918656646599843 : Int) * 137438953472 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G014082F02AtanDown * q11EdgeS005G014082F02AtanH0) = N3.frac (91595389204630844389563683856142167905431930589858399327494123963363442112033919261579748022032353737976287396918656646599843) (((3465 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (11015375639 : Int) * (3191477162954235646274016586542664234204758565370746407272682005846334889522651471423049155254405910989496414581443245921 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (35155319793230920609832223426083998839615688038861508977918273797393372919483571357000960327888911719331301190058274312579269518519 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G014082F02AtanDown * q11EdgeS005G014082F02AtanP6) = N3.frac (35155319793230920609832223426083998839615688038861508977918273797393372919483571357000960327888911719331301190058274312579269518519) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (35155319793230920609832223426083998839615688038861508977918273797393372919483571357000960327888911719331301190058274312579269518519 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (35155319793230920609832223426083998839615688038861508977918273797393372919483571357000960327888911719331301190058274312579269518519 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G014082F02AtanDown * q11EdgeS005G014082F02AtanP6) / (13 : Rat)) = N3.frac (35155319793230920609832223426083998839615688038861508977918273797393372919483571357000960327888911719331301190058274312579269518519) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((91595389204630844389563683856142167905431930589858399327494123963363442112033919261579748022032353737976287396918656646599843 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (35155319793230920609832223426083998839615688038861508977918273797393372919483571357000960327888911719331301190058274312579269518519 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (22492443790198017375264180671069643366606417674323461353222044976515533060269920813400271286797040387426008929149081764798046486292749568142940917521 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G014082F02AtanDown * q11EdgeS005G014082F02AtanH0) - ((q11EdgeS005G014082F02AtanDown * q11EdgeS005G014082F02AtanP6) / (13 : Rat))) = N3.frac (22492443790198017375264180671069643366606417674323461353222044976515533060269920813400271286797040387426008929149081764798046486292749568142940917521) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((91595389204630844389563683856142167905431930589858399327494123963363442112033919261579748022032353737976287396918656646599843 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (35155319793230920609832223426083998839615688038861508977918273797393372919483571357000960327888911719331301190058274312579269518519 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (22492443790198261001630347761349469503914760436435419889940154286772750033907336749474603307946544404081081199307296730715293590133735742480704254191 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G014082F02AtanDown * q11EdgeS005G014082F02AtanH0) + ((q11EdgeS005G014082F02AtanDown * q11EdgeS005G014082F02AtanP6) / (13 : Rat))) = N3.frac (22492443790198261001630347761349469503914760436435419889940154286772750033907336749474603307946544404081081199307296730715293590133735742480704254191) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((88123005113 : Int) * 137438953472 - (11015375639 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := by decide +kernel
  have hBridge43 : (q11EdgeS005G014082F02AtanUp - q11EdgeS005G014082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((22492443790198261001630347761349469503914760436435419889940154286772750033907336749474603307946544404081081199307296730715293590133735742480704254191 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 481 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (22492443790454045769879532233105674901776597657138230632847656177596029143454929692701697131823327809388905260328269760291498746266673759124149154031 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G014082F02AtanDown * q11EdgeS005G014082F02AtanH0) + ((q11EdgeS005G014082F02AtanDown * q11EdgeS005G014082F02AtanP6) / (13 : Rat))) + (q11EdgeS005G014082F02AtanUp - q11EdgeS005G014082F02AtanDown)) = N3.frac (22492443790454045769879532233105674901776597657138230632847656177596029143454929692701697131823327809388905260328269760291498746266673759124149154031) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G014082F02AtanSeries.lo = N3.frac (22492443790198017375264180671069643366606417674323461353222044976515533060269920813400271286797040387426008929149081764798046486292749568142940917521) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_483e8ecf8127b347
  have hBridge52 : q11EdgeS005G014082F02AtanSeries.hi = N3.frac (22492443790454045769879532233105674901776597657138230632847656177596029143454929692701697131823327809388905260328269760291498746266673759124149154031) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_4eb303d137032392
  have hInt53 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (22492443790198017375264180671069643366606417674323461353222044976515533060269920813400271286797040387426008929149081764798046486292749568142940917521 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (22492443790198017375264180671069643366606417674323461353222044976515533060269920813400271286797040387426008929149081764798046486292749568142940917521 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G014082F02AtanDown * q11EdgeS005G014082F02AtanH0) - ((q11EdgeS005G014082F02AtanDown * q11EdgeS005G014082F02AtanP6) / (13 : Rat))) = q11EdgeS005G014082F02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (22492443790454045769879532233105674901776597657138230632847656177596029143454929692701697131823327809388905260328269760291498746266673759124149154031 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (22492443790454045769879532233105674901776597657138230632847656177596029143454929692701697131823327809388905260328269760291498746266673759124149154031 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G014082F02AtanDown * q11EdgeS005G014082F02AtanH0) + ((q11EdgeS005G014082F02AtanDown * q11EdgeS005G014082F02AtanP6) / (13 : Rat))) + (q11EdgeS005G014082F02AtanUp - q11EdgeS005G014082F02AtanDown)) = q11EdgeS005G014082F02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_1063d3c8d6a9d7b3 : q11EdgeS005G014082F02AtanShifted.lo = N3.frac (8715613664026084349719851206971813052662555094493102651561701908392476799337706714873311632462046881590758779857796357716805274435331444932136389288002274350225473) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G014082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e50137cab5d9043c : q11EdgeS005G014082F02AtanShifted.hi = N3.frac (8715613664050501120195031662735817475367300975733842663215162755715500651223198255809469366849142599154022967177472564196548266495361355620013095675321282533369791) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G014082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082F02AtanShifted_exact : atanS q11EdgeS005G014082F02AtanReduced = q11EdgeS005G014082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G014082F02AtanReduced q11EdgeS005G014082F02AtanRatio q11EdgeS005G014082F02AtanIndex q11EdgeS005G014082F02AtanSeries q11EdgeS005G014082F02AtanShifted
    q11EdgeS005G014082F02AtanIndex_exact q11EdgeS005G014082F02AtanRatio_exact q11EdgeS005G014082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G014082F02AtanSeries.lo = N3.frac (22492443790198017375264180671069643366606417674323461353222044976515533060269920813400271286797040387426008929149081764798046486292749568142940917521) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_483e8ecf8127b347
  have hBridge9 : q11EdgeS005G014082F02AtanSeries.hi = N3.frac (22492443790454045769879532233105674901776597657138230632847656177596029143454929692701697131823327809388905260328269760291498746266673759124149154031) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_4eb303d137032392
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (22492443790198017375264180671069643366606417674323461353222044976515533060269920813400271286797040387426008929149081764798046486292749568142940917521 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) = (8715613664026084349719851206971813052662555094493102651561701908392476799337706714873311632462046881590758779857796357716805274435331444932136389288002274350225473 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G014082F02AtanSeries.lo) = N3.frac (8715613664026084349719851206971813052662555094493102651561701908392476799337706714873311632462046881590758779857796357716805274435331444932136389288002274350225473) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (22492443790454045769879532233105674901776597657138230632847656177596029143454929692701697131823327809388905260328269760291498746266673759124149154031 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) = (8715613664050501120195031662735817475367300975733842663215162755715500651223198255809469366849142599154022967177472564196548266495361355620013095675321282533369791 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G014082F02AtanSeries.hi) = N3.frac (8715613664050501120195031662735817475367300975733842663215162755715500651223198255809469366849142599154022967177472564196548266495361355620013095675321282533369791) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G014082F02AtanShifted.lo = N3.frac (8715613664026084349719851206971813052662555094493102651561701908392476799337706714873311632462046881590758779857796357716805274435331444932136389288002274350225473) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_1063d3c8d6a9d7b3
  have hBridge21 : q11EdgeS005G014082F02AtanShifted.hi = N3.frac (8715613664050501120195031662735817475367300975733842663215162755715500651223198255809469366849142599154022967177472564196548266495361355620013095675321282533369791) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_e50137cab5d9043c
  have hInt22 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (8715613664026084349719851206971813052662555094493102651561701908392476799337706714873311632462046881590758779857796357716805274435331444932136389288002274350225473 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (8715613664026084349719851206971813052662555094493102651561701908392476799337706714873311632462046881590758779857796357716805274435331444932136389288002274350225473 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G014082F02AtanSeries.lo) = q11EdgeS005G014082F02AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (8715613664050501120195031662735817475367300975733842663215162755715500651223198255809469366849142599154022967177472564196548266495361355620013095675321282533369791 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (8715613664050501120195031662735817475367300975733842663215162755715500651223198255809469366849142599154022967177472564196548266495361355620013095675321282533369791 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G014082F02AtanSeries.hi) = q11EdgeS005G014082F02AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G014082F02AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_942a38c9751d3f81 : q11EdgeS005G014082F02AtanPositive.lo = N3.frac (33414678355342475478948278183132314006852300507081074732025068528022269983728798747942508437827805966251226326508471092423070321114754173270849550507428429170366529) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G014082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6e1b05f9bfc129e2 : q11EdgeS005G014082F02AtanPositive.hi = N3.frac (33414678355366892249557563523472146857885163803956001656446364614122782186950245646665154581233548250547201531830175760207377220905233532857352063764705877000824767) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G014082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082F02AtanPositive_exact : atanP q11EdgeS005G014082F02AtanMagnitude = q11EdgeS005G014082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G014082F02AtanMagnitude q11EdgeS005G014082F02AtanReduced q11EdgeS005G014082F02AtanShifted q11EdgeS005G014082F02AtanPositive
    q11EdgeS005G014082F02AtanReduced_exact q11EdgeS005G014082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G014082F02AtanMagnitude = N3.frac (734699378458322571749) (247518587368750000000) := by simp only [q11EdgeS005G014082F02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (247518587368750000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 247518587368750000000 < (734699378458322571749 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G014082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G014082F02AtanShifted.lo = N3.frac (8715613664026084349719851206971813052662555094493102651561701908392476799337706714873311632462046881590758779857796357716805274435331444932136389288002274350225473) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_1063d3c8d6a9d7b3
  have hBridge24 : q11EdgeS005G014082F02AtanShifted.hi = N3.frac (8715613664050501120195031662735817475367300975733842663215162755715500651223198255809469366849142599154022967177472564196548266495361355620013095675321282533369791) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_e50137cab5d9043c
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) - (8715613664050501120195031662735817475367300975733842663215162755715500651223198255809469366849142599154022967177472564196548266495361355620013095675321282533369791 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) = (33414678355342475478948278183132314006852300507081074732025068528022269983728798747942508437827805966251226326508471092423070321114754173270849550507428429170366529 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G014082F02AtanShifted.hi) = N3.frac (33414678355342475478948278183132314006852300507081074732025068528022269983728798747942508437827805966251226326508471092423070321114754173270849550507428429170366529) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) - (8715613664026084349719851206971813052662555094493102651561701908392476799337706714873311632462046881590758779857796357716805274435331444932136389288002274350225473 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) = (33414678355366892249557563523472146857885163803956001656446364614122782186950245646665154581233548250547201531830175760207377220905233532857352063764705877000824767 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G014082F02AtanShifted.lo) = N3.frac (33414678355366892249557563523472146857885163803956001656446364614122782186950245646665154581233548250547201531830175760207377220905233532857352063764705877000824767) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G014082F02AtanPositive.lo = N3.frac (33414678355342475478948278183132314006852300507081074732025068528022269983728798747942508437827805966251226326508471092423070321114754173270849550507428429170366529) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_942a38c9751d3f81
  have hBridge46 : q11EdgeS005G014082F02AtanPositive.hi = N3.frac (33414678355366892249557563523472146857885163803956001656446364614122782186950245646665154581233548250547201531830175760207377220905233532857352063764705877000824767) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_6e1b05f9bfc129e2
  have hInt47 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (33414678355342475478948278183132314006852300507081074732025068528022269983728798747942508437827805966251226326508471092423070321114754173270849550507428429170366529 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (33414678355342475478948278183132314006852300507081074732025068528022269983728798747942508437827805966251226326508471092423070321114754173270849550507428429170366529 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G014082F02AtanShifted.hi) = q11EdgeS005G014082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (33414678355366892249557563523472146857885163803956001656446364614122782186950245646665154581233548250547201531830175760207377220905233532857352063764705877000824767 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (33414678355366892249557563523472146857885163803956001656446364614122782186950245646665154581233548250547201531830175760207377220905233532857352063764705877000824767 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G014082F02AtanShifted.lo) = q11EdgeS005G014082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G014082F02AtanValue_exact : atanI q11EdgeS005G014082F02AtanArgument = q11EdgeS005G014082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G014082F02AtanArgument q11EdgeS005G014082F02AtanMagnitude q11EdgeS005G014082F02AtanPositive q11EdgeS005G014082F02AtanValue
    q11EdgeS005G014082F02AtanMagnitude_exact q11EdgeS005G014082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G014082F02AtanArgument = N3.frac (734699378458322571749) (247518587368750000000) := by simp only [q11EdgeS005G014082F02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (247518587368750000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 247518587368750000000 ≤ (734699378458322571749 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G014082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G014082F02AtanPositive.lo = N3.frac (33414678355342475478948278183132314006852300507081074732025068528022269983728798747942508437827805966251226326508471092423070321114754173270849550507428429170366529) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_942a38c9751d3f81
  have hBridge10 : q11EdgeS005G014082F02AtanPositive.hi = N3.frac (33414678355366892249557563523472146857885163803956001656446364614122782186950245646665154581233548250547201531830175760207377220905233532857352063764705877000824767) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_6e1b05f9bfc129e2
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1369816897658 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) ≤ (33414678355342475478948278183132314006852300507081074732025068528022269983728798747942508437827805966251226326508471092423070321114754173270849550507428429170366529 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 4985170271026170531785709471590390417271893762084511549521061408470882324362985865942548500164066031188351020849447619891736527524625961060686936928423523337109504 rfl
  have hInt13 : (33414678355342475478948278183132314006852300507081074732025068528022269983728798747942508437827805966251226326508471092423070321114754173270849550507428429170366529 : Int) * 1099511627776 < ((1369816897658 : Int)+1) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 21835806644139515133837773655246992136295153993413158717670010148826799479366327480599655100241626229724430525240442159833424846467061968402097063071576476662890495 rfl
  have hBridge14 : (rdn q11EdgeS005G014082F02AtanPositive.lo) = N3.frac (1369816897658) 1099511627776 := root129_rdn_cert (1369816897658 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1369816897660 : Int)-1) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) < (33414678355366892249557563523472146857885163803956001656446364614122782186950245646665154581233548250547201531830175760207377220905233532857352063764705877000824767 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 5010716553509004723266001395655454280741682558095427710362010762538391129117348809496772331578633938878886493420144496744649159818346661822049479050480458705928191 rfl
  have hInt17 : (33414678355366892249557563523472146857885163803956001656446364614122782186950245646665154581233548250547201531830175760207377220905233532857352063764705877000824767 : Int) * 1099511627776 ≤ (1369816897660 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 21810260361656680942357481731181928272825365197402242556829060794759290674611964537045431268827058322033895052669745282980512214173341267640734520949519541294071808 rfl
  have hBridge18 : (rup q11EdgeS005G014082F02AtanPositive.hi) = N3.frac (1369816897660) 1099511627776 := root129_rup_cert (1369816897660 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G014082F02AtanValue.lo = N3.frac (684908448829) (549755813888) := by simp only [q11EdgeS005G014082F02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G014082F02AtanValue.hi = N3.frac (342454224415) (274877906944) := by simp only [q11EdgeS005G014082F02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1369816897658 : Int) * 549755813888 = (684908448829 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G014082F02AtanPositive.lo) = q11EdgeS005G014082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1369816897660 : Int) * 274877906944 = (342454224415 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G014082F02AtanPositive.hi) = q11EdgeS005G014082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G014082F02 : EV := ⟨⟨((286107281097 : Rat) / 137438953472), ((2288858249101 : Rat) / 1099511627776)⟩, ⟨((673640234475 : Rat) / 549755813888), ((2694560938099 : Rat) / 2199023255552)⟩, ⟨((684908448829 : Rat) / 549755813888), ((342454224415 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS005G014082F02AtU_exact : edge q11EdgeS005G014082F02U q11EdgeS005G014082Y = q11EdgeS005G014082F02 := by
  refine q11Edge082_exact q11EdgeS005G014082F02U q11EdgeS005G014082Y q11EdgeS005G014082F02LogArgument q11EdgeS005G014082F02AtanArgument q11EdgeS005G014082F02LogValue q11EdgeS005G014082F02AtanValue q11EdgeS005G014082F02
    q11EdgeS005G014082F02LogArgument_exact q11EdgeS005G014082F02AtanArgument_exact q11EdgeS005G014082F02LogValue_exact q11EdgeS005G014082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G014082F02U = N3.frac (734699378458322571749) (227664057987200005000) := by simp only [q11EdgeS005G014082F02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 227664057987200005000 ≤ (734699378458322571749 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G014082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (45532811597440001 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 45532811597440001 ≤ (49503717473750000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G014082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G014082F02LogValue.lo = N3.frac (673640234475) (274877906944) := by simp only [q11EdgeS005G014082F02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G014082F02LogValue.hi = N3.frac (2694560938099) (1099511627776) := by simp only [q11EdgeS005G014082F02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (673640234475 : Int) * (549755813888 : Int) = (673640234475 : Int) * 2 * 274877906944 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082F02LogValue.lo) = N3.frac (673640234475) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (2694560938099 : Int) * (2199023255552 : Int) = (2694560938099 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082F02LogValue.hi) = N3.frac (2694560938099) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G014082F02AtanValue.lo = N3.frac (684908448829) (549755813888) := by simp only [q11EdgeS005G014082F02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G014082F02AtanValue.hi = N3.frac (342454224415) (274877906944) := by simp only [q11EdgeS005G014082F02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((673640234475 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (123884420587 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082F02LogValue.lo) - (1 : Rat)) = N3.frac (123884420587) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (227664057987200005000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (125159639491797965835012669440000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (734699378458322571749 : Int) * (123884420587 : Int) * (125159639491797965835012669440000 : Int) = (91017806805938321129068600196663 : Int) * 227664057987200005000 * 549755813888 := by decide +kernel
  have hBridge47 : (q11EdgeS005G014082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082F02LogValue.lo) - (1 : Rat))) = N3.frac (91017806805938321129068600196663) (125159639491797965835012669440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (45532811597440001 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (1564495493647474572937658368 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (49503717473750000 : Int) * (684908448829 : Int) * (1564495493647474572937658368 : Int) = (2119094646638448439108671875 : Int) * 45532811597440001 * 549755813888 := by decide +kernel
  have hBridge52 : (q11EdgeS005G014082Y * q11EdgeS005G014082F02AtanValue.lo) = N3.frac (2119094646638448439108671875) (1564495493647474572937658368) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (125159639491797965835012669440000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (1564495493647474572937658368 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (125159639491797965835012669440000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((91017806805938321129068600196663 : Int) * 1564495493647474572937658368 + (2119094646638448439108671875 : Int) * 125159639491797965835012669440000) * (125159639491797965835012669440000 : Int) = (260545378537014196257762350196663 : Int) * 125159639491797965835012669440000 * 1564495493647474572937658368 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G014082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G014082Y * q11EdgeS005G014082F02AtanValue.lo)) = N3.frac (260545378537014196257762350196663) (125159639491797965835012669440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((2694560938099 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (495537682547 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082F02LogValue.hi) - (1 : Rat)) = N3.frac (495537682547) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (227664057987200005000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (500638557967191863340050677760000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (734699378458322571749 : Int) * (495537682547 : Int) * (500638557967191863340050677760000 : Int) = (364071227369958460829480592564703 : Int) * 227664057987200005000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G014082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082F02LogValue.hi) - (1 : Rat))) = N3.frac (364071227369958460829480592564703) (500638557967191863340050677760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (45532811597440001 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (782247746823737286468829184 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (49503717473750000 : Int) * (342454224415 : Int) * (782247746823737286468829184 : Int) = (1059547323320771210725390625 : Int) * 45532811597440001 * 274877906944 := by decide +kernel
  have hBridge72 : (q11EdgeS005G014082Y * q11EdgeS005G014082F02AtanValue.hi) = N3.frac (1059547323320771210725390625) (782247746823737286468829184) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (500638557967191863340050677760000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (782247746823737286468829184 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (29449326939246580196473569280000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((364071227369958460829480592564703 : Int) * 782247746823737286468829184 + (1059547323320771210725390625 : Int) * 500638557967191863340050677760000) * (29449326939246580196473569280000 : Int) = (61304794958544237393748858386159 : Int) * 500638557967191863340050677760000 * 782247746823737286468829184 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G014082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G014082Y * q11EdgeS005G014082F02AtanValue.hi)) = N3.frac (61304794958544237393748858386159) (29449326939246580196473569280000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (125159639491797965835012669440000 : Nat) := by decide +kernel
  have hInt79 : (2288858248776 : Int) * 125159639491797965835012669440000 ≤ (260545378537014196257762350196663 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (260545378537014196257762350196663 : Int) * 1099511627776 < ((2288858248776 : Int)+1) * 125159639491797965835012669440000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G014082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G014082Y * q11EdgeS005G014082F02AtanValue.lo))) = N3.frac (2288858248776) 1099511627776 := root129_rdn_cert (2288858248776 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (29449326939246580196473569280000 : Nat) := by decide +kernel
  have hInt83 : ((2288858249101 : Int)-1) * 29449326939246580196473569280000 < (61304794958544237393748858386159 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (61304794958544237393748858386159 : Int) * 1099511627776 ≤ (2288858249101 : Int) * 29449326939246580196473569280000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G014082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G014082Y * q11EdgeS005G014082F02AtanValue.hi))) = N3.frac (2288858249101) 1099511627776 := root129_rup_cert (2288858249101 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G014082F02.g.lo = N3.frac (286107281097) (137438953472) := by simp only [q11EdgeS005G014082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (2288858248776 : Int) * 137438953472 = (286107281097 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G014082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G014082Y * q11EdgeS005G014082F02AtanValue.lo))) = q11EdgeS005G014082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G014082F02.g.hi = N3.frac (2288858249101) (1099511627776) := by simp only [q11EdgeS005G014082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (2288858249101 : Int) * 1099511627776 = (2288858249101 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G014082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G014082Y * q11EdgeS005G014082F02AtanValue.hi))) = q11EdgeS005G014082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G014082F02.l.lo = N3.frac (673640234475) (549755813888) := by simp only [q11EdgeS005G014082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (673640234475 : Int) * 549755813888 = (673640234475 : Int) * 549755813888 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082F02LogValue.lo) = q11EdgeS005G014082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G014082F02.l.hi = N3.frac (2694560938099) (2199023255552) := by simp only [q11EdgeS005G014082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (2694560938099 : Int) * 2199023255552 = (2694560938099 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082F02LogValue.hi) = q11EdgeS005G014082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G014082F02.a.lo = N3.frac (684908448829) (549755813888) := by simp only [q11EdgeS005G014082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (684908448829 : Int) * 549755813888 = (684908448829 : Int) * 549755813888 := by decide +kernel
  have hBridge110 : q11EdgeS005G014082F02AtanValue.lo = q11EdgeS005G014082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G014082F02.a.hi = N3.frac (342454224415) (274877906944) := by simp only [q11EdgeS005G014082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (342454224415 : Int) * 274877906944 = (342454224415 : Int) * 274877906944 := by decide +kernel
  have hBridge115 : q11EdgeS005G014082F02AtanValue.hi = q11EdgeS005G014082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G014082F02_exact : edge (q11EdgeS005G014082X + frequencyEdge 2) q11EdgeS005G014082Y = q11EdgeS005G014082F02 := by
  rw [q11EdgeS005G014082F02U_exact]
  exact q11EdgeS005G014082F02AtU_exact

end Li2Lean.P0.Q11Data
end
