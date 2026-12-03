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

def q11EdgeS005G014082P00U : Rat := ((108623218993522557999 : Rat) / 227664057987200005000)
def q11EdgeS005G014082P00LogArgument : Rat := ((73064454797536286846449677316876318884001 : Rat) / 51830923299199166392004419872000025000000)
def q11EdgeS005G014082P00AtanArgument : Rat := ((108623218993522557999 : Rat) / 247518587368750000000)
theorem q11EdgeS005G014082P00U_exact : q11EdgeS005G014082X - pinnedEdge 0 = q11EdgeS005G014082P00U := by
  have hBridge1 : q11EdgeS005G014082X = N3.frac (165539233490322559249) (227664057987200005000) := by simp only [q11EdgeS005G014082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (227664057987200005000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (227664057987200005000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((165539233490322559249 : Int) * 32 - (8 : Int) * 227664057987200005000) * (227664057987200005000 : Int) = (108623218993522557999 : Int) * 227664057987200005000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G014082X - pinnedEdge 0) = N3.frac (108623218993522557999) (227664057987200005000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G014082P00U = N3.frac (108623218993522557999) (227664057987200005000) := by simp only [q11EdgeS005G014082P00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (227664057987200005000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (227664057987200005000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (108623218993522557999 : Int) * 227664057987200005000 = (108623218993522557999 : Int) * 227664057987200005000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G014082X - pinnedEdge 0) = q11EdgeS005G014082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G014082P00LogArgument_exact : q11EdgeS005G014082P00U ^ 2 + q11EdgeS005G014082Y ^ 2 = q11EdgeS005G014082P00LogArgument := by
  have hBridge1 : q11EdgeS005G014082P00U = N3.frac (108623218993522557999) (227664057987200005000) := by simp only [q11EdgeS005G014082P00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (227664057987200005000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (227664057987200005000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (51830923299199166392004419872000025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (108623218993522557999 : Int) * (108623218993522557999 : Int) * (51830923299199166392004419872000025000000 : Int) = (11799003704514759797973114816876318884001 : Int) * 227664057987200005000 * 227664057987200005000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G014082P00U * q11EdgeS005G014082P00U) = N3.frac (11799003704514759797973114816876318884001) (51830923299199166392004419872000025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082P00U ^ 2) = (q11EdgeS005G014082P00U * q11EdgeS005G014082P00U) := pow_two q11EdgeS005G014082P00U
  have hBridge8 : (q11EdgeS005G014082P00U ^ 2) = N3.frac (11799003704514759797973114816876318884001) (51830923299199166392004419872000025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((11799003704514759797973114816876318884001 : Int) * 2073236931967966655680176794880001 + (2450618043720861081939062500000000 : Int) * 51830923299199166392004419872000025000000) * (51830923299199166392004419872000025000000 : Int) = (73064454797536286846449677316876318884001 : Int) * 51830923299199166392004419872000025000000 * 2073236931967966655680176794880001 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G014082P00U ^ 2) + (q11EdgeS005G014082Y ^ 2)) = N3.frac (73064454797536286846449677316876318884001) (51830923299199166392004419872000025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G014082P00LogArgument = N3.frac (73064454797536286846449677316876318884001) (51830923299199166392004419872000025000000) := by simp only [q11EdgeS005G014082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (51830923299199166392004419872000025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (51830923299199166392004419872000025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (73064454797536286846449677316876318884001 : Int) * 51830923299199166392004419872000025000000 = (73064454797536286846449677316876318884001 : Int) * 51830923299199166392004419872000025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G014082P00U ^ 2) + (q11EdgeS005G014082Y ^ 2)) = q11EdgeS005G014082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G014082P00AtanArgument_exact : q11EdgeS005G014082P00U / q11EdgeS005G014082Y = q11EdgeS005G014082P00AtanArgument := by
  have hBridge1 : q11EdgeS005G014082P00U = N3.frac (108623218993522557999) (227664057987200005000) := by simp only [q11EdgeS005G014082P00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G014082Y = N3.frac (49503717473750000) (45532811597440001) := by simp only [q11EdgeS005G014082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (227664057987200005000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (45532811597440001 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (247518587368750000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (49503717473750000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (108623218993522557999 : Int) * 45532811597440001 * (247518587368750000000 : Int) = (108623218993522557999 : Int) * 227664057987200005000 * (49503717473750000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G014082P00U / q11EdgeS005G014082Y) = N3.frac (108623218993522557999) (247518587368750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G014082P00AtanArgument = N3.frac (108623218993522557999) (247518587368750000000) := by simp only [q11EdgeS005G014082P00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (247518587368750000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (247518587368750000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (108623218993522557999 : Int) * 247518587368750000000 = (108623218993522557999 : Int) * 247518587368750000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G014082P00U / q11EdgeS005G014082Y) = q11EdgeS005G014082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G014082P00LogK : Int := 1
def q11EdgeS005G014082P00LogDown : Rat := ((774973823669 : Rat) / 1099511627776)
def q11EdgeS005G014082P00LogUp : Rat := ((387486911835 : Rat) / 549755813888)
def q11EdgeS005G014082P00LogY : Rat := ((-324537804107 : Rat) / 1874485451445)
theorem q11EdgeS005G014082P00LogK_exact : logRed q11EdgeS005G014082P00LogArgument = q11EdgeS005G014082P00LogK := by
  have hBridge1 : q11EdgeS005G014082P00LogArgument = N3.frac (73064454797536286846449677316876318884001) (51830923299199166392004419872000025000000) := by simp only [q11EdgeS005G014082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (51830923299199166392004419872000025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (10244509856199794921885480081668537116001 : Int) * 73064454797536286846449677316876318884001 + (-14441369739650962698323737999467320489736 : Int) * 51830923299199166392004419872000025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G014082P00LogArgument.num = (73064454797536286846449677316876318884001 : Int) ∧ q11EdgeS005G014082P00LogArgument.den = (51830923299199166392004419872000025000000 : Nat) := N3.canonical hInt2 (10244509856199794921885480081668537116001) (-14441369739650962698323737999467320489736) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 135 ≤ 73064454797536286846449677316876318884001 := by decide +kernel
  have hInt6 : (73064454797536286846449677316876318884001 : Nat) < 2 ^ (135 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 73064454797536286846449677316876318884001 = 135 := N3.log2 hInt5 hInt6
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
  have hInt21 : (73064454797536286846449677316876318884001 : Int) * 1 * (51830923299199166392004419872000025000000 : Int) = (73064454797536286846449677316876318884001 : Int) * 51830923299199166392004419872000025000000 * (1 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G014082P00LogArgument / pow2z (0 : Int)) = N3.frac (73064454797536286846449677316876318884001) (51830923299199166392004419872000025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (51830923299199166392004419872000025000000 : Int) := by decide +kernel
  have hInt41 : (4 : Int) * 51830923299199166392004419872000025000000 < (73064454797536286846449677316876318884001 : Int) * 3 := by decide +kernel
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS005G014082P00LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (135 : Int) - 135 = 0 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G014082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G014082P00LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 73064454797536286846449677316876318884001 : Int) - (Nat.log2 51830923299199166392004419872000025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS005G014082P00LogArgument (0) he hBridge42
theorem q11EdgeS005G014082P00LogDown_exact : rdn (q11EdgeS005G014082P00LogArgument / pow2z q11EdgeS005G014082P00LogK) = q11EdgeS005G014082P00LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G014082P00LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G014082P00LogK]
  have hBridge8 : pow2z q11EdgeS005G014082P00LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G014082P00LogArgument = N3.frac (73064454797536286846449677316876318884001) (51830923299199166392004419872000025000000) := by simp only [q11EdgeS005G014082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (51830923299199166392004419872000025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (103661846598398332784008839744000050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (73064454797536286846449677316876318884001 : Int) * 1 * (103661846598398332784008839744000050000000 : Int) = (73064454797536286846449677316876318884001 : Int) * 51830923299199166392004419872000025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G014082P00LogArgument / pow2z q11EdgeS005G014082P00LogK) = N3.frac (73064454797536286846449677316876318884001) (103661846598398332784008839744000050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (103661846598398332784008839744000050000000 : Nat) := by decide +kernel
  have hInt17 : (774973823669 : Int) * 103661846598398332784008839744000050000000 ≤ (73064454797536286846449677316876318884001 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (73064454797536286846449677316876318884001 : Int) * 1099511627776 < ((774973823669 : Int)+1) * 103661846598398332784008839744000050000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G014082P00LogArgument / pow2z q11EdgeS005G014082P00LogK)) = N3.frac (774973823669) 1099511627776 := root129_rdn_cert (774973823669 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G014082P00LogDown = N3.frac (774973823669) (1099511627776) := by simp only [q11EdgeS005G014082P00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (774973823669 : Int) * 1099511627776 = (774973823669 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G014082P00LogArgument / pow2z q11EdgeS005G014082P00LogK)) = q11EdgeS005G014082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G014082P00LogUp_exact : rup (q11EdgeS005G014082P00LogArgument / pow2z q11EdgeS005G014082P00LogK) = q11EdgeS005G014082P00LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G014082P00LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G014082P00LogK]
  have hBridge8 : pow2z q11EdgeS005G014082P00LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G014082P00LogArgument = N3.frac (73064454797536286846449677316876318884001) (51830923299199166392004419872000025000000) := by simp only [q11EdgeS005G014082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (51830923299199166392004419872000025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (103661846598398332784008839744000050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (73064454797536286846449677316876318884001 : Int) * 1 * (103661846598398332784008839744000050000000 : Int) = (73064454797536286846449677316876318884001 : Int) * 51830923299199166392004419872000025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G014082P00LogArgument / pow2z q11EdgeS005G014082P00LogK) = N3.frac (73064454797536286846449677316876318884001) (103661846598398332784008839744000050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (103661846598398332784008839744000050000000 : Nat) := by decide +kernel
  have hInt17 : ((774973823670 : Int)-1) * 103661846598398332784008839744000050000000 < (73064454797536286846449677316876318884001 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (73064454797536286846449677316876318884001 : Int) * 1099511627776 ≤ (774973823670 : Int) * 103661846598398332784008839744000050000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G014082P00LogArgument / pow2z q11EdgeS005G014082P00LogK)) = N3.frac (774973823670) 1099511627776 := root129_rup_cert (774973823670 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G014082P00LogUp = N3.frac (387486911835) (549755813888) := by simp only [q11EdgeS005G014082P00LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (774973823670 : Int) * 549755813888 = (387486911835 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G014082P00LogArgument / pow2z q11EdgeS005G014082P00LogK)) = q11EdgeS005G014082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G014082P00LogY_exact : logCoordinate q11EdgeS005G014082P00LogDown = q11EdgeS005G014082P00LogY := by
  have hBridge1 : q11EdgeS005G014082P00LogDown = N3.frac (774973823669) (1099511627776) := by simp only [q11EdgeS005G014082P00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((774973823669 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-324537804107 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G014082P00LogDown - (1 : Rat)) = N3.frac (-324537804107) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((774973823669 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1874485451445 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G014082P00LogDown + (1 : Rat)) = N3.frac (1874485451445) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1874485451445 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1874485451445 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-324537804107 : Int) * 1099511627776 * (1874485451445 : Int) = (-324537804107 : Int) * 1099511627776 * (1874485451445 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G014082P00LogDown - (1 : Rat)) / (q11EdgeS005G014082P00LogDown + (1 : Rat))) = N3.frac (-324537804107) (1874485451445) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G014082P00LogDown = ((q11EdgeS005G014082P00LogDown - (1 : Rat)) / (q11EdgeS005G014082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G014082P00LogDown = N3.frac (-324537804107) (1874485451445) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G014082P00LogY = N3.frac (-324537804107) (1874485451445) := by simp only [q11EdgeS005G014082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1874485451445 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1874485451445 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-324537804107 : Int) * 1874485451445 = (-324537804107 : Int) * 1874485451445 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G014082P00LogDown = q11EdgeS005G014082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G014082P00LogH0 : Rat := ((1262392332720352974133581417232975958018519648422940071156251910020831371365876679658670674062265592979143193627357158366396 : Rat) / 1249676277847941849416141027836719807008613468803421940184191227735289584383298099014019895553166074357479484451533876953125)
def q11EdgeS005G014082P00LogH1 : Rat := ((120731836443933621906055139303735077412442605660814051027591766196841633403923371799791807066155279 : Rat) / 355658651691679319345069637095225709347088035891104439702915297653100461108950387926494562417578125)
def q11EdgeS005G014082P00LogH2 : Rat := ((20687937031390220161334128850958488360234175968253998310537040319957219296 : Rat) / 101220675118340285421898739345636561337505632098021988638997799394939203125)
def q11EdgeS005G014082P00LogH3 : Rat := ((4213652107309750710658995984157190878479673459879 : Rat) / 28807467561043700296554978450059293789730871268125)
def q11EdgeS005G014082P00LogH4 : Rat := ((133328538252929163411028 : Rat) / 1171231902559655150862675)
def q11EdgeS005G014082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G014082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G014082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G014082P00LogP1 : Rat := ((105324786294593506067449 : Rat) / 3513695707678965452588025)
def q11EdgeS005G014082P00LogP2 : Rat := ((11093310608001792053872868798940110776937367601 : Rat) / 12346057526161585841380705050025411624170373400625)
def q11EdgeS005G014082P00LogP3 : Rat := ((1168400569087335901597132660086906364396669423404732981783047613319849 : Rat) / 43380289336431550895099459719558526287502413756295137988141914026402515625)
def q11EdgeS005G014082P00LogP4 : Rat := ((123061540245605089284476009072806183341050237504377060229431090337251808138425394771404495201 : Rat) / 152425136439291136862172701612239589720180586810473331301249413279900197618121594825640526750390625)
def q11EdgeS005G014082P00LogP5 : Rat := ((12961430427451874072411610949510006232667286425268175380691566479911712143561343257759064948754125223359226502812249 : Rat) / 535575547649117935464060440501451345860834343772895117221796240457981250449984899577437098094214031867491207622085947265625)
def q11EdgeS005G014082P00LogP6 : Rat := ((1365159889843610395248063177335834010348580617038883614494942349220200815615735074834092864031402893695291985775173149205649761043177382801 : Rat) / 1881849502912516926281434930438513721962227013377259403310191450536094953551404420874670471166799284195093867420472849270291898901905331328369140625)
theorem q11EdgeS005G014082P00LogH6_exact : hsum (q11EdgeS005G014082P00LogY ^ 2) 6 0 = q11EdgeS005G014082P00LogH6 := by
  have hBridge1 : q11EdgeS005G014082P00LogY = N3.frac (-324537804107) (1874485451445) := by simp only [q11EdgeS005G014082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1874485451445 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1874485451445 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3513695707678965452588025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-324537804107 : Int) * (-324537804107 : Int) * (3513695707678965452588025 : Int) = (105324786294593506067449 : Int) * 1874485451445 * 1874485451445 := by decide +kernel
  have hBridge6 : (q11EdgeS005G014082P00LogY * q11EdgeS005G014082P00LogY) = N3.frac (105324786294593506067449) (3513695707678965452588025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082P00LogY ^ 2) = (q11EdgeS005G014082P00LogY * q11EdgeS005G014082P00LogY) := pow_two q11EdgeS005G014082P00LogY
  have hBridge8 : (q11EdgeS005G014082P00LogY ^ 2) = N3.frac (105324786294593506067449) (3513695707678965452588025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G014082P00LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G014082P00LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G014082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G014082P00LogH5_exact : hsum (q11EdgeS005G014082P00LogY ^ 2) 5 1 = q11EdgeS005G014082P00LogH5 := by
  have hBridge1 : q11EdgeS005G014082P00LogY = N3.frac (-324537804107) (1874485451445) := by simp only [q11EdgeS005G014082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1874485451445 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1874485451445 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3513695707678965452588025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-324537804107 : Int) * (-324537804107 : Int) * (3513695707678965452588025 : Int) = (105324786294593506067449 : Int) * 1874485451445 * 1874485451445 := by decide +kernel
  have hBridge6 : (q11EdgeS005G014082P00LogY * q11EdgeS005G014082P00LogY) = N3.frac (105324786294593506067449) (3513695707678965452588025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082P00LogY ^ 2) = (q11EdgeS005G014082P00LogY * q11EdgeS005G014082P00LogY) := pow_two q11EdgeS005G014082P00LogY
  have hBridge8 : (q11EdgeS005G014082P00LogY ^ 2) = N3.frac (105324786294593506067449) (3513695707678965452588025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G014082P00LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G014082P00LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G014082P00LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G014082P00LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3513695707678965452588025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (105324786294593506067449 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3513695707678965452588025 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G014082P00LogY ^ 2) * q11EdgeS005G014082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G014082P00LogY ^ 2) * q11EdgeS005G014082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G014082P00LogY ^ 2) * q11EdgeS005G014082P00LogH6)) = q11EdgeS005G014082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G014082P00LogY ^ 2) 5 0 q11EdgeS005G014082P00LogH6 q11EdgeS005G014082P00LogH5 q11EdgeS005G014082P00LogH6_exact hBridge32
theorem q11EdgeS005G014082P00LogH4_exact : hsum (q11EdgeS005G014082P00LogY ^ 2) 4 2 = q11EdgeS005G014082P00LogH4 := by
  have hBridge1 : q11EdgeS005G014082P00LogY = N3.frac (-324537804107) (1874485451445) := by simp only [q11EdgeS005G014082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1874485451445 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1874485451445 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3513695707678965452588025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-324537804107 : Int) * (-324537804107 : Int) * (3513695707678965452588025 : Int) = (105324786294593506067449 : Int) * 1874485451445 * 1874485451445 := by decide +kernel
  have hBridge6 : (q11EdgeS005G014082P00LogY * q11EdgeS005G014082P00LogY) = N3.frac (105324786294593506067449) (3513695707678965452588025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082P00LogY ^ 2) = (q11EdgeS005G014082P00LogY * q11EdgeS005G014082P00LogY) := pow_two q11EdgeS005G014082P00LogY
  have hBridge8 : (q11EdgeS005G014082P00LogY ^ 2) = N3.frac (105324786294593506067449) (3513695707678965452588025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G014082P00LogH4 = N3.frac (133328538252929163411028) (1171231902559655150862675) := by simp only [q11EdgeS005G014082P00LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G014082P00LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G014082P00LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3513695707678965452588025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3513695707678965452588025 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (105324786294593506067449 : Int) * (1 : Int) * (3513695707678965452588025 : Int) = (9574980572235773278859 : Int) * 3513695707678965452588025 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G014082P00LogY ^ 2) * q11EdgeS005G014082P00LogH5) = N3.frac (9574980572235773278859) (3513695707678965452588025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (3513695707678965452588025 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1171231902559655150862675 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 3513695707678965452588025 + (9574980572235773278859 : Int) * 9) * (1171231902559655150862675 : Int) = (133328538252929163411028 : Int) * 9 * 3513695707678965452588025 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G014082P00LogY ^ 2) * q11EdgeS005G014082P00LogH5)) = N3.frac (133328538252929163411028) (1171231902559655150862675) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1171231902559655150862675 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1171231902559655150862675 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (133328538252929163411028 : Int) * 1171231902559655150862675 = (133328538252929163411028 : Int) * 1171231902559655150862675 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G014082P00LogY ^ 2) * q11EdgeS005G014082P00LogH5)) = q11EdgeS005G014082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G014082P00LogY ^ 2) 4 1 q11EdgeS005G014082P00LogH5 q11EdgeS005G014082P00LogH4 q11EdgeS005G014082P00LogH5_exact hBridge32
theorem q11EdgeS005G014082P00LogH3_exact : hsum (q11EdgeS005G014082P00LogY ^ 2) 3 3 = q11EdgeS005G014082P00LogH3 := by
  have hBridge1 : q11EdgeS005G014082P00LogY = N3.frac (-324537804107) (1874485451445) := by simp only [q11EdgeS005G014082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1874485451445 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1874485451445 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3513695707678965452588025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-324537804107 : Int) * (-324537804107 : Int) * (3513695707678965452588025 : Int) = (105324786294593506067449 : Int) * 1874485451445 * 1874485451445 := by decide +kernel
  have hBridge6 : (q11EdgeS005G014082P00LogY * q11EdgeS005G014082P00LogY) = N3.frac (105324786294593506067449) (3513695707678965452588025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082P00LogY ^ 2) = (q11EdgeS005G014082P00LogY * q11EdgeS005G014082P00LogY) := pow_two q11EdgeS005G014082P00LogY
  have hBridge8 : (q11EdgeS005G014082P00LogY ^ 2) = N3.frac (105324786294593506067449) (3513695707678965452588025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G014082P00LogH3 = N3.frac (4213652107309750710658995984157190878479673459879) (28807467561043700296554978450059293789730871268125) := by simp only [q11EdgeS005G014082P00LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G014082P00LogH4 = N3.frac (133328538252929163411028) (1171231902559655150862675) := by simp only [q11EdgeS005G014082P00LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3513695707678965452588025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1171231902559655150862675 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (4115352508720528613793568350008470541390124466875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (105324786294593506067449 : Int) * (133328538252929163411028 : Int) * (4115352508720528613793568350008470541390124466875 : Int) = (14042799798460299552203947735531476727078427572 : Int) * 3513695707678965452588025 * 1171231902559655150862675 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G014082P00LogY ^ 2) * q11EdgeS005G014082P00LogH4) = N3.frac (14042799798460299552203947735531476727078427572) (4115352508720528613793568350008470541390124466875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (4115352508720528613793568350008470541390124466875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (28807467561043700296554978450059293789730871268125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 4115352508720528613793568350008470541390124466875 + (14042799798460299552203947735531476727078427572 : Int) * 7) * (28807467561043700296554978450059293789730871268125 : Int) = (4213652107309750710658995984157190878479673459879 : Int) * 7 * 4115352508720528613793568350008470541390124466875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G014082P00LogY ^ 2) * q11EdgeS005G014082P00LogH4)) = N3.frac (4213652107309750710658995984157190878479673459879) (28807467561043700296554978450059293789730871268125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (28807467561043700296554978450059293789730871268125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (28807467561043700296554978450059293789730871268125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (4213652107309750710658995984157190878479673459879 : Int) * 28807467561043700296554978450059293789730871268125 = (4213652107309750710658995984157190878479673459879 : Int) * 28807467561043700296554978450059293789730871268125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G014082P00LogY ^ 2) * q11EdgeS005G014082P00LogH4)) = q11EdgeS005G014082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G014082P00LogY ^ 2) 3 2 q11EdgeS005G014082P00LogH4 q11EdgeS005G014082P00LogH3 q11EdgeS005G014082P00LogH4_exact hBridge32
theorem q11EdgeS005G014082P00LogH2_exact : hsum (q11EdgeS005G014082P00LogY ^ 2) 2 4 = q11EdgeS005G014082P00LogH2 := by
  have hBridge1 : q11EdgeS005G014082P00LogY = N3.frac (-324537804107) (1874485451445) := by simp only [q11EdgeS005G014082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1874485451445 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1874485451445 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3513695707678965452588025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-324537804107 : Int) * (-324537804107 : Int) * (3513695707678965452588025 : Int) = (105324786294593506067449 : Int) * 1874485451445 * 1874485451445 := by decide +kernel
  have hBridge6 : (q11EdgeS005G014082P00LogY * q11EdgeS005G014082P00LogY) = N3.frac (105324786294593506067449) (3513695707678965452588025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082P00LogY ^ 2) = (q11EdgeS005G014082P00LogY * q11EdgeS005G014082P00LogY) := pow_two q11EdgeS005G014082P00LogY
  have hBridge8 : (q11EdgeS005G014082P00LogY ^ 2) = N3.frac (105324786294593506067449) (3513695707678965452588025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G014082P00LogH2 = N3.frac (20687937031390220161334128850958488360234175968253998310537040319957219296) (101220675118340285421898739345636561337505632098021988638997799394939203125) := by simp only [q11EdgeS005G014082P00LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G014082P00LogH3 = N3.frac (4213652107309750710658995984157190878479673459879) (28807467561043700296554978450059293789730871268125) := by simp only [q11EdgeS005G014082P00LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3513695707678965452588025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (28807467561043700296554978450059293789730871268125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (101220675118340285421898739345636561337505632098021988638997799394939203125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (105324786294593506067449 : Int) * (4213652107309750710658995984157190878479673459879 : Int) * (101220675118340285421898739345636561337505632098021988638997799394939203125 : Int) = (443802007722163076954380981831176092733049548649600582737480440969378671 : Int) * 3513695707678965452588025 * 28807467561043700296554978450059293789730871268125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G014082P00LogY ^ 2) * q11EdgeS005G014082P00LogH3) = N3.frac (443802007722163076954380981831176092733049548649600582737480440969378671) (101220675118340285421898739345636561337505632098021988638997799394939203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (101220675118340285421898739345636561337505632098021988638997799394939203125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (101220675118340285421898739345636561337505632098021988638997799394939203125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 101220675118340285421898739345636561337505632098021988638997799394939203125 + (443802007722163076954380981831176092733049548649600582737480440969378671 : Int) * 5) * (101220675118340285421898739345636561337505632098021988638997799394939203125 : Int) = (20687937031390220161334128850958488360234175968253998310537040319957219296 : Int) * 5 * 101220675118340285421898739345636561337505632098021988638997799394939203125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G014082P00LogY ^ 2) * q11EdgeS005G014082P00LogH3)) = N3.frac (20687937031390220161334128850958488360234175968253998310537040319957219296) (101220675118340285421898739345636561337505632098021988638997799394939203125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (101220675118340285421898739345636561337505632098021988638997799394939203125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (101220675118340285421898739345636561337505632098021988638997799394939203125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (20687937031390220161334128850958488360234175968253998310537040319957219296 : Int) * 101220675118340285421898739345636561337505632098021988638997799394939203125 = (20687937031390220161334128850958488360234175968253998310537040319957219296 : Int) * 101220675118340285421898739345636561337505632098021988638997799394939203125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G014082P00LogY ^ 2) * q11EdgeS005G014082P00LogH3)) = q11EdgeS005G014082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G014082P00LogY ^ 2) 2 3 q11EdgeS005G014082P00LogH3 q11EdgeS005G014082P00LogH2 q11EdgeS005G014082P00LogH3_exact hBridge32
theorem q11EdgeS005G014082P00LogH1_exact : hsum (q11EdgeS005G014082P00LogY ^ 2) 1 5 = q11EdgeS005G014082P00LogH1 := by
  have hBridge1 : q11EdgeS005G014082P00LogY = N3.frac (-324537804107) (1874485451445) := by simp only [q11EdgeS005G014082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1874485451445 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1874485451445 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3513695707678965452588025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-324537804107 : Int) * (-324537804107 : Int) * (3513695707678965452588025 : Int) = (105324786294593506067449 : Int) * 1874485451445 * 1874485451445 := by decide +kernel
  have hBridge6 : (q11EdgeS005G014082P00LogY * q11EdgeS005G014082P00LogY) = N3.frac (105324786294593506067449) (3513695707678965452588025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082P00LogY ^ 2) = (q11EdgeS005G014082P00LogY * q11EdgeS005G014082P00LogY) := pow_two q11EdgeS005G014082P00LogY
  have hBridge8 : (q11EdgeS005G014082P00LogY ^ 2) = N3.frac (105324786294593506067449) (3513695707678965452588025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G014082P00LogH1 = N3.frac (120731836443933621906055139303735077412442605660814051027591766196841633403923371799791807066155279) (355658651691679319345069637095225709347088035891104439702915297653100461108950387926494562417578125) := by simp only [q11EdgeS005G014082P00LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G014082P00LogH2 = N3.frac (20687937031390220161334128850958488360234175968253998310537040319957219296) (101220675118340285421898739345636561337505632098021988638997799394939203125) := by simp only [q11EdgeS005G014082P00LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3513695707678965452588025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (101220675118340285421898739345636561337505632098021988638997799394939203125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (355658651691679319345069637095225709347088035891104439702915297653100461108950387926494562417578125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (105324786294593506067449 : Int) * (20687937031390220161334128850958488360234175968253998310537040319957219296 : Int) * (355658651691679319345069637095225709347088035891104439702915297653100461108950387926494562417578125 : Int) = (2178952546707182124365260271993174296746593697112571126620000312474813034273242490960286260295904 : Int) * 3513695707678965452588025 * 101220675118340285421898739345636561337505632098021988638997799394939203125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G014082P00LogY ^ 2) * q11EdgeS005G014082P00LogH2) = N3.frac (2178952546707182124365260271993174296746593697112571126620000312474813034273242490960286260295904) (355658651691679319345069637095225709347088035891104439702915297653100461108950387926494562417578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (355658651691679319345069637095225709347088035891104439702915297653100461108950387926494562417578125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (355658651691679319345069637095225709347088035891104439702915297653100461108950387926494562417578125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 355658651691679319345069637095225709347088035891104439702915297653100461108950387926494562417578125 + (2178952546707182124365260271993174296746593697112571126620000312474813034273242490960286260295904 : Int) * 3) * (355658651691679319345069637095225709347088035891104439702915297653100461108950387926494562417578125 : Int) = (120731836443933621906055139303735077412442605660814051027591766196841633403923371799791807066155279 : Int) * 3 * 355658651691679319345069637095225709347088035891104439702915297653100461108950387926494562417578125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G014082P00LogY ^ 2) * q11EdgeS005G014082P00LogH2)) = N3.frac (120731836443933621906055139303735077412442605660814051027591766196841633403923371799791807066155279) (355658651691679319345069637095225709347088035891104439702915297653100461108950387926494562417578125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (355658651691679319345069637095225709347088035891104439702915297653100461108950387926494562417578125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (355658651691679319345069637095225709347088035891104439702915297653100461108950387926494562417578125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (120731836443933621906055139303735077412442605660814051027591766196841633403923371799791807066155279 : Int) * 355658651691679319345069637095225709347088035891104439702915297653100461108950387926494562417578125 = (120731836443933621906055139303735077412442605660814051027591766196841633403923371799791807066155279 : Int) * 355658651691679319345069637095225709347088035891104439702915297653100461108950387926494562417578125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G014082P00LogY ^ 2) * q11EdgeS005G014082P00LogH2)) = q11EdgeS005G014082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G014082P00LogY ^ 2) 1 4 q11EdgeS005G014082P00LogH2 q11EdgeS005G014082P00LogH1 q11EdgeS005G014082P00LogH2_exact hBridge32
theorem q11EdgeS005G014082P00LogH0_exact : hsum (q11EdgeS005G014082P00LogY ^ 2) 0 6 = q11EdgeS005G014082P00LogH0 := by
  have hBridge1 : q11EdgeS005G014082P00LogY = N3.frac (-324537804107) (1874485451445) := by simp only [q11EdgeS005G014082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1874485451445 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1874485451445 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3513695707678965452588025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-324537804107 : Int) * (-324537804107 : Int) * (3513695707678965452588025 : Int) = (105324786294593506067449 : Int) * 1874485451445 * 1874485451445 := by decide +kernel
  have hBridge6 : (q11EdgeS005G014082P00LogY * q11EdgeS005G014082P00LogY) = N3.frac (105324786294593506067449) (3513695707678965452588025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082P00LogY ^ 2) = (q11EdgeS005G014082P00LogY * q11EdgeS005G014082P00LogY) := pow_two q11EdgeS005G014082P00LogY
  have hBridge8 : (q11EdgeS005G014082P00LogY ^ 2) = N3.frac (105324786294593506067449) (3513695707678965452588025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G014082P00LogH0 = N3.frac (1262392332720352974133581417232975958018519648422940071156251910020831371365876679658670674062265592979143193627357158366396) (1249676277847941849416141027836719807008613468803421940184191227735289584383298099014019895553166074357479484451533876953125) := by simp only [q11EdgeS005G014082P00LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G014082P00LogH1 = N3.frac (120731836443933621906055139303735077412442605660814051027591766196841633403923371799791807066155279) (355658651691679319345069637095225709347088035891104439702915297653100461108950387926494562417578125) := by simp only [q11EdgeS005G014082P00LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3513695707678965452588025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (355658651691679319345069637095225709347088035891104439702915297653100461108950387926494562417578125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1249676277847941849416141027836719807008613468803421940184191227735289584383298099014019895553166074357479484451533876953125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (105324786294593506067449 : Int) * (120731836443933621906055139303735077412442605660814051027591766196841633403923371799791807066155279 : Int) * (1249676277847941849416141027836719807008613468803421940184191227735289584383298099014019895553166074357479484451533876953125 : Int) = (12716054872411124717440389396256151009906179619518130972060682285541786982578580644650778509099518621663709175823281413271 : Int) * 3513695707678965452588025 * 355658651691679319345069637095225709347088035891104439702915297653100461108950387926494562417578125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G014082P00LogY ^ 2) * q11EdgeS005G014082P00LogH1) = N3.frac (12716054872411124717440389396256151009906179619518130972060682285541786982578580644650778509099518621663709175823281413271) (1249676277847941849416141027836719807008613468803421940184191227735289584383298099014019895553166074357479484451533876953125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1249676277847941849416141027836719807008613468803421940184191227735289584383298099014019895553166074357479484451533876953125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1249676277847941849416141027836719807008613468803421940184191227735289584383298099014019895553166074357479484451533876953125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1249676277847941849416141027836719807008613468803421940184191227735289584383298099014019895553166074357479484451533876953125 + (12716054872411124717440389396256151009906179619518130972060682285541786982578580644650778509099518621663709175823281413271 : Int) * 1) * (1249676277847941849416141027836719807008613468803421940184191227735289584383298099014019895553166074357479484451533876953125 : Int) = (1262392332720352974133581417232975958018519648422940071156251910020831371365876679658670674062265592979143193627357158366396 : Int) * 1 * 1249676277847941849416141027836719807008613468803421940184191227735289584383298099014019895553166074357479484451533876953125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G014082P00LogY ^ 2) * q11EdgeS005G014082P00LogH1)) = N3.frac (1262392332720352974133581417232975958018519648422940071156251910020831371365876679658670674062265592979143193627357158366396) (1249676277847941849416141027836719807008613468803421940184191227735289584383298099014019895553166074357479484451533876953125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1249676277847941849416141027836719807008613468803421940184191227735289584383298099014019895553166074357479484451533876953125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1249676277847941849416141027836719807008613468803421940184191227735289584383298099014019895553166074357479484451533876953125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1262392332720352974133581417232975958018519648422940071156251910020831371365876679658670674062265592979143193627357158366396 : Int) * 1249676277847941849416141027836719807008613468803421940184191227735289584383298099014019895553166074357479484451533876953125 = (1262392332720352974133581417232975958018519648422940071156251910020831371365876679658670674062265592979143193627357158366396 : Int) * 1249676277847941849416141027836719807008613468803421940184191227735289584383298099014019895553166074357479484451533876953125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G014082P00LogY ^ 2) * q11EdgeS005G014082P00LogH1)) = q11EdgeS005G014082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G014082P00LogY ^ 2) 0 5 q11EdgeS005G014082P00LogH1 q11EdgeS005G014082P00LogH0 q11EdgeS005G014082P00LogH1_exact hBridge32
theorem q11EdgeS005G014082P00LogP0_exact : (q11EdgeS005G014082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G014082P00LogP0 := by
  have hBridge1 : q11EdgeS005G014082P00LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G014082P00LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G014082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G014082P00LogP1_exact : (q11EdgeS005G014082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G014082P00LogP1 := by
  have hBridge1 : q11EdgeS005G014082P00LogP1 = N3.frac (105324786294593506067449) (3513695707678965452588025) := by simp only [q11EdgeS005G014082P00LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G014082P00LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G014082P00LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G014082P00LogY = N3.frac (-324537804107) (1874485451445) := by simp only [q11EdgeS005G014082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1874485451445 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1874485451445 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3513695707678965452588025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-324537804107 : Int) * (-324537804107 : Int) * (3513695707678965452588025 : Int) = (105324786294593506067449 : Int) * 1874485451445 * 1874485451445 := by decide +kernel
  have hBridge8 : (q11EdgeS005G014082P00LogY * q11EdgeS005G014082P00LogY) = N3.frac (105324786294593506067449) (3513695707678965452588025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G014082P00LogY ^ 2) = (q11EdgeS005G014082P00LogY * q11EdgeS005G014082P00LogY) := pow_two q11EdgeS005G014082P00LogY
  have hBridge10 : (q11EdgeS005G014082P00LogY ^ 2) = N3.frac (105324786294593506067449) (3513695707678965452588025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3513695707678965452588025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3513695707678965452588025 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (105324786294593506067449 : Int) * (3513695707678965452588025 : Int) = (105324786294593506067449 : Int) * 1 * 3513695707678965452588025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G014082P00LogP0 * (q11EdgeS005G014082P00LogY ^ 2)) = N3.frac (105324786294593506067449) (3513695707678965452588025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3513695707678965452588025 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3513695707678965452588025 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (105324786294593506067449 : Int) * 3513695707678965452588025 = (105324786294593506067449 : Int) * 3513695707678965452588025 := by decide +kernel
  have hBridge19 : (q11EdgeS005G014082P00LogP0 * (q11EdgeS005G014082P00LogY ^ 2)) = q11EdgeS005G014082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G014082P00LogY ^ 2) 0 q11EdgeS005G014082P00LogP0 q11EdgeS005G014082P00LogP1 q11EdgeS005G014082P00LogP0_exact hBridge19
theorem q11EdgeS005G014082P00LogP2_exact : (q11EdgeS005G014082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G014082P00LogP2 := by
  have hBridge1 : q11EdgeS005G014082P00LogP2 = N3.frac (11093310608001792053872868798940110776937367601) (12346057526161585841380705050025411624170373400625) := by simp only [q11EdgeS005G014082P00LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G014082P00LogP1 = N3.frac (105324786294593506067449) (3513695707678965452588025) := by simp only [q11EdgeS005G014082P00LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G014082P00LogY = N3.frac (-324537804107) (1874485451445) := by simp only [q11EdgeS005G014082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1874485451445 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1874485451445 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3513695707678965452588025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-324537804107 : Int) * (-324537804107 : Int) * (3513695707678965452588025 : Int) = (105324786294593506067449 : Int) * 1874485451445 * 1874485451445 := by decide +kernel
  have hBridge8 : (q11EdgeS005G014082P00LogY * q11EdgeS005G014082P00LogY) = N3.frac (105324786294593506067449) (3513695707678965452588025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G014082P00LogY ^ 2) = (q11EdgeS005G014082P00LogY * q11EdgeS005G014082P00LogY) := pow_two q11EdgeS005G014082P00LogY
  have hBridge10 : (q11EdgeS005G014082P00LogY ^ 2) = N3.frac (105324786294593506067449) (3513695707678965452588025) := hBridge9.trans hBridge8
  have hInt11 : (3513695707678965452588025 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3513695707678965452588025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (12346057526161585841380705050025411624170373400625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (105324786294593506067449 : Int) * (105324786294593506067449 : Int) * (12346057526161585841380705050025411624170373400625 : Int) = (11093310608001792053872868798940110776937367601 : Int) * 3513695707678965452588025 * 3513695707678965452588025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G014082P00LogP1 * (q11EdgeS005G014082P00LogY ^ 2)) = N3.frac (11093310608001792053872868798940110776937367601) (12346057526161585841380705050025411624170373400625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12346057526161585841380705050025411624170373400625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (12346057526161585841380705050025411624170373400625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (11093310608001792053872868798940110776937367601 : Int) * 12346057526161585841380705050025411624170373400625 = (11093310608001792053872868798940110776937367601 : Int) * 12346057526161585841380705050025411624170373400625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G014082P00LogP1 * (q11EdgeS005G014082P00LogY ^ 2)) = q11EdgeS005G014082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G014082P00LogY ^ 2) 1 q11EdgeS005G014082P00LogP1 q11EdgeS005G014082P00LogP2 q11EdgeS005G014082P00LogP1_exact hBridge19
theorem q11EdgeS005G014082P00LogP3_exact : (q11EdgeS005G014082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G014082P00LogP3 := by
  have hBridge1 : q11EdgeS005G014082P00LogP3 = N3.frac (1168400569087335901597132660086906364396669423404732981783047613319849) (43380289336431550895099459719558526287502413756295137988141914026402515625) := by simp only [q11EdgeS005G014082P00LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G014082P00LogP2 = N3.frac (11093310608001792053872868798940110776937367601) (12346057526161585841380705050025411624170373400625) := by simp only [q11EdgeS005G014082P00LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G014082P00LogY = N3.frac (-324537804107) (1874485451445) := by simp only [q11EdgeS005G014082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1874485451445 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1874485451445 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3513695707678965452588025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-324537804107 : Int) * (-324537804107 : Int) * (3513695707678965452588025 : Int) = (105324786294593506067449 : Int) * 1874485451445 * 1874485451445 := by decide +kernel
  have hBridge8 : (q11EdgeS005G014082P00LogY * q11EdgeS005G014082P00LogY) = N3.frac (105324786294593506067449) (3513695707678965452588025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G014082P00LogY ^ 2) = (q11EdgeS005G014082P00LogY * q11EdgeS005G014082P00LogY) := pow_two q11EdgeS005G014082P00LogY
  have hBridge10 : (q11EdgeS005G014082P00LogY ^ 2) = N3.frac (105324786294593506067449) (3513695707678965452588025) := hBridge9.trans hBridge8
  have hInt11 : (12346057526161585841380705050025411624170373400625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3513695707678965452588025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (43380289336431550895099459719558526287502413756295137988141914026402515625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11093310608001792053872868798940110776937367601 : Int) * (105324786294593506067449 : Int) * (43380289336431550895099459719558526287502413756295137988141914026402515625 : Int) = (1168400569087335901597132660086906364396669423404732981783047613319849 : Int) * 12346057526161585841380705050025411624170373400625 * 3513695707678965452588025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G014082P00LogP2 * (q11EdgeS005G014082P00LogY ^ 2)) = N3.frac (1168400569087335901597132660086906364396669423404732981783047613319849) (43380289336431550895099459719558526287502413756295137988141914026402515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (43380289336431550895099459719558526287502413756295137988141914026402515625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (43380289336431550895099459719558526287502413756295137988141914026402515625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1168400569087335901597132660086906364396669423404732981783047613319849 : Int) * 43380289336431550895099459719558526287502413756295137988141914026402515625 = (1168400569087335901597132660086906364396669423404732981783047613319849 : Int) * 43380289336431550895099459719558526287502413756295137988141914026402515625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G014082P00LogP2 * (q11EdgeS005G014082P00LogY ^ 2)) = q11EdgeS005G014082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G014082P00LogY ^ 2) 2 q11EdgeS005G014082P00LogP2 q11EdgeS005G014082P00LogP3 q11EdgeS005G014082P00LogP2_exact hBridge19
theorem q11EdgeS005G014082P00LogP4_exact : (q11EdgeS005G014082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G014082P00LogP4 := by
  have hBridge1 : q11EdgeS005G014082P00LogP4 = N3.frac (123061540245605089284476009072806183341050237504377060229431090337251808138425394771404495201) (152425136439291136862172701612239589720180586810473331301249413279900197618121594825640526750390625) := by simp only [q11EdgeS005G014082P00LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G014082P00LogP3 = N3.frac (1168400569087335901597132660086906364396669423404732981783047613319849) (43380289336431550895099459719558526287502413756295137988141914026402515625) := by simp only [q11EdgeS005G014082P00LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G014082P00LogY = N3.frac (-324537804107) (1874485451445) := by simp only [q11EdgeS005G014082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1874485451445 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1874485451445 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3513695707678965452588025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-324537804107 : Int) * (-324537804107 : Int) * (3513695707678965452588025 : Int) = (105324786294593506067449 : Int) * 1874485451445 * 1874485451445 := by decide +kernel
  have hBridge8 : (q11EdgeS005G014082P00LogY * q11EdgeS005G014082P00LogY) = N3.frac (105324786294593506067449) (3513695707678965452588025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G014082P00LogY ^ 2) = (q11EdgeS005G014082P00LogY * q11EdgeS005G014082P00LogY) := pow_two q11EdgeS005G014082P00LogY
  have hBridge10 : (q11EdgeS005G014082P00LogY ^ 2) = N3.frac (105324786294593506067449) (3513695707678965452588025) := hBridge9.trans hBridge8
  have hInt11 : (43380289336431550895099459719558526287502413756295137988141914026402515625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3513695707678965452588025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (152425136439291136862172701612239589720180586810473331301249413279900197618121594825640526750390625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1168400569087335901597132660086906364396669423404732981783047613319849 : Int) * (105324786294593506067449 : Int) * (152425136439291136862172701612239589720180586810473331301249413279900197618121594825640526750390625 : Int) = (123061540245605089284476009072806183341050237504377060229431090337251808138425394771404495201 : Int) * 43380289336431550895099459719558526287502413756295137988141914026402515625 * 3513695707678965452588025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G014082P00LogP3 * (q11EdgeS005G014082P00LogY ^ 2)) = N3.frac (123061540245605089284476009072806183341050237504377060229431090337251808138425394771404495201) (152425136439291136862172701612239589720180586810473331301249413279900197618121594825640526750390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (152425136439291136862172701612239589720180586810473331301249413279900197618121594825640526750390625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (152425136439291136862172701612239589720180586810473331301249413279900197618121594825640526750390625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (123061540245605089284476009072806183341050237504377060229431090337251808138425394771404495201 : Int) * 152425136439291136862172701612239589720180586810473331301249413279900197618121594825640526750390625 = (123061540245605089284476009072806183341050237504377060229431090337251808138425394771404495201 : Int) * 152425136439291136862172701612239589720180586810473331301249413279900197618121594825640526750390625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G014082P00LogP3 * (q11EdgeS005G014082P00LogY ^ 2)) = q11EdgeS005G014082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G014082P00LogY ^ 2) 3 q11EdgeS005G014082P00LogP3 q11EdgeS005G014082P00LogP4 q11EdgeS005G014082P00LogP3_exact hBridge19
theorem q11EdgeS005G014082P00LogP5_exact : (q11EdgeS005G014082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G014082P00LogP5 := by
  have hBridge1 : q11EdgeS005G014082P00LogP5 = N3.frac (12961430427451874072411610949510006232667286425268175380691566479911712143561343257759064948754125223359226502812249) (535575547649117935464060440501451345860834343772895117221796240457981250449984899577437098094214031867491207622085947265625) := by simp only [q11EdgeS005G014082P00LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G014082P00LogP4 = N3.frac (123061540245605089284476009072806183341050237504377060229431090337251808138425394771404495201) (152425136439291136862172701612239589720180586810473331301249413279900197618121594825640526750390625) := by simp only [q11EdgeS005G014082P00LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G014082P00LogY = N3.frac (-324537804107) (1874485451445) := by simp only [q11EdgeS005G014082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1874485451445 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1874485451445 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3513695707678965452588025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-324537804107 : Int) * (-324537804107 : Int) * (3513695707678965452588025 : Int) = (105324786294593506067449 : Int) * 1874485451445 * 1874485451445 := by decide +kernel
  have hBridge8 : (q11EdgeS005G014082P00LogY * q11EdgeS005G014082P00LogY) = N3.frac (105324786294593506067449) (3513695707678965452588025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G014082P00LogY ^ 2) = (q11EdgeS005G014082P00LogY * q11EdgeS005G014082P00LogY) := pow_two q11EdgeS005G014082P00LogY
  have hBridge10 : (q11EdgeS005G014082P00LogY ^ 2) = N3.frac (105324786294593506067449) (3513695707678965452588025) := hBridge9.trans hBridge8
  have hInt11 : (152425136439291136862172701612239589720180586810473331301249413279900197618121594825640526750390625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3513695707678965452588025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (535575547649117935464060440501451345860834343772895117221796240457981250449984899577437098094214031867491207622085947265625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (123061540245605089284476009072806183341050237504377060229431090337251808138425394771404495201 : Int) * (105324786294593506067449 : Int) * (535575547649117935464060440501451345860834343772895117221796240457981250449984899577437098094214031867491207622085947265625 : Int) = (12961430427451874072411610949510006232667286425268175380691566479911712143561343257759064948754125223359226502812249 : Int) * 152425136439291136862172701612239589720180586810473331301249413279900197618121594825640526750390625 * 3513695707678965452588025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G014082P00LogP4 * (q11EdgeS005G014082P00LogY ^ 2)) = N3.frac (12961430427451874072411610949510006232667286425268175380691566479911712143561343257759064948754125223359226502812249) (535575547649117935464060440501451345860834343772895117221796240457981250449984899577437098094214031867491207622085947265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (535575547649117935464060440501451345860834343772895117221796240457981250449984899577437098094214031867491207622085947265625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (535575547649117935464060440501451345860834343772895117221796240457981250449984899577437098094214031867491207622085947265625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (12961430427451874072411610949510006232667286425268175380691566479911712143561343257759064948754125223359226502812249 : Int) * 535575547649117935464060440501451345860834343772895117221796240457981250449984899577437098094214031867491207622085947265625 = (12961430427451874072411610949510006232667286425268175380691566479911712143561343257759064948754125223359226502812249 : Int) * 535575547649117935464060440501451345860834343772895117221796240457981250449984899577437098094214031867491207622085947265625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G014082P00LogP4 * (q11EdgeS005G014082P00LogY ^ 2)) = q11EdgeS005G014082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G014082P00LogY ^ 2) 4 q11EdgeS005G014082P00LogP4 q11EdgeS005G014082P00LogP5 q11EdgeS005G014082P00LogP4_exact hBridge19
theorem q11EdgeS005G014082P00LogP6_exact : (q11EdgeS005G014082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G014082P00LogP6 := by
  have hBridge1 : q11EdgeS005G014082P00LogP6 = N3.frac (1365159889843610395248063177335834010348580617038883614494942349220200815615735074834092864031402893695291985775173149205649761043177382801) (1881849502912516926281434930438513721962227013377259403310191450536094953551404420874670471166799284195093867420472849270291898901905331328369140625) := by simp only [q11EdgeS005G014082P00LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G014082P00LogP5 = N3.frac (12961430427451874072411610949510006232667286425268175380691566479911712143561343257759064948754125223359226502812249) (535575547649117935464060440501451345860834343772895117221796240457981250449984899577437098094214031867491207622085947265625) := by simp only [q11EdgeS005G014082P00LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G014082P00LogY = N3.frac (-324537804107) (1874485451445) := by simp only [q11EdgeS005G014082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1874485451445 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1874485451445 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3513695707678965452588025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-324537804107 : Int) * (-324537804107 : Int) * (3513695707678965452588025 : Int) = (105324786294593506067449 : Int) * 1874485451445 * 1874485451445 := by decide +kernel
  have hBridge8 : (q11EdgeS005G014082P00LogY * q11EdgeS005G014082P00LogY) = N3.frac (105324786294593506067449) (3513695707678965452588025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G014082P00LogY ^ 2) = (q11EdgeS005G014082P00LogY * q11EdgeS005G014082P00LogY) := pow_two q11EdgeS005G014082P00LogY
  have hBridge10 : (q11EdgeS005G014082P00LogY ^ 2) = N3.frac (105324786294593506067449) (3513695707678965452588025) := hBridge9.trans hBridge8
  have hInt11 : (535575547649117935464060440501451345860834343772895117221796240457981250449984899577437098094214031867491207622085947265625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3513695707678965452588025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1881849502912516926281434930438513721962227013377259403310191450536094953551404420874670471166799284195093867420472849270291898901905331328369140625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (12961430427451874072411610949510006232667286425268175380691566479911712143561343257759064948754125223359226502812249 : Int) * (105324786294593506067449 : Int) * (1881849502912516926281434930438513721962227013377259403310191450536094953551404420874670471166799284195093867420472849270291898901905331328369140625 : Int) = (1365159889843610395248063177335834010348580617038883614494942349220200815615735074834092864031402893695291985775173149205649761043177382801 : Int) * 535575547649117935464060440501451345860834343772895117221796240457981250449984899577437098094214031867491207622085947265625 * 3513695707678965452588025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G014082P00LogP5 * (q11EdgeS005G014082P00LogY ^ 2)) = N3.frac (1365159889843610395248063177335834010348580617038883614494942349220200815615735074834092864031402893695291985775173149205649761043177382801) (1881849502912516926281434930438513721962227013377259403310191450536094953551404420874670471166799284195093867420472849270291898901905331328369140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1881849502912516926281434930438513721962227013377259403310191450536094953551404420874670471166799284195093867420472849270291898901905331328369140625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1881849502912516926281434930438513721962227013377259403310191450536094953551404420874670471166799284195093867420472849270291898901905331328369140625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1365159889843610395248063177335834010348580617038883614494942349220200815615735074834092864031402893695291985775173149205649761043177382801 : Int) * 1881849502912516926281434930438513721962227013377259403310191450536094953551404420874670471166799284195093867420472849270291898901905331328369140625 = (1365159889843610395248063177335834010348580617038883614494942349220200815615735074834092864031402893695291985775173149205649761043177382801 : Int) * 1881849502912516926281434930438513721962227013377259403310191450536094953551404420874670471166799284195093867420472849270291898901905331328369140625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G014082P00LogP5 * (q11EdgeS005G014082P00LogY ^ 2)) = q11EdgeS005G014082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G014082P00LogY ^ 2) 5 q11EdgeS005G014082P00LogP5 q11EdgeS005G014082P00LogP6 q11EdgeS005G014082P00LogP5_exact hBridge19
def q11EdgeS005G014082P00LogPositive : QI := ⟨((377522867447 : Rat) / 1099511627776), ((377522868019 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G014082P00LogPositive_exact : logPos q11EdgeS005G014082P00LogArgument q11EdgeS005G014082P00LogK = q11EdgeS005G014082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G014082P00LogArgument q11EdgeS005G014082P00LogK q11EdgeS005G014082P00LogDown q11EdgeS005G014082P00LogUp q11EdgeS005G014082P00LogY q11EdgeS005G014082P00LogH0 q11EdgeS005G014082P00LogP6 q11EdgeS005G014082P00LogPositive
    q11EdgeS005G014082P00LogDown_exact q11EdgeS005G014082P00LogUp_exact q11EdgeS005G014082P00LogY_exact q11EdgeS005G014082P00LogH0_exact q11EdgeS005G014082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G014082P00LogDown = N3.frac (774973823669) (1099511627776) := by simp only [q11EdgeS005G014082P00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G014082P00LogUp = N3.frac (387486911835) (549755813888) := by simp only [q11EdgeS005G014082P00LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G014082P00LogY = N3.frac (-324537804107) (1874485451445) := by simp only [q11EdgeS005G014082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G014082P00LogH0 = N3.frac (1262392332720352974133581417232975958018519648422940071156251910020831371365876679658670674062265592979143193627357158366396) (1249676277847941849416141027836719807008613468803421940184191227735289584383298099014019895553166074357479484451533876953125) := by simp only [q11EdgeS005G014082P00LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G014082P00LogP6 = N3.frac (1365159889843610395248063177335834010348580617038883614494942349220200815615735074834092864031402893695291985775173149205649761043177382801) (1881849502912516926281434930438513721962227013377259403310191450536094953551404420874670471166799284195093867420472849270291898901905331328369140625) := by simp only [q11EdgeS005G014082P00LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (774973823669 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G014082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1874485451445 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-324537804107 : Int) * 1 < (0 : Int) * 1874485451445 := by decide +kernel
  have hBridge16 : q11EdgeS005G014082P00LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G014082P00LogY) = N3.frac (324537804107) (1874485451445) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-324537804107) (1874485451445))
  have hInt18 : (1874485451445 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1249676277847941849416141027836719807008613468803421940184191227735289584383298099014019895553166074357479484451533876953125 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2342500001841906530666923324234300039188514093073489799506981479973593101540532959048305393300188256891038369724459337563189596728515625 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-324537804107 : Int) * (1262392332720352974133581417232975958018519648422940071156251910020831371365876679658670674062265592979143193627357158366396 : Int) * (2342500001841906530666923324234300039188514093073489799506981479973593101540532959048305393300188256891038369724459337563189596728515625 : Int) = (-409694035582576679931259084036290985444054985538014636297908323362685161889619054887385254842845196934871368310137608218037601179588372 : Int) * 1874485451445 * 1249676277847941849416141027836719807008613468803421940184191227735289584383298099014019895553166074357479484451533876953125 := by decide +kernel
  have hBridge22 : (q11EdgeS005G014082P00LogY * q11EdgeS005G014082P00LogH0) = N3.frac (-409694035582576679931259084036290985444054985538014636297908323362685161889619054887385254842845196934871368310137608218037601179588372) (2342500001841906530666923324234300039188514093073489799506981479973593101540532959048305393300188256891038369724459337563189596728515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2342500001841906530666923324234300039188514093073489799506981479973593101540532959048305393300188256891038369724459337563189596728515625 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2342500001841906530666923324234300039188514093073489799506981479973593101540532959048305393300188256891038369724459337563189596728515625 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-409694035582576679931259084036290985444054985538014636297908323362685161889619054887385254842845196934871368310137608218037601179588372 : Int) * (2342500001841906530666923324234300039188514093073489799506981479973593101540532959048305393300188256891038369724459337563189596728515625 : Int) = (-819388071165153359862518168072581970888109971076029272595816646725370323779238109774770509685690393869742736620275216436075202359176744 : Int) * 1 * 2342500001841906530666923324234300039188514093073489799506981479973593101540532959048305393300188256891038369724459337563189596728515625 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G014082P00LogY * q11EdgeS005G014082P00LogH0)) = N3.frac (-819388071165153359862518168072581970888109971076029272595816646725370323779238109774770509685690393869742736620275216436075202359176744) (2342500001841906530666923324234300039188514093073489799506981479973593101540532959048305393300188256891038369724459337563189596728515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1874485451445 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1881849502912516926281434930438513721962227013377259403310191450536094953551404420874670471166799284195093867420472849270291898901905331328369140625 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (3527499515018518132901859340705429565927192314408046146710775548527531336275190621877025459910708612130143381525816026499788548940064314765710330100059814453125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (324537804107 : Int) * (1365159889843610395248063177335834010348580617038883614494942349220200815615735074834092864031402893695291985775173149205649761043177382801 : Int) * (3527499515018518132901859340705429565927192314408046146710775548527531336275190621877025459910708612130143381525816026499788548940064314765710330100059814453125 : Int) = (443045992904799329318644771117376900201975867078062396882931705873483916505501056303315815432070018610475615827670174040909444807082061428323888963707 : Int) * 1874485451445 * 1881849502912516926281434930438513721962227013377259403310191450536094953551404420874670471166799284195093867420472849270291898901905331328369140625 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G014082P00LogY) * q11EdgeS005G014082P00LogP6) = N3.frac (443045992904799329318644771117376900201975867078062396882931705873483916505501056303315815432070018610475615827670174040909444807082061428323888963707) (3527499515018518132901859340705429565927192314408046146710775548527531336275190621877025459910708612130143381525816026499788548940064314765710330100059814453125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1874485451445 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1874485451445 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (3513695707678965452588025 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-324537804107 : Int) * (-324537804107 : Int) * (3513695707678965452588025 : Int) = (105324786294593506067449 : Int) * 1874485451445 * 1874485451445 := by decide +kernel
  have hBridge37 : (q11EdgeS005G014082P00LogY * q11EdgeS005G014082P00LogY) = N3.frac (105324786294593506067449) (3513695707678965452588025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G014082P00LogY ^ 2) = (q11EdgeS005G014082P00LogY * q11EdgeS005G014082P00LogY) := pow_two q11EdgeS005G014082P00LogY
  have hBridge39 : (q11EdgeS005G014082P00LogY ^ 2) = N3.frac (105324786294593506067449) (3513695707678965452588025) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (3513695707678965452588025 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (3513695707678965452588025 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 3513695707678965452588025 - (105324786294593506067449 : Int) * 1) * (3513695707678965452588025 : Int) = (3408370921384371946520576 : Int) * 1 * 3513695707678965452588025 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G014082P00LogY ^ 2)) = N3.frac (3408370921384371946520576) (3513695707678965452588025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3527499515018518132901859340705429565927192314408046146710775548527531336275190621877025459910708612130143381525816026499788548940064314765710330100059814453125 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (3513695707678965452588025 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (3421760952694625118753241145724963931901349863347598806557170623110433677037932531613873453125398492711876741037552479463542370528815835050113027276800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (3408370921384371946520576 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (443045992904799329318644771117376900201975867078062396882931705873483916505501056303315815432070018610475615827670174040909444807082061428323888963707 : Int) * 3513695707678965452588025 * (3421760952694625118753241145724963931901349863347598806557170623110433677037932531613873453125398492711876741037552479463542370528815835050113027276800000000000 : Int) = (443045992904799329318644771117376900201975867078062396882931705873483916505501056303315815432070018610475615827670174040909444807082061428323888963707 : Int) * 3527499515018518132901859340705429565927192314408046146710775548527531336275190621877025459910708612130143381525816026499788548940064314765710330100059814453125 * (3408370921384371946520576 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G014082P00LogY) * q11EdgeS005G014082P00LogP6) / ((1 : Rat) - (q11EdgeS005G014082P00LogY ^ 2))) = N3.frac (443045992904799329318644771117376900201975867078062396882931705873483916505501056303315815432070018610475615827670174040909444807082061428323888963707) (3421760952694625118753241145724963931901349863347598806557170623110433677037932531613873453125398492711876741037552479463542370528815835050113027276800000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (3421760952694625118753241145724963931901349863347598806557170623110433677037932531613873453125398492711876741037552479463542370528815835050113027276800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (1710880476347312559376620572862481965950674931673799403278585311555216838518966265806936726562699246355938370518776239731771185264407917525056513638400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (443045992904799329318644771117376900201975867078062396882931705873483916505501056303315815432070018610475615827670174040909444807082061428323888963707 : Int) * (1710880476347312559376620572862481965950674931673799403278585311555216838518966265806936726562699246355938370518776239731771185264407917525056513638400000000000 : Int) = (443045992904799329318644771117376900201975867078062396882931705873483916505501056303315815432070018610475615827670174040909444807082061428323888963707 : Int) * 1 * 3421760952694625118753241145724963931901349863347598806557170623110433677037932531613873453125398492711876741037552479463542370528815835050113027276800000000000 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G014082P00LogY) * q11EdgeS005G014082P00LogP6) / ((1 : Rat) - (q11EdgeS005G014082P00LogY ^ 2)))) = N3.frac (443045992904799329318644771117376900201975867078062396882931705873483916505501056303315815432070018610475615827670174040909444807082061428323888963707) (1710880476347312559376620572862481965950674931673799403278585311555216838518966265806936726562699246355938370518776239731771185264407917525056513638400000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS005G014082P00LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS005G014082P00LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS005G014082P00LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G014082P00LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((387486911835 : Int) * 1099511627776 - (774973823669 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge71 : (q11EdgeS005G014082P00LogUp - q11EdgeS005G014082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (774973823669 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (774973823669 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 1099511627776 * (774973823669 : Int) = (1 : Int) * 1099511627776 * (774973823669 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G014082P00LogUp - q11EdgeS005G014082P00LogDown) / q11EdgeS005G014082P00LogDown) = N3.frac (1) (774973823669) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (2342500001841906530666923324234300039188514093073489799506981479973593101540532959048305393300188256891038369724459337563189596728515625 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (1710880476347312559376620572862481965950674931673799403278585311555216838518966265806936726562699246355938370518776239731771185264407917525056513638400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (2395232666886237583127268802007474752330944904343319164590019436177303573926552772129711417187778944898313718726286735624479659370171084535079119093760000000000 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-819388071165153359862518168072581970888109971076029272595816646725370323779238109774770509685690393869742736620275216436075202359176744 : Int) * 1710880476347312559376620572862481965950674931673799403278585311555216838518966265806936726562699246355938370518776239731771185264407917525056513638400000000000 - (443045992904799329318644771117376900201975867078062396882931705873483916505501056303315815432070018610475615827670174040909444807082061428323888963707 : Int) * 2342500001841906530666923324234300039188514093073489799506981479973593101540532959048305393300188256891038369724459337563189596728515625) * (2395232666886237583127268802007474752330944904343319164590019436177303573926552772129711417187778944898313718726286735624479659370171084535079119093760000000000 : Int) = (-837833543146825516505822780270035964509359529079672172743860195649097072752089971857316240719916184310921846997525456776018989041118346616003305377419829554553 : Int) * 2342500001841906530666923324234300039188514093073489799506981479973593101540532959048305393300188256891038369724459337563189596728515625 * 1710880476347312559376620572862481965950674931673799403278585311555216838518966265806936726562699246355938370518776239731771185264407917525056513638400000000000 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G014082P00LogY * q11EdgeS005G014082P00LogH0)) - ((2 : Rat) * (((-q11EdgeS005G014082P00LogY) * q11EdgeS005G014082P00LogP6) / ((1 : Rat) - (q11EdgeS005G014082P00LogY ^ 2))))) = N3.frac (-837833543146825516505822780270035964509359529079672172743860195649097072752089971857316240719916184310921846997525456776018989041118346616003305377419829554553) (2395232666886237583127268802007474752330944904343319164590019436177303573926552772129711417187778944898313718726286735624479659370171084535079119093760000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G014082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (2395232666886237583127268802007474752330944904343319164590019436177303573926552772129711417187778944898313718726286735624479659370171084535079119093760000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (116954720062804569488636171973021228141159419157388631083497042782094901070632459576646065292372018793862974547181969512914045867684134987064410112000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-837833543146825516505822780270035964509359529079672172743860195649097072752089971857316240719916184310921846997525456776018989041118346616003305377419829554553 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 2395232666886237583127268802007474752330944904343319164590019436177303573926552772129711417187778944898313718726286735624479659370171084535079119093760000000000) * (116954720062804569488636171973021228141159419157388631083497042782094901070632459576646065292372018793862974547181969512914045867684134987064410112000000000000000000000 : Int) = (40156993490744567472372049041337709317394517531349396703035495580836682747039342902373991598630208758049225936767453844102595660614670719369219158668232957704015421579 : Int) * 2395232666886237583127268802007474752330944904343319164590019436177303573926552772129711417187778944898313718726286735624479659370171084535079119093760000000000 * 1000000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G014082P00LogY * q11EdgeS005G014082P00LogH0)) - ((2 : Rat) * (((-q11EdgeS005G014082P00LogY) * q11EdgeS005G014082P00LogP6) / ((1 : Rat) - (q11EdgeS005G014082P00LogY ^ 2))))) + ((q11EdgeS005G014082P00LogK : Rat) * L2.lo)) = N3.frac (40156993490744567472372049041337709317394517531349396703035495580836682747039342902373991598630208758049225936767453844102595660614670719369219158668232957704015421579) (116954720062804569488636171973021228141159419157388631083497042782094901070632459576646065292372018793862974547181969512914045867684134987064410112000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (2342500001841906530666923324234300039188514093073489799506981479973593101540532959048305393300188256891038369724459337563189596728515625 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (1710880476347312559376620572862481965950674931673799403278585311555216838518966265806936726562699246355938370518776239731771185264407917525056513638400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (11976163334431187915636344010037373761654724521716595822950097180886517869632763860648557085938894724491568593631433678122398296850855422675395595468800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-819388071165153359862518168072581970888109971076029272595816646725370323779238109774770509685690393869742736620275216436075202359176744 : Int) * 1710880476347312559376620572862481965950674931673799403278585311555216838518966265806936726562699246355938370518776239731771185264407917525056513638400000000000 + (443045992904799329318644771117376900201975867078062396882931705873483916505501056303315815432070018610475615827670174040909444807082061428323888963707 : Int) * 2342500001841906530666923324234300039188514093073489799506981479973593101540532959048305393300188256891038369724459337563189596728515625) * (11976163334431187915636344010037373761654724521716595822950097180886517869632763860648557085938894724491568593631433678122398296850855422675395595468800000000000 : Int) = (-4189167709531483681861923290889153026903521042570698724626427421884441481531675028209566415353159505505628974440968662292712508632859505780867666890564702280867 : Int) * 2342500001841906530666923324234300039188514093073489799506981479973593101540532959048305393300188256891038369724459337563189596728515625 * 1710880476347312559376620572862481965950674931673799403278585311555216838518966265806936726562699246355938370518776239731771185264407917525056513638400000000000 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G014082P00LogY * q11EdgeS005G014082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G014082P00LogY) * q11EdgeS005G014082P00LogP6) / ((1 : Rat) - (q11EdgeS005G014082P00LogY ^ 2))))) = N3.frac (-4189167709531483681861923290889153026903521042570698724626427421884441481531675028209566415353159505505628974440968662292712508632859505780867666890564702280867) (11976163334431187915636344010037373761654724521716595822950097180886517869632763860648557085938894724491568593631433678122398296850855422675395595468800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (11976163334431187915636344010037373761654724521716595822950097180886517869632763860648557085938894724491568593631433678122398296850855422675395595468800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (774973823669 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (11976163334431187915636344010037373761654724521716595822950097180886517869632763860648557085938894724491568593631433678122398296850855422675395595468800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-4189167709531483681861923290889153026903521042570698724626427421884441481531675028209566415353159505505628974440968662292712508632859505780867666890564702280867 : Int) * 774973823669 + (1 : Int) * 11976163334431187915636344010037373761654724521716595822950097180886517869632763860648557085938894724491568593631433678122398296850855422675395595468800000000000) * (11976163334431187915636344010037373761654724521716595822950097180886517869632763860648557085938894724491568593631433678122398296850855422675395595468800000000000 : Int) = (-4189167709516030045921380425002684024540857224981297862302839727066948362995742722830144520270884824240817875191319628410936827015785754252322791575364702280867 : Int) * 11976163334431187915636344010037373761654724521716595822950097180886517869632763860648557085938894724491568593631433678122398296850855422675395595468800000000000 * 774973823669 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G014082P00LogY * q11EdgeS005G014082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G014082P00LogY) * q11EdgeS005G014082P00LogP6) / ((1 : Rat) - (q11EdgeS005G014082P00LogY ^ 2))))) + ((q11EdgeS005G014082P00LogUp - q11EdgeS005G014082P00LogDown) / q11EdgeS005G014082P00LogDown)) = N3.frac (-4189167709516030045921380425002684024540857224981297862302839727066948362995742722830144520270884824240817875191319628410936827015785754252322791575364702280867) (11976163334431187915636344010037373761654724521716595822950097180886517869632763860648557085938894724491568593631433678122398296850855422675395595468800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G014082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (11976163334431187915636344010037373761654724521716595822950097180886517869632763860648557085938894724491568593631433678122398296850855422675395595468800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (116954720062804569488636171973021228141159419157388631083497042782094901070632459576646065292372018793862974547181969512914045867684134987064410112000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-4189167709516030045921380425002684024540857224981297862302839727066948362995742722830144520270884824240817875191319628410936827015785754252322791575364702280867 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 11976163334431187915636344010037373761654724521716595822950097180886517869632763860648557085938894724491568593631433678122398296850855422675395595468800000000000) * (116954720062804569488636171973021228141159419157388631083497042782094901070632459576646065292372018793862974547181969512914045867684134987064410112000000000000000000000 : Int) = (40156993551468176228423900991356527539284915621457798804384284406034471776215683074613475985332639042955865750070642810837455883109176700871329838439573786947896237941 : Int) * 11976163334431187915636344010037373761654724521716595822950097180886517869632763860648557085938894724491568593631433678122398296850855422675395595468800000000000 * 500000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G014082P00LogY * q11EdgeS005G014082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G014082P00LogY) * q11EdgeS005G014082P00LogP6) / ((1 : Rat) - (q11EdgeS005G014082P00LogY ^ 2))))) + ((q11EdgeS005G014082P00LogUp - q11EdgeS005G014082P00LogDown) / q11EdgeS005G014082P00LogDown)) + ((q11EdgeS005G014082P00LogK : Rat) * L2.hi)) = N3.frac (40156993551468176228423900991356527539284915621457798804384284406034471776215683074613475985332639042955865750070642810837455883109176700871329838439573786947896237941) (116954720062804569488636171973021228141159419157388631083497042782094901070632459576646065292372018793862974547181969512914045867684134987064410112000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (116954720062804569488636171973021228141159419157388631083497042782094901070632459576646065292372018793862974547181969512914045867684134987064410112000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (377522867447 : Int) * 116954720062804569488636171973021228141159419157388631083497042782094901070632459576646065292372018793862974547181969512914045867684134987064410112000000000000000000000 ≤ (40156993490744567472372049041337709317394517531349396703035495580836682747039342902373991598630208758049225936767453844102595660614670719369219158668232957704015421579 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (40156993490744567472372049041337709317394517531349396703035495580836682747039342902373991598630208758049225936767453844102595660614670719369219158668232957704015421579 : Int) * 1099511627776 < ((377522867447 : Int)+1) * 116954720062804569488636171973021228141159419157388631083497042782094901070632459576646065292372018793862974547181969512914045867684134987064410112000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G014082P00LogY * q11EdgeS005G014082P00LogH0)) - ((2 : Rat) * (((-q11EdgeS005G014082P00LogY) * q11EdgeS005G014082P00LogP6) / ((1 : Rat) - (q11EdgeS005G014082P00LogY ^ 2))))) + ((q11EdgeS005G014082P00LogK : Rat) * L2.lo))) = N3.frac (377522867447) 1099511627776 := root129_rdn_cert (377522867447 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (116954720062804569488636171973021228141159419157388631083497042782094901070632459576646065292372018793862974547181969512914045867684134987064410112000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((377522868019 : Int)-1) * 116954720062804569488636171973021228141159419157388631083497042782094901070632459576646065292372018793862974547181969512914045867684134987064410112000000000000000000000 < (40156993551468176228423900991356527539284915621457798804384284406034471776215683074613475985332639042955865750070642810837455883109176700871329838439573786947896237941 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (40156993551468176228423900991356527539284915621457798804384284406034471776215683074613475985332639042955865750070642810837455883109176700871329838439573786947896237941 : Int) * 1099511627776 ≤ (377522868019 : Int) * 116954720062804569488636171973021228141159419157388631083497042782094901070632459576646065292372018793862974547181969512914045867684134987064410112000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G014082P00LogY * q11EdgeS005G014082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G014082P00LogY) * q11EdgeS005G014082P00LogP6) / ((1 : Rat) - (q11EdgeS005G014082P00LogY ^ 2))))) + ((q11EdgeS005G014082P00LogUp - q11EdgeS005G014082P00LogDown) / q11EdgeS005G014082P00LogDown)) + ((q11EdgeS005G014082P00LogK : Rat) * L2.hi))) = N3.frac (377522868019) 1099511627776 := root129_rup_cert (377522868019 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G014082P00LogPositive.lo = N3.frac (377522867447) (1099511627776) := by simp only [q11EdgeS005G014082P00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G014082P00LogPositive.hi = N3.frac (377522868019) (1099511627776) := by simp only [q11EdgeS005G014082P00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (377522867447 : Int) * 1099511627776 = (377522867447 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G014082P00LogY * q11EdgeS005G014082P00LogH0)) - ((2 : Rat) * (((-q11EdgeS005G014082P00LogY) * q11EdgeS005G014082P00LogP6) / ((1 : Rat) - (q11EdgeS005G014082P00LogY ^ 2))))) + ((q11EdgeS005G014082P00LogK : Rat) * L2.lo))) = q11EdgeS005G014082P00LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (377522868019 : Int) * 1099511627776 = (377522868019 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G014082P00LogY * q11EdgeS005G014082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G014082P00LogY) * q11EdgeS005G014082P00LogP6) / ((1 : Rat) - (q11EdgeS005G014082P00LogY ^ 2))))) + ((q11EdgeS005G014082P00LogUp - q11EdgeS005G014082P00LogDown) / q11EdgeS005G014082P00LogDown)) + ((q11EdgeS005G014082P00LogK : Rat) * L2.hi))) = q11EdgeS005G014082P00LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G014082P00LogValue : QI := ⟨((377522867447 : Rat) / 1099511627776), ((377522868019 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G014082P00LogValue_exact : logI q11EdgeS005G014082P00LogArgument = q11EdgeS005G014082P00LogValue := by
  refine q11LogI082_exact q11EdgeS005G014082P00LogArgument q11EdgeS005G014082P00LogK q11EdgeS005G014082P00LogPositive q11EdgeS005G014082P00LogValue q11EdgeS005G014082P00LogK_exact q11EdgeS005G014082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G014082P00LogArgument = N3.frac (73064454797536286846449677316876318884001) (51830923299199166392004419872000025000000) := by simp only [q11EdgeS005G014082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (51830923299199166392004419872000025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 51830923299199166392004419872000025000000 < (73064454797536286846449677316876318884001 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G014082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G014082P00LogPositive.lo = N3.frac (377522867447) (1099511627776) := by simp only [q11EdgeS005G014082P00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G014082P00LogPositive.hi = N3.frac (377522868019) (1099511627776) := by simp only [q11EdgeS005G014082P00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G014082P00LogValue.lo = N3.frac (377522867447) (1099511627776) := by simp only [q11EdgeS005G014082P00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G014082P00LogValue.hi = N3.frac (377522868019) (1099511627776) := by simp only [q11EdgeS005G014082P00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (377522867447 : Int) * 1099511627776 = (377522867447 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G014082P00LogPositive.lo = q11EdgeS005G014082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (377522868019 : Int) * 1099511627776 = (377522868019 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G014082P00LogPositive.hi = q11EdgeS005G014082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G014082P00AtanMagnitude : Rat := ((108623218993522557999 : Rat) / 247518587368750000000)
def q11EdgeS005G014082P00AtanReduced : Rat := ((108623218993522557999 : Rat) / 247518587368750000000)
def q11EdgeS005G014082P00AtanRatio : Rat := ((-30272149381704884002 : Rat) / 603660393731022557999)
def q11EdgeS005G014082P00AtanDown : Rat := ((-55137922893 : Rat) / 1099511627776)
def q11EdgeS005G014082P00AtanUp : Rat := ((-13784480723 : Rat) / 274877906944)
def q11EdgeS005G014082P00AtanIndex : Nat := 2
theorem q11EdgeS005G014082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G014082P00AtanArgument = q11EdgeS005G014082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS005G014082P00AtanArgument = N3.frac (108623218993522557999) (247518587368750000000) := by simp only [q11EdgeS005G014082P00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (247518587368750000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 247518587368750000000 ≤ (108623218993522557999 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G014082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G014082P00AtanMagnitude = N3.frac (108623218993522557999) (247518587368750000000) := by simp only [q11EdgeS005G014082P00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (247518587368750000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (247518587368750000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (108623218993522557999 : Int) * 247518587368750000000 = (108623218993522557999 : Int) * 247518587368750000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G014082P00AtanArgument = q11EdgeS005G014082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G014082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS005G014082P00AtanMagnitude = q11EdgeS005G014082P00AtanReduced := by
  have hBridge1 : q11EdgeS005G014082P00AtanMagnitude = N3.frac (108623218993522557999) (247518587368750000000) := by simp only [q11EdgeS005G014082P00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (247518587368750000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (108623218993522557999 : Int) * 1 ≤ (1 : Int) * 247518587368750000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G014082P00AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G014082P00AtanReduced = N3.frac (108623218993522557999) (247518587368750000000) := by simp only [q11EdgeS005G014082P00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (247518587368750000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (247518587368750000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (108623218993522557999 : Int) * 247518587368750000000 = (108623218993522557999 : Int) * 247518587368750000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G014082P00AtanMagnitude = q11EdgeS005G014082P00AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G014082P00AtanIndex_exact : atIdx q11EdgeS005G014082P00AtanReduced = q11EdgeS005G014082P00AtanIndex := by
  have hBridge1 : q11EdgeS005G014082P00AtanReduced = N3.frac (108623218993522557999) (247518587368750000000) := by simp only [q11EdgeS005G014082P00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt12 : (1 : Int) * 247518587368750000000 ≤ (108623218993522557999 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G014082P00AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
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
  have hInt24 : (3 : Int) * 247518587368750000000 ≤ (108623218993522557999 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G014082P00AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (247518587368750000000 : Int) := by decide +kernel
  have hInt35 : 0 < (8 : Int) := by decide +kernel
  have hInt36 : (108623218993522557999 : Int) * 8 < (5 : Int) * 247518587368750000000 := by decide +kernel
  have hBridge37 : q11EdgeS005G014082P00AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS005G014082P00AtanIndex]
theorem q11EdgeS005G014082P00AtanRatio_exact : (q11EdgeS005G014082P00AtanReduced - (q11EdgeS005G014082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS005G014082P00AtanReduced * ((q11EdgeS005G014082P00AtanIndex : Rat) / 4)) = q11EdgeS005G014082P00AtanRatio := by
  have hBridge1 : q11EdgeS005G014082P00AtanReduced = N3.frac (108623218993522557999) (247518587368750000000) := by simp only [q11EdgeS005G014082P00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS005G014082P00AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS005G014082P00AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G014082P00AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G014082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (247518587368750000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (247518587368750000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((108623218993522557999 : Int) * 2 - (1 : Int) * 247518587368750000000) * (247518587368750000000 : Int) = (-15136074690852442001 : Int) * 247518587368750000000 * 2 := by decide +kernel
  have hBridge16 : (q11EdgeS005G014082P00AtanReduced - ((q11EdgeS005G014082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (-15136074690852442001) (247518587368750000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (247518587368750000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (495037174737500000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (108623218993522557999 : Int) * (1 : Int) * (495037174737500000000 : Int) = (108623218993522557999 : Int) * 247518587368750000000 * 2 := by decide +kernel
  have hBridge22 : (q11EdgeS005G014082P00AtanReduced * ((q11EdgeS005G014082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (108623218993522557999) (495037174737500000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (495037174737500000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (495037174737500000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 495037174737500000000 + (108623218993522557999 : Int) * 1) * (495037174737500000000 : Int) = (603660393731022557999 : Int) * 1 * 495037174737500000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G014082P00AtanReduced * ((q11EdgeS005G014082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (603660393731022557999) (495037174737500000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (247518587368750000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (495037174737500000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (603660393731022557999 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (603660393731022557999 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-15136074690852442001 : Int) * 495037174737500000000 * (603660393731022557999 : Int) = (-30272149381704884002 : Int) * 247518587368750000000 * (603660393731022557999 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G014082P00AtanReduced - ((q11EdgeS005G014082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G014082P00AtanReduced * ((q11EdgeS005G014082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-30272149381704884002) (603660393731022557999) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G014082P00AtanRatio = N3.frac (-30272149381704884002) (603660393731022557999) := by simp only [q11EdgeS005G014082P00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (603660393731022557999 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (603660393731022557999 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-30272149381704884002 : Int) * 603660393731022557999 = (-30272149381704884002 : Int) * 603660393731022557999 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G014082P00AtanReduced - ((q11EdgeS005G014082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G014082P00AtanReduced * ((q11EdgeS005G014082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G014082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G014082P00AtanDown_exact : rdn q11EdgeS005G014082P00AtanRatio = q11EdgeS005G014082P00AtanDown := by
  have hBridge1 : q11EdgeS005G014082P00AtanRatio = N3.frac (-30272149381704884002) (603660393731022557999) := by simp only [q11EdgeS005G014082P00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (603660393731022557999 : Nat) := by decide +kernel
  have hInt3 : (-55137922893 : Int) * 603660393731022557999 ≤ (-30272149381704884002 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-30272149381704884002 : Int) * 1099511627776 < ((-55137922893 : Int)+1) * 603660393731022557999 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G014082P00AtanRatio) = N3.frac (-55137922893) 1099511627776 := root129_rdn_cert (-55137922893 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G014082P00AtanDown = N3.frac (-55137922893) (1099511627776) := by simp only [q11EdgeS005G014082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-55137922893 : Int) * 1099511627776 = (-55137922893 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G014082P00AtanRatio) = q11EdgeS005G014082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G014082P00AtanUp_exact : rup q11EdgeS005G014082P00AtanRatio = q11EdgeS005G014082P00AtanUp := by
  have hBridge1 : q11EdgeS005G014082P00AtanRatio = N3.frac (-30272149381704884002) (603660393731022557999) := by simp only [q11EdgeS005G014082P00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (603660393731022557999 : Nat) := by decide +kernel
  have hInt3 : ((-55137922892 : Int)-1) * 603660393731022557999 < (-30272149381704884002 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-30272149381704884002 : Int) * 1099511627776 ≤ (-55137922892 : Int) * 603660393731022557999 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G014082P00AtanRatio) = N3.frac (-55137922892) 1099511627776 := root129_rup_cert (-55137922892 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G014082P00AtanUp = N3.frac (-13784480723) (274877906944) := by simp only [q11EdgeS005G014082P00AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-55137922892 : Int) * 274877906944 = (-13784480723 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G014082P00AtanRatio) = q11EdgeS005G014082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G014082P00AtanH0 : Rat := ((993334086287727554462415128468016564707429432364336488821139487102742499249584734466876645768533019130106932937955917343237 : Rat) / (385 * 2 ^ 400))
def q11EdgeS005G014082P00AtanH1 : Rat := ((821116404899106452748084700993645212018565422010279789437530153631302186003765480657278234907135881 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS005G014082P00AtanH2 : Rat := ((135803322605243837225559639313101001527993636000152338161076110246338018357 : Rat) / (385 * 2 ^ 240))
def q11EdgeS005G014082P00AtanH3 : Rat := ((16045137921861152294145244646150916432021438510071 : Rat) / (77 * 2 ^ 160))
def q11EdgeS005G014082P00AtanH4 : Rat := ((13270822300892331200362895 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G014082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G014082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G014082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G014082P00AtanP1 : Rat := ((3040190540954413489449 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G014082P00AtanP2 : Rat := ((9242758525308689324653384333762216434323601 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G014082P00AtanP3 : Rat := ((28099747040969241280884567388711184777476450108249702564465185849 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G014082P00AtanP4 : Rat := ((85428585157166457399128410541119305055508540526209031022536750583839250356622385607201 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G014082P00AtanP5 : Rat := ((259719176521936071048685484667986943476913950033233130980123147865123958499458810035396924791535541071922249 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G014082P00AtanP6 : Rat := ((789595783766459631228103290785806044588517707231241422045475384228626053571098421429671140760246222236692733678680031546109850801 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G014082P00AtanH6_exact : hsum (-q11EdgeS005G014082P00AtanDown ^ 2) 6 0 = q11EdgeS005G014082P00AtanH6 := by
  have hBridge1 : q11EdgeS005G014082P00AtanDown = N3.frac (-55137922893) (1099511627776) := by simp only [q11EdgeS005G014082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-55137922893 : Int) * (-55137922893 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3040190540954413489449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G014082P00AtanDown * q11EdgeS005G014082P00AtanDown) = N3.frac (3040190540954413489449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082P00AtanDown ^ 2) = (q11EdgeS005G014082P00AtanDown * q11EdgeS005G014082P00AtanDown) := pow_two q11EdgeS005G014082P00AtanDown
  have hBridge8 : (q11EdgeS005G014082P00AtanDown ^ 2) = N3.frac (3040190540954413489449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G014082P00AtanDown ^ 2)) = N3.frac (-3040190540954413489449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3040190540954413489449) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G014082P00AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G014082P00AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G014082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G014082P00AtanH5_exact : hsum (-q11EdgeS005G014082P00AtanDown ^ 2) 5 1 = q11EdgeS005G014082P00AtanH5 := by
  have hBridge1 : q11EdgeS005G014082P00AtanDown = N3.frac (-55137922893) (1099511627776) := by simp only [q11EdgeS005G014082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-55137922893 : Int) * (-55137922893 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3040190540954413489449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G014082P00AtanDown * q11EdgeS005G014082P00AtanDown) = N3.frac (3040190540954413489449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082P00AtanDown ^ 2) = (q11EdgeS005G014082P00AtanDown * q11EdgeS005G014082P00AtanDown) := pow_two q11EdgeS005G014082P00AtanDown
  have hBridge8 : (q11EdgeS005G014082P00AtanDown ^ 2) = N3.frac (3040190540954413489449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G014082P00AtanDown ^ 2)) = N3.frac (-3040190540954413489449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3040190540954413489449) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G014082P00AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G014082P00AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G014082P00AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G014082P00AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-3040190540954413489449 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G014082P00AtanDown ^ 2)) * q11EdgeS005G014082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G014082P00AtanDown ^ 2)) * q11EdgeS005G014082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G014082P00AtanDown ^ 2)) * q11EdgeS005G014082P00AtanH6)) = q11EdgeS005G014082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G014082P00AtanDown ^ 2) 5 0 q11EdgeS005G014082P00AtanH6 q11EdgeS005G014082P00AtanH5 q11EdgeS005G014082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_b69deab38e942ffd : q11EdgeS005G014082P00AtanH4 = N3.frac (13270822300892331200362895) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G014082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082P00AtanH4_exact : hsum (-q11EdgeS005G014082P00AtanDown ^ 2) 4 2 = q11EdgeS005G014082P00AtanH4 := by
  have hBridge1 : q11EdgeS005G014082P00AtanDown = N3.frac (-55137922893) (1099511627776) := by simp only [q11EdgeS005G014082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-55137922893 : Int) * (-55137922893 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3040190540954413489449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G014082P00AtanDown * q11EdgeS005G014082P00AtanDown) = N3.frac (3040190540954413489449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082P00AtanDown ^ 2) = (q11EdgeS005G014082P00AtanDown * q11EdgeS005G014082P00AtanDown) := pow_two q11EdgeS005G014082P00AtanDown
  have hBridge8 : (q11EdgeS005G014082P00AtanDown ^ 2) = N3.frac (3040190540954413489449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G014082P00AtanDown ^ 2)) = N3.frac (-3040190540954413489449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3040190540954413489449) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G014082P00AtanH4 = N3.frac (13270822300892331200362895) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b69deab38e942ffd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G014082P00AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G014082P00AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3040190540954413489449 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-3040190540954413489449 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G014082P00AtanDown ^ 2)) * q11EdgeS005G014082P00AtanH5) = N3.frac (-3040190540954413489449) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-3040190540954413489449 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13270822300892331200362895 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G014082P00AtanDown ^ 2)) * q11EdgeS005G014082P00AtanH5)) = N3.frac (13270822300892331200362895) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13270822300892331200362895 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13270822300892331200362895 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G014082P00AtanDown ^ 2)) * q11EdgeS005G014082P00AtanH5)) = q11EdgeS005G014082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G014082P00AtanDown ^ 2) 4 1 q11EdgeS005G014082P00AtanH5 q11EdgeS005G014082P00AtanH4 q11EdgeS005G014082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_03fa77222538b5a9 : q11EdgeS005G014082P00AtanH3 = N3.frac (16045137921861152294145244646150916432021438510071) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G014082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082P00AtanH3_exact : hsum (-q11EdgeS005G014082P00AtanDown ^ 2) 3 3 = q11EdgeS005G014082P00AtanH3 := by
  have hBridge1 : q11EdgeS005G014082P00AtanDown = N3.frac (-55137922893) (1099511627776) := by simp only [q11EdgeS005G014082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-55137922893 : Int) * (-55137922893 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3040190540954413489449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G014082P00AtanDown * q11EdgeS005G014082P00AtanDown) = N3.frac (3040190540954413489449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082P00AtanDown ^ 2) = (q11EdgeS005G014082P00AtanDown * q11EdgeS005G014082P00AtanDown) := pow_two q11EdgeS005G014082P00AtanDown
  have hBridge8 : (q11EdgeS005G014082P00AtanDown ^ 2) = N3.frac (3040190540954413489449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G014082P00AtanDown ^ 2)) = N3.frac (-3040190540954413489449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3040190540954413489449) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G014082P00AtanH3 = N3.frac (16045137921861152294145244646150916432021438510071) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_03fa77222538b5a9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G014082P00AtanH4 = N3.frac (13270822300892331200362895) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b69deab38e942ffd
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3040190540954413489449 : Int) * (13270822300892331200362895 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-4482869825539972299326930532599540599117066095 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G014082P00AtanDown ^ 2)) * q11EdgeS005G014082P00AtanH4) = N3.frac (-4482869825539972299326930532599540599117066095) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-4482869825539972299326930532599540599117066095 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16045137921861152294145244646150916432021438510071 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G014082P00AtanDown ^ 2)) * q11EdgeS005G014082P00AtanH4)) = N3.frac (16045137921861152294145244646150916432021438510071) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16045137921861152294145244646150916432021438510071 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16045137921861152294145244646150916432021438510071 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G014082P00AtanDown ^ 2)) * q11EdgeS005G014082P00AtanH4)) = q11EdgeS005G014082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G014082P00AtanDown ^ 2) 3 2 q11EdgeS005G014082P00AtanH4 q11EdgeS005G014082P00AtanH3 q11EdgeS005G014082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_777974bf7fe0baed : q11EdgeS005G014082P00AtanH2 = N3.frac (135803322605243837225559639313101001527993636000152338161076110246338018357) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G014082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082P00AtanH2_exact : hsum (-q11EdgeS005G014082P00AtanDown ^ 2) 2 4 = q11EdgeS005G014082P00AtanH2 := by
  have hBridge1 : q11EdgeS005G014082P00AtanDown = N3.frac (-55137922893) (1099511627776) := by simp only [q11EdgeS005G014082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-55137922893 : Int) * (-55137922893 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3040190540954413489449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G014082P00AtanDown * q11EdgeS005G014082P00AtanDown) = N3.frac (3040190540954413489449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082P00AtanDown ^ 2) = (q11EdgeS005G014082P00AtanDown * q11EdgeS005G014082P00AtanDown) := pow_two q11EdgeS005G014082P00AtanDown
  have hBridge8 : (q11EdgeS005G014082P00AtanDown ^ 2) = N3.frac (3040190540954413489449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G014082P00AtanDown ^ 2)) = N3.frac (-3040190540954413489449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3040190540954413489449) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G014082P00AtanH2 = N3.frac (135803322605243837225559639313101001527993636000152338161076110246338018357) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_777974bf7fe0baed
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G014082P00AtanH3 = N3.frac (16045137921861152294145244646150916432021438510071) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_03fa77222538b5a9
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-3040190540954413489449 : Int) * (16045137921861152294145244646150916432021438510071 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-48780276538351230470853648820744838144524811854064322857513450638740879 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G014082P00AtanDown ^ 2)) * q11EdgeS005G014082P00AtanH3) = N3.frac (-48780276538351230470853648820744838144524811854064322857513450638740879) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-48780276538351230470853648820744838144524811854064322857513450638740879 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135803322605243837225559639313101001527993636000152338161076110246338018357 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G014082P00AtanDown ^ 2)) * q11EdgeS005G014082P00AtanH3)) = N3.frac (135803322605243837225559639313101001527993636000152338161076110246338018357) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135803322605243837225559639313101001527993636000152338161076110246338018357 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135803322605243837225559639313101001527993636000152338161076110246338018357 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G014082P00AtanDown ^ 2)) * q11EdgeS005G014082P00AtanH3)) = q11EdgeS005G014082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G014082P00AtanDown ^ 2) 2 3 q11EdgeS005G014082P00AtanH3 q11EdgeS005G014082P00AtanH2 q11EdgeS005G014082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_528f6ac6daa0603e : q11EdgeS005G014082P00AtanH1 = N3.frac (821116404899106452748084700993645212018565422010279789437530153631302186003765480657278234907135881) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G014082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082P00AtanH1_exact : hsum (-q11EdgeS005G014082P00AtanDown ^ 2) 1 5 = q11EdgeS005G014082P00AtanH1 := by
  have hBridge1 : q11EdgeS005G014082P00AtanDown = N3.frac (-55137922893) (1099511627776) := by simp only [q11EdgeS005G014082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-55137922893 : Int) * (-55137922893 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3040190540954413489449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G014082P00AtanDown * q11EdgeS005G014082P00AtanDown) = N3.frac (3040190540954413489449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082P00AtanDown ^ 2) = (q11EdgeS005G014082P00AtanDown * q11EdgeS005G014082P00AtanDown) := pow_two q11EdgeS005G014082P00AtanDown
  have hBridge8 : (q11EdgeS005G014082P00AtanDown ^ 2) = N3.frac (3040190540954413489449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G014082P00AtanDown ^ 2)) = N3.frac (-3040190540954413489449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3040190540954413489449) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G014082P00AtanH1 = N3.frac (821116404899106452748084700993645212018565422010279789437530153631302186003765480657278234907135881) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_528f6ac6daa0603e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G014082P00AtanH2 = N3.frac (135803322605243837225559639313101001527993636000152338161076110246338018357) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_777974bf7fe0baed
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-3040190540954413489449 : Int) * (135803322605243837225559639313101001527993636000152338161076110246338018357 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-412867976814642991332885293877450701158606365677175664026955126750802807260377033854056187815293 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G014082P00AtanDown ^ 2)) * q11EdgeS005G014082P00AtanH2) = N3.frac (-412867976814642991332885293877450701158606365677175664026955126750802807260377033854056187815293) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-412867976814642991332885293877450701158606365677175664026955126750802807260377033854056187815293 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (821116404899106452748084700993645212018565422010279789437530153631302186003765480657278234907135881 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G014082P00AtanDown ^ 2)) * q11EdgeS005G014082P00AtanH2)) = N3.frac (821116404899106452748084700993645212018565422010279789437530153631302186003765480657278234907135881) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (821116404899106452748084700993645212018565422010279789437530153631302186003765480657278234907135881 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (821116404899106452748084700993645212018565422010279789437530153631302186003765480657278234907135881 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G014082P00AtanDown ^ 2)) * q11EdgeS005G014082P00AtanH2)) = q11EdgeS005G014082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G014082P00AtanDown ^ 2) 1 4 q11EdgeS005G014082P00AtanH2 q11EdgeS005G014082P00AtanH1 q11EdgeS005G014082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_181903cfb5dcd200 : q11EdgeS005G014082P00AtanH0 = N3.frac (993334086287727554462415128468016564707429432364336488821139487102742499249584734466876645768533019130106932937955917343237) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G014082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082P00AtanH0_exact : hsum (-q11EdgeS005G014082P00AtanDown ^ 2) 0 6 = q11EdgeS005G014082P00AtanH0 := by
  have hBridge1 : q11EdgeS005G014082P00AtanDown = N3.frac (-55137922893) (1099511627776) := by simp only [q11EdgeS005G014082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-55137922893 : Int) * (-55137922893 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3040190540954413489449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G014082P00AtanDown * q11EdgeS005G014082P00AtanDown) = N3.frac (3040190540954413489449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082P00AtanDown ^ 2) = (q11EdgeS005G014082P00AtanDown * q11EdgeS005G014082P00AtanDown) := pow_two q11EdgeS005G014082P00AtanDown
  have hBridge8 : (q11EdgeS005G014082P00AtanDown ^ 2) = N3.frac (3040190540954413489449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G014082P00AtanDown ^ 2)) = N3.frac (-3040190540954413489449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3040190540954413489449) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G014082P00AtanH0 = N3.frac (993334086287727554462415128468016564707429432364336488821139487102742499249584734466876645768533019130106932937955917343237) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_181903cfb5dcd200
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G014082P00AtanH1 = N3.frac (821116404899106452748084700993645212018565422010279789437530153631302186003765480657278234907135881) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_528f6ac6daa0603e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-3040190540954413489449 : Int) * (821116404899106452748084700993645212018565422010279789437530153631302186003765480657278234907135881 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-832116775732252555113752753143006909507297874914563618664365165406835226899125465536815244320045972715788271551867606523 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G014082P00AtanDown ^ 2)) * q11EdgeS005G014082P00AtanH1) = N3.frac (-832116775732252555113752753143006909507297874914563618664365165406835226899125465536815244320045972715788271551867606523) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-832116775732252555113752753143006909507297874914563618664365165406835226899125465536815244320045972715788271551867606523 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (993334086287727554462415128468016564707429432364336488821139487102742499249584734466876645768533019130106932937955917343237 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G014082P00AtanDown ^ 2)) * q11EdgeS005G014082P00AtanH1)) = N3.frac (993334086287727554462415128468016564707429432364336488821139487102742499249584734466876645768533019130106932937955917343237) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (993334086287727554462415128468016564707429432364336488821139487102742499249584734466876645768533019130106932937955917343237 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (993334086287727554462415128468016564707429432364336488821139487102742499249584734466876645768533019130106932937955917343237 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G014082P00AtanDown ^ 2)) * q11EdgeS005G014082P00AtanH1)) = q11EdgeS005G014082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G014082P00AtanDown ^ 2) 0 5 q11EdgeS005G014082P00AtanH1 q11EdgeS005G014082P00AtanH0 q11EdgeS005G014082P00AtanH1_exact hBridge33
theorem q11EdgeS005G014082P00AtanP0_exact : (q11EdgeS005G014082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G014082P00AtanP0 := by
  have hBridge1 : q11EdgeS005G014082P00AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G014082P00AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G014082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_ff5b3ca12629a4a6 : q11EdgeS005G014082P00AtanP1 = N3.frac (3040190540954413489449) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G014082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082P00AtanP1_exact : (q11EdgeS005G014082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G014082P00AtanP1 := by
  have hBridge1 : q11EdgeS005G014082P00AtanP1 = N3.frac (3040190540954413489449) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ff5b3ca12629a4a6
  have hBridge2 : q11EdgeS005G014082P00AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G014082P00AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G014082P00AtanDown = N3.frac (-55137922893) (1099511627776) := by simp only [q11EdgeS005G014082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-55137922893 : Int) * (-55137922893 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3040190540954413489449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G014082P00AtanDown * q11EdgeS005G014082P00AtanDown) = N3.frac (3040190540954413489449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G014082P00AtanDown ^ 2) = (q11EdgeS005G014082P00AtanDown * q11EdgeS005G014082P00AtanDown) := pow_two q11EdgeS005G014082P00AtanDown
  have hBridge10 : (q11EdgeS005G014082P00AtanDown ^ 2) = N3.frac (3040190540954413489449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3040190540954413489449 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3040190540954413489449 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G014082P00AtanP0 * (q11EdgeS005G014082P00AtanDown ^ 2)) = N3.frac (3040190540954413489449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3040190540954413489449 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (3040190540954413489449 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G014082P00AtanP0 * (q11EdgeS005G014082P00AtanDown ^ 2)) = q11EdgeS005G014082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G014082P00AtanDown ^ 2) 0 q11EdgeS005G014082P00AtanP0 q11EdgeS005G014082P00AtanP1 q11EdgeS005G014082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_d23e402152337ff8 : q11EdgeS005G014082P00AtanP2 = N3.frac (9242758525308689324653384333762216434323601) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G014082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082P00AtanP2_exact : (q11EdgeS005G014082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G014082P00AtanP2 := by
  have hBridge1 : q11EdgeS005G014082P00AtanP2 = N3.frac (9242758525308689324653384333762216434323601) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d23e402152337ff8
  have hBridge2 : q11EdgeS005G014082P00AtanP1 = N3.frac (3040190540954413489449) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ff5b3ca12629a4a6
  have hBridge3 : q11EdgeS005G014082P00AtanDown = N3.frac (-55137922893) (1099511627776) := by simp only [q11EdgeS005G014082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-55137922893 : Int) * (-55137922893 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3040190540954413489449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G014082P00AtanDown * q11EdgeS005G014082P00AtanDown) = N3.frac (3040190540954413489449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G014082P00AtanDown ^ 2) = (q11EdgeS005G014082P00AtanDown * q11EdgeS005G014082P00AtanDown) := pow_two q11EdgeS005G014082P00AtanDown
  have hBridge10 : (q11EdgeS005G014082P00AtanDown ^ 2) = N3.frac (3040190540954413489449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3040190540954413489449 : Int) * (3040190540954413489449 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (9242758525308689324653384333762216434323601 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G014082P00AtanP1 * (q11EdgeS005G014082P00AtanDown ^ 2)) = N3.frac (9242758525308689324653384333762216434323601) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9242758525308689324653384333762216434323601 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (9242758525308689324653384333762216434323601 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G014082P00AtanP1 * (q11EdgeS005G014082P00AtanDown ^ 2)) = q11EdgeS005G014082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G014082P00AtanDown ^ 2) 1 q11EdgeS005G014082P00AtanP1 q11EdgeS005G014082P00AtanP2 q11EdgeS005G014082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_f52758a91221da39 : q11EdgeS005G014082P00AtanP3 = N3.frac (28099747040969241280884567388711184777476450108249702564465185849) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G014082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082P00AtanP3_exact : (q11EdgeS005G014082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G014082P00AtanP3 := by
  have hBridge1 : q11EdgeS005G014082P00AtanP3 = N3.frac (28099747040969241280884567388711184777476450108249702564465185849) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f52758a91221da39
  have hBridge2 : q11EdgeS005G014082P00AtanP2 = N3.frac (9242758525308689324653384333762216434323601) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d23e402152337ff8
  have hBridge3 : q11EdgeS005G014082P00AtanDown = N3.frac (-55137922893) (1099511627776) := by simp only [q11EdgeS005G014082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-55137922893 : Int) * (-55137922893 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3040190540954413489449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G014082P00AtanDown * q11EdgeS005G014082P00AtanDown) = N3.frac (3040190540954413489449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G014082P00AtanDown ^ 2) = (q11EdgeS005G014082P00AtanDown * q11EdgeS005G014082P00AtanDown) := pow_two q11EdgeS005G014082P00AtanDown
  have hBridge10 : (q11EdgeS005G014082P00AtanDown ^ 2) = N3.frac (3040190540954413489449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9242758525308689324653384333762216434323601 : Int) * (3040190540954413489449 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (28099747040969241280884567388711184777476450108249702564465185849 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G014082P00AtanP2 * (q11EdgeS005G014082P00AtanDown ^ 2)) = N3.frac (28099747040969241280884567388711184777476450108249702564465185849) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (28099747040969241280884567388711184777476450108249702564465185849 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (28099747040969241280884567388711184777476450108249702564465185849 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G014082P00AtanP2 * (q11EdgeS005G014082P00AtanDown ^ 2)) = q11EdgeS005G014082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G014082P00AtanDown ^ 2) 2 q11EdgeS005G014082P00AtanP2 q11EdgeS005G014082P00AtanP3 q11EdgeS005G014082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_fb27cf0bbf9d1cd9 : q11EdgeS005G014082P00AtanP4 = N3.frac (85428585157166457399128410541119305055508540526209031022536750583839250356622385607201) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G014082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082P00AtanP4_exact : (q11EdgeS005G014082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G014082P00AtanP4 := by
  have hBridge1 : q11EdgeS005G014082P00AtanP4 = N3.frac (85428585157166457399128410541119305055508540526209031022536750583839250356622385607201) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_fb27cf0bbf9d1cd9
  have hBridge2 : q11EdgeS005G014082P00AtanP3 = N3.frac (28099747040969241280884567388711184777476450108249702564465185849) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f52758a91221da39
  have hBridge3 : q11EdgeS005G014082P00AtanDown = N3.frac (-55137922893) (1099511627776) := by simp only [q11EdgeS005G014082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-55137922893 : Int) * (-55137922893 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3040190540954413489449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G014082P00AtanDown * q11EdgeS005G014082P00AtanDown) = N3.frac (3040190540954413489449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G014082P00AtanDown ^ 2) = (q11EdgeS005G014082P00AtanDown * q11EdgeS005G014082P00AtanDown) := pow_two q11EdgeS005G014082P00AtanDown
  have hBridge10 : (q11EdgeS005G014082P00AtanDown ^ 2) = N3.frac (3040190540954413489449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (28099747040969241280884567388711184777476450108249702564465185849 : Int) * (3040190540954413489449 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (85428585157166457399128410541119305055508540526209031022536750583839250356622385607201 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G014082P00AtanP3 * (q11EdgeS005G014082P00AtanDown ^ 2)) = N3.frac (85428585157166457399128410541119305055508540526209031022536750583839250356622385607201) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (85428585157166457399128410541119305055508540526209031022536750583839250356622385607201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (85428585157166457399128410541119305055508540526209031022536750583839250356622385607201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G014082P00AtanP3 * (q11EdgeS005G014082P00AtanDown ^ 2)) = q11EdgeS005G014082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G014082P00AtanDown ^ 2) 3 q11EdgeS005G014082P00AtanP3 q11EdgeS005G014082P00AtanP4 q11EdgeS005G014082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_9769dec19d2fa87f : q11EdgeS005G014082P00AtanP5 = N3.frac (259719176521936071048685484667986943476913950033233130980123147865123958499458810035396924791535541071922249) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G014082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082P00AtanP5_exact : (q11EdgeS005G014082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G014082P00AtanP5 := by
  have hBridge1 : q11EdgeS005G014082P00AtanP5 = N3.frac (259719176521936071048685484667986943476913950033233130980123147865123958499458810035396924791535541071922249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9769dec19d2fa87f
  have hBridge2 : q11EdgeS005G014082P00AtanP4 = N3.frac (85428585157166457399128410541119305055508540526209031022536750583839250356622385607201) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_fb27cf0bbf9d1cd9
  have hBridge3 : q11EdgeS005G014082P00AtanDown = N3.frac (-55137922893) (1099511627776) := by simp only [q11EdgeS005G014082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-55137922893 : Int) * (-55137922893 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3040190540954413489449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G014082P00AtanDown * q11EdgeS005G014082P00AtanDown) = N3.frac (3040190540954413489449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G014082P00AtanDown ^ 2) = (q11EdgeS005G014082P00AtanDown * q11EdgeS005G014082P00AtanDown) := pow_two q11EdgeS005G014082P00AtanDown
  have hBridge10 : (q11EdgeS005G014082P00AtanDown ^ 2) = N3.frac (3040190540954413489449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (85428585157166457399128410541119305055508540526209031022536750583839250356622385607201 : Int) * (3040190540954413489449 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (259719176521936071048685484667986943476913950033233130980123147865123958499458810035396924791535541071922249 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G014082P00AtanP4 * (q11EdgeS005G014082P00AtanDown ^ 2)) = N3.frac (259719176521936071048685484667986943476913950033233130980123147865123958499458810035396924791535541071922249) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (259719176521936071048685484667986943476913950033233130980123147865123958499458810035396924791535541071922249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (259719176521936071048685484667986943476913950033233130980123147865123958499458810035396924791535541071922249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G014082P00AtanP4 * (q11EdgeS005G014082P00AtanDown ^ 2)) = q11EdgeS005G014082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G014082P00AtanDown ^ 2) 4 q11EdgeS005G014082P00AtanP4 q11EdgeS005G014082P00AtanP5 q11EdgeS005G014082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_2a3e7b8e87c4ab1d : q11EdgeS005G014082P00AtanP6 = N3.frac (789595783766459631228103290785806044588517707231241422045475384228626053571098421429671140760246222236692733678680031546109850801) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G014082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082P00AtanP6_exact : (q11EdgeS005G014082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G014082P00AtanP6 := by
  have hBridge1 : q11EdgeS005G014082P00AtanP6 = N3.frac (789595783766459631228103290785806044588517707231241422045475384228626053571098421429671140760246222236692733678680031546109850801) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_2a3e7b8e87c4ab1d
  have hBridge2 : q11EdgeS005G014082P00AtanP5 = N3.frac (259719176521936071048685484667986943476913950033233130980123147865123958499458810035396924791535541071922249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9769dec19d2fa87f
  have hBridge3 : q11EdgeS005G014082P00AtanDown = N3.frac (-55137922893) (1099511627776) := by simp only [q11EdgeS005G014082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-55137922893 : Int) * (-55137922893 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3040190540954413489449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G014082P00AtanDown * q11EdgeS005G014082P00AtanDown) = N3.frac (3040190540954413489449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G014082P00AtanDown ^ 2) = (q11EdgeS005G014082P00AtanDown * q11EdgeS005G014082P00AtanDown) := pow_two q11EdgeS005G014082P00AtanDown
  have hBridge10 : (q11EdgeS005G014082P00AtanDown ^ 2) = N3.frac (3040190540954413489449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (259719176521936071048685484667986943476913950033233130980123147865123958499458810035396924791535541071922249 : Int) * (3040190540954413489449 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (789595783766459631228103290785806044588517707231241422045475384228626053571098421429671140760246222236692733678680031546109850801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G014082P00AtanP5 * (q11EdgeS005G014082P00AtanDown ^ 2)) = N3.frac (789595783766459631228103290785806044588517707231241422045475384228626053571098421429671140760246222236692733678680031546109850801) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (789595783766459631228103290785806044588517707231241422045475384228626053571098421429671140760246222236692733678680031546109850801 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (789595783766459631228103290785806044588517707231241422045475384228626053571098421429671140760246222236692733678680031546109850801 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G014082P00AtanP5 * (q11EdgeS005G014082P00AtanDown ^ 2)) = q11EdgeS005G014082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G014082P00AtanDown ^ 2) 5 q11EdgeS005G014082P00AtanP5 q11EdgeS005G014082P00AtanP6 q11EdgeS005G014082P00AtanP5_exact hBridge19
def q11EdgeS005G014082P00AtanSeries : QI := ⟨((-860773217519931305425807398886093869068436072444325091555830014574297009025441301461947814551551389333949747506942890592734428650286850478723997167049832084413 : Rat) / (5005 * 2 ^ 520)), ((-860773217504306920408238847464255729918993185753808437513034708013616630395975418060955536269582975628632810370217643738866210923193393956125513067672188537923 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS005G014082P00AtanShifted : QI := ⟨((677518983222796204147250785921433180115132878862650676209752838246654863029465687155514857974929581974182295550407536133608344136956563069574142832089318011005500802955025107 : Rat) / (477313995361328125 * 2 ^ 520)), ((135503796644857252323795778437611430600838486276684680846065330306482938708807480849369346184875844220301730919420659312554243705060659182400782505366436418050994999034732809 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS005G014082P00AtanPositive : QI := ⟨((677518983222796204147250785921433180115132878862650676209752838246654863029465687155514857974929581974182295550407536133608344136956563069574142832089318011005500802955025107 : Rat) / (477313995361328125 * 2 ^ 520)), ((135503796644857252323795778437611430600838486276684680846065330306482938708807480849369346184875844220301730919420659312554243705060659182400782505366436418050994999034732809 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS005G014082P00AtanValue : QI := ⟨((28418385301 : Rat) / 68719476736), ((227347082409 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_087a758fdffda76c : q11EdgeS005G014082P00AtanSeries.lo = N3.frac (-860773217519931305425807398886093869068436072444325091555830014574297009025441301461947814551551389333949747506942890592734428650286850478723997167049832084413) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G014082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_54eb528ae1327c6a : q11EdgeS005G014082P00AtanSeries.hi = N3.frac (-860773217504306920408238847464255729918993185753808437513034708013616630395975418060955536269582975628632810370217643738866210923193393956125513067672188537923) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G014082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082P00AtanSeries_exact : atser q11EdgeS005G014082P00AtanRatio = q11EdgeS005G014082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G014082P00AtanRatio q11EdgeS005G014082P00AtanDown q11EdgeS005G014082P00AtanUp q11EdgeS005G014082P00AtanH0 q11EdgeS005G014082P00AtanP6 q11EdgeS005G014082P00AtanSeries
    q11EdgeS005G014082P00AtanDown_exact q11EdgeS005G014082P00AtanUp_exact q11EdgeS005G014082P00AtanH0_exact q11EdgeS005G014082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G014082P00AtanDown = N3.frac (-55137922893) (1099511627776) := by simp only [q11EdgeS005G014082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G014082P00AtanUp = N3.frac (-13784480723) (274877906944) := by simp only [q11EdgeS005G014082P00AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G014082P00AtanH0 = N3.frac (993334086287727554462415128468016564707429432364336488821139487102742499249584734466876645768533019130106932937955917343237) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_181903cfb5dcd200
  have hBridge7 : q11EdgeS005G014082P00AtanP6 = N3.frac (789595783766459631228103290785806044588517707231241422045475384228626053571098421429671140760246222236692733678680031546109850801) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_2a3e7b8e87c4ab1d
  have hInt8 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-55137922893 : Int) * 1 < (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge11 : q11EdgeS005G014082P00AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (-55137922893 : Int) * (993334086287727554462415128468016564707429432364336488821139487102742499249584734466876645768533019130106932937955917343237 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (-54770378256721330510140103420026186561484989145943544003726345508268583892457713451304523956927848334520330003177735323504483121024641 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G014082P00AtanDown * q11EdgeS005G014082P00AtanH0) = N3.frac (-54770378256721330510140103420026186561484989145943544003726345508268583892457713451304523956927848334520330003177735323504483121024641) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G014082P00AtanDown) = N3.frac (55137922893) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-55137922893) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (55137922893 : Int) * (789595783766459631228103290785806044588517707231241422045475384228626053571098421429671140760246222236692733678680031546109850801 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (43536671441952952266252374141987331065375009254481338049411092075127531625134112054103226181585805601381305944908443817408212527573272287293 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G014082P00AtanDown) * q11EdgeS005G014082P00AtanP6) = N3.frac (43536671441952952266252374141987331065375009254481338049411092075127531625134112054103226181585805601381305944908443817408212527573272287293) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (43536671441952952266252374141987331065375009254481338049411092075127531625134112054103226181585805601381305944908443817408212527573272287293 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (43536671441952952266252374141987331065375009254481338049411092075127531625134112054103226181585805601381305944908443817408212527573272287293 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G014082P00AtanDown) * q11EdgeS005G014082P00AtanP6) / (13 : Rat)) = N3.frac (43536671441952952266252374141987331065375009254481338049411092075127531625134112054103226181585805601381305944908443817408212527573272287293) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt33 : ((-54770378256721330510140103420026186561484989145943544003726345508268583892457713451304523956927848334520330003177735323504483121024641 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (43536671441952952266252374141987331065375009254481338049411092075127531625134112054103226181585805601381305944908443817408212527573272287293 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-860773217519931305425807398886093869068436072444325091555830014574297009025441301461947814551551389333949747506942890592734428650286850478723997167049832084413 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G014082P00AtanDown * q11EdgeS005G014082P00AtanH0) - (((-q11EdgeS005G014082P00AtanDown) * q11EdgeS005G014082P00AtanP6) / (13 : Rat))) = N3.frac (-860773217519931305425807398886093869068436072444325091555830014574297009025441301461947814551551389333949747506942890592734428650286850478723997167049832084413) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt38 : ((-54770378256721330510140103420026186561484989145943544003726345508268583892457713451304523956927848334520330003177735323504483121024641 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (43536671441952952266252374141987331065375009254481338049411092075127531625134112054103226181585805601381305944908443817408212527573272287293 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-860773217519931271902570388582320624054107983114080171217072888623666710978900403613748463198285107674465587685872577529128851070785111074400350935630170868803 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G014082P00AtanDown * q11EdgeS005G014082P00AtanH0) + (((-q11EdgeS005G014082P00AtanDown) * q11EdgeS005G014082P00AtanP6) / (13 : Rat))) = N3.frac (-860773217519931271902570388582320624054107983114080171217072888623666710978900403613748463198285107674465587685872577529128851070785111074400350935630170868803) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-13784480723 : Int) * 1099511627776 - (-55137922893 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := by decide +kernel
  have hBridge44 : (q11EdgeS005G014082P00AtanUp - q11EdgeS005G014082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt48 : ((-860773217519931271902570388582320624054107983114080171217072888623666710978900403613748463198285107674465587685872577529128851070785111074400350935630170868803 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-860773217504306920408238847464255729918993185753808437513034708013616630395975418060955536269582975628632810370217643738866210923193393956125513067672188537923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G014082P00AtanDown * q11EdgeS005G014082P00AtanH0) + (((-q11EdgeS005G014082P00AtanDown) * q11EdgeS005G014082P00AtanP6) / (13 : Rat))) + (q11EdgeS005G014082P00AtanUp - q11EdgeS005G014082P00AtanDown)) = N3.frac (-860773217504306920408238847464255729918993185753808437513034708013616630395975418060955536269582975628632810370217643738866210923193393956125513067672188537923) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G014082P00AtanSeries.lo = N3.frac (-860773217519931305425807398886093869068436072444325091555830014574297009025441301461947814551551389333949747506942890592734428650286850478723997167049832084413) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_087a758fdffda76c
  have hBridge53 : q11EdgeS005G014082P00AtanSeries.hi = N3.frac (-860773217504306920408238847464255729918993185753808437513034708013616630395975418060955536269582975628632810370217643738866210923193393956125513067672188537923) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_54eb528ae1327c6a
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt56 : (-860773217519931305425807398886093869068436072444325091555830014574297009025441301461947814551551389333949747506942890592734428650286850478723997167049832084413 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (-860773217519931305425807398886093869068436072444325091555830014574297009025441301461947814551551389333949747506942890592734428650286850478723997167049832084413 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G014082P00AtanDown * q11EdgeS005G014082P00AtanH0) - (((-q11EdgeS005G014082P00AtanDown) * q11EdgeS005G014082P00AtanP6) / (13 : Rat))) = q11EdgeS005G014082P00AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt60 : (-860773217504306920408238847464255729918993185753808437513034708013616630395975418060955536269582975628632810370217643738866210923193393956125513067672188537923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (-860773217504306920408238847464255729918993185753808437513034708013616630395975418060955536269582975628632810370217643738866210923193393956125513067672188537923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G014082P00AtanDown * q11EdgeS005G014082P00AtanH0) + (((-q11EdgeS005G014082P00AtanDown) * q11EdgeS005G014082P00AtanP6) / (13 : Rat))) + (q11EdgeS005G014082P00AtanUp - q11EdgeS005G014082P00AtanDown)) = q11EdgeS005G014082P00AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_368a715e3dad569a : q11EdgeS005G014082P00AtanShifted.lo = N3.frac (677518983222796204147250785921433180115132878862650676209752838246654863029465687155514857974929581974182295550407536133608344136956563069574142832089318011005500802955025107) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G014082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2bbc259fe675cbb8 : q11EdgeS005G014082P00AtanShifted.hi = N3.frac (135503796644857252323795778437611430600838486276684680846065330306482938708807480849369346184875844220301730919420659312554243705060659182400782505366436418050994999034732809) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G014082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082P00AtanShifted_exact : atanS q11EdgeS005G014082P00AtanReduced = q11EdgeS005G014082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G014082P00AtanReduced q11EdgeS005G014082P00AtanRatio q11EdgeS005G014082P00AtanIndex q11EdgeS005G014082P00AtanSeries q11EdgeS005G014082P00AtanShifted
    q11EdgeS005G014082P00AtanIndex_exact q11EdgeS005G014082P00AtanRatio_exact q11EdgeS005G014082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G014082P00AtanSeries.lo = N3.frac (-860773217519931305425807398886093869068436072444325091555830014574297009025441301461947814551551389333949747506942890592734428650286850478723997167049832084413) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_087a758fdffda76c
  have hBridge9 : q11EdgeS005G014082P00AtanSeries.hi = N3.frac (-860773217504306920408238847464255729918993185753808437513034708013616630395975418060955536269582975628632810370217643738866210923193393956125513067672188537923) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_54eb528ae1327c6a
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((463647609000806116214 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (-860773217519931305425807398886093869068436072444325091555830014574297009025441301461947814551551389333949747506942890592734428650286850478723997167049832084413 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (677518983222796204147250785921433180115132878862650676209752838246654863029465687155514857974929581974182295550407536133608344136956563069574142832089318011005500802955025107 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS005G014082P00AtanSeries.lo) = N3.frac (677518983222796204147250785921433180115132878862650676209752838246654863029465687155514857974929581974182295550407536133608344136956563069574142832089318011005500802955025107) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt18 : ((463647609000806116215 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (-860773217504306920408238847464255729918993185753808437513034708013616630395975418060955536269582975628632810370217643738866210923193393956125513067672188537923 : Int) * 1000000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (135503796644857252323795778437611430600838486276684680846065330306482938708807480849369346184875844220301730919420659312554243705060659182400782505366436418050994999034732809 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS005G014082P00AtanSeries.hi) = N3.frac (135503796644857252323795778437611430600838486276684680846065330306482938708807480849369346184875844220301730919420659312554243705060659182400782505366436418050994999034732809) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G014082P00AtanShifted.lo = N3.frac (677518983222796204147250785921433180115132878862650676209752838246654863029465687155514857974929581974182295550407536133608344136956563069574142832089318011005500802955025107) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_368a715e3dad569a
  have hBridge21 : q11EdgeS005G014082P00AtanShifted.hi = N3.frac (135503796644857252323795778437611430600838486276684680846065330306482938708807480849369346184875844220301730919420659312554243705060659182400782505366436418050994999034732809) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2bbc259fe675cbb8
  have hInt22 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (677518983222796204147250785921433180115132878862650676209752838246654863029465687155514857974929581974182295550407536133608344136956563069574142832089318011005500802955025107 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (677518983222796204147250785921433180115132878862650676209752838246654863029465687155514857974929581974182295550407536133608344136956563069574142832089318011005500802955025107 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS005G014082P00AtanSeries.lo) = q11EdgeS005G014082P00AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt27 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt28 : (135503796644857252323795778437611430600838486276684680846065330306482938708807480849369346184875844220301730919420659312554243705060659182400782505366436418050994999034732809 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (135503796644857252323795778437611430600838486276684680846065330306482938708807480849369346184875844220301730919420659312554243705060659182400782505366436418050994999034732809 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS005G014082P00AtanSeries.hi) = q11EdgeS005G014082P00AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G014082P00AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_d0288c2271f3d1b9 : q11EdgeS005G014082P00AtanPositive.lo = N3.frac (677518983222796204147250785921433180115132878862650676209752838246654863029465687155514857974929581974182295550407536133608344136956563069574142832089318011005500802955025107) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G014082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f361807260e2908d : q11EdgeS005G014082P00AtanPositive.hi = N3.frac (135503796644857252323795778437611430600838486276684680846065330306482938708807480849369346184875844220301730919420659312554243705060659182400782505366436418050994999034732809) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G014082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082P00AtanPositive_exact : atanP q11EdgeS005G014082P00AtanMagnitude = q11EdgeS005G014082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G014082P00AtanMagnitude q11EdgeS005G014082P00AtanReduced q11EdgeS005G014082P00AtanShifted q11EdgeS005G014082P00AtanPositive
    q11EdgeS005G014082P00AtanReduced_exact q11EdgeS005G014082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G014082P00AtanMagnitude = N3.frac (108623218993522557999) (247518587368750000000) := by simp only [q11EdgeS005G014082P00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (247518587368750000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (108623218993522557999 : Int) * 1 ≤ (1 : Int) * 247518587368750000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G014082P00AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G014082P00AtanShifted.lo = N3.frac (677518983222796204147250785921433180115132878862650676209752838246654863029465687155514857974929581974182295550407536133608344136956563069574142832089318011005500802955025107) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_368a715e3dad569a
  have hBridge10 : q11EdgeS005G014082P00AtanShifted.hi = N3.frac (135503796644857252323795778437611430600838486276684680846065330306482938708807480849369346184875844220301730919420659312554243705060659182400782505366436418050994999034732809) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2bbc259fe675cbb8
  have hBridge11 : q11EdgeS005G014082P00AtanPositive.lo = N3.frac (677518983222796204147250785921433180115132878862650676209752838246654863029465687155514857974929581974182295550407536133608344136956563069574142832089318011005500802955025107) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d0288c2271f3d1b9
  have hBridge12 : q11EdgeS005G014082P00AtanPositive.hi = N3.frac (135503796644857252323795778437611430600838486276684680846065330306482938708807480849369346184875844220301730919420659312554243705060659182400782505366436418050994999034732809) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f361807260e2908d
  have hInt13 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt14 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt15 : (677518983222796204147250785921433180115132878862650676209752838246654863029465687155514857974929581974182295550407536133608344136956563069574142832089318011005500802955025107 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (677518983222796204147250785921433180115132878862650676209752838246654863029465687155514857974929581974182295550407536133608344136956563069574142832089318011005500802955025107 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G014082P00AtanShifted.lo = q11EdgeS005G014082P00AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt18 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt19 : (135503796644857252323795778437611430600838486276684680846065330306482938708807480849369346184875844220301730919420659312554243705060659182400782505366436418050994999034732809 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (135503796644857252323795778437611430600838486276684680846065330306482938708807480849369346184875844220301730919420659312554243705060659182400782505366436418050994999034732809 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G014082P00AtanShifted.hi = q11EdgeS005G014082P00AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G014082P00AtanValue_exact : atanI q11EdgeS005G014082P00AtanArgument = q11EdgeS005G014082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G014082P00AtanArgument q11EdgeS005G014082P00AtanMagnitude q11EdgeS005G014082P00AtanPositive q11EdgeS005G014082P00AtanValue
    q11EdgeS005G014082P00AtanMagnitude_exact q11EdgeS005G014082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G014082P00AtanArgument = N3.frac (108623218993522557999) (247518587368750000000) := by simp only [q11EdgeS005G014082P00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (247518587368750000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 247518587368750000000 ≤ (108623218993522557999 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G014082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G014082P00AtanPositive.lo = N3.frac (677518983222796204147250785921433180115132878862650676209752838246654863029465687155514857974929581974182295550407536133608344136956563069574142832089318011005500802955025107) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d0288c2271f3d1b9
  have hBridge10 : q11EdgeS005G014082P00AtanPositive.hi = N3.frac (135503796644857252323795778437611430600838486276684680846065330306482938708807480849369346184875844220301730919420659312554243705060659182400782505366436418050994999034732809) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f361807260e2908d
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (454694164816 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) ≤ (677518983222796204147250785921433180115132878862650676209752838246654863029465687155514857974929581974182295550407536133608344136956563069574142832089318011005500802955025107 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1212770283882703710117978566790303762908897136899905771187099166709292750285524722328639765707093503104028601690697683616499567527502872370722468947667462347154686316518572032 rfl
  have hInt13 : (677518983222796204147250785921433180115132878862650676209752838246654863029465687155514857974929581974182295550407536133608344136956563069574142832089318011005500802955025107 : Int) * 1099511627776 < ((454694164816 : Int)+1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 425561715369315295823622876471909612775532207144648155949288163022822214815014892390436915502021527549990183715146131923613669373712766852468459110815225652845313683481427967 rfl
  have hBridge14 : (rdn q11EdgeS005G014082P00AtanPositive.lo) = N3.frac (454694164816) 1099511627776 := root129_rdn_cert (454694164816 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((454694164818 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (135503796644857252323795778437611430600838486276684680846065330306482938708807480849369346184875844220301730919420659312554243705060659182400782505366436418050994999034732809 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 242554760170049185016401562976410488228290806420918341487199625409560426353330558817951592944072726134777791998370845566904584739528525835010530885018721565114619584822902783 rfl
  have hInt17 : (135503796644857252323795778437611430600838486276684680846065330306482938708807480849369346184875844220301730919420659312554243705060659182400782505366436418050994999034732809 : Int) * 1099511627776 ≤ (454694164818 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 85111639680354616171918725676032186908595062387992443940077840536862566666777364125863743297750279996025965082797917541118062640714602009627654726677816034885380415177097216 rfl
  have hBridge18 : (rup q11EdgeS005G014082P00AtanPositive.hi) = N3.frac (454694164818) 1099511627776 := root129_rup_cert (454694164818 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G014082P00AtanValue.lo = N3.frac (28418385301) (68719476736) := by simp only [q11EdgeS005G014082P00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G014082P00AtanValue.hi = N3.frac (227347082409) (549755813888) := by simp only [q11EdgeS005G014082P00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (454694164816 : Int) * 68719476736 = (28418385301 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G014082P00AtanPositive.lo) = q11EdgeS005G014082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (454694164818 : Int) * 549755813888 = (227347082409 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G014082P00AtanPositive.hi) = q11EdgeS005G014082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G014082P00 : EV := ⟨⟨((29905114807 : Rat) / 549755813888), ((59810229753 : Rat) / 1099511627776)⟩, ⟨((377522867447 : Rat) / 2199023255552), ((377522868019 : Rat) / 2199023255552)⟩, ⟨((28418385301 : Rat) / 68719476736), ((227347082409 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS005G014082P00AtU_exact : edge q11EdgeS005G014082P00U q11EdgeS005G014082Y = q11EdgeS005G014082P00 := by
  refine q11Edge082_exact q11EdgeS005G014082P00U q11EdgeS005G014082Y q11EdgeS005G014082P00LogArgument q11EdgeS005G014082P00AtanArgument q11EdgeS005G014082P00LogValue q11EdgeS005G014082P00AtanValue q11EdgeS005G014082P00
    q11EdgeS005G014082P00LogArgument_exact q11EdgeS005G014082P00AtanArgument_exact q11EdgeS005G014082P00LogValue_exact q11EdgeS005G014082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G014082P00U = N3.frac (108623218993522557999) (227664057987200005000) := by simp only [q11EdgeS005G014082P00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 227664057987200005000 ≤ (108623218993522557999 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G014082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (45532811597440001 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 45532811597440001 ≤ (49503717473750000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G014082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G014082P00LogValue.lo = N3.frac (377522867447) (1099511627776) := by simp only [q11EdgeS005G014082P00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G014082P00LogValue.hi = N3.frac (377522868019) (1099511627776) := by simp only [q11EdgeS005G014082P00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (377522867447 : Int) * (2199023255552 : Int) = (377522867447 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082P00LogValue.lo) = N3.frac (377522867447) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (377522868019 : Int) * (2199023255552 : Int) = (377522868019 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082P00LogValue.hi) = N3.frac (377522868019) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G014082P00AtanValue.lo = N3.frac (28418385301) (68719476736) := by simp only [q11EdgeS005G014082P00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G014082P00AtanValue.hi = N3.frac (227347082409) (549755813888) := by simp only [q11EdgeS005G014082P00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((377522867447 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1821500388105 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082P00LogValue.lo) - (1 : Rat)) = N3.frac (-1821500388105) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (227664057987200005000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (100127711593438372668010135552000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (108623218993522557999 : Int) * (-1821500388105 : Int) * (100127711593438372668010135552000 : Int) = (-39571447110783149375250174440379 : Int) * 227664057987200005000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G014082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082P00LogValue.lo) - (1 : Rat))) = N3.frac (-39571447110783149375250174440379) (100127711593438372668010135552000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (45532811597440001 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (195561936705934321617207296 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (49503717473750000 : Int) * (28418385301 : Int) * (195561936705934321617207296 : Int) = (87925982312554615834296875 : Int) * 45532811597440001 * 68719476736 := by decide +kernel
  have hBridge52 : (q11EdgeS005G014082Y * q11EdgeS005G014082P00AtanValue.lo) = N3.frac (87925982312554615834296875) (195561936705934321617207296) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (100127711593438372668010135552000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (195561936705934321617207296 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (100127711593438372668010135552000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-39571447110783149375250174440379 : Int) * 195561936705934321617207296 + (87925982312554615834296875 : Int) * 100127711593438372668010135552000) * (100127711593438372668010135552000 : Int) = (5446655833244813931909825559621 : Int) * 100127711593438372668010135552000 * 195561936705934321617207296 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G014082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G014082Y * q11EdgeS005G014082P00AtanValue.lo)) = N3.frac (5446655833244813931909825559621) (100127711593438372668010135552000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((377522868019 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1821500387533 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082P00LogValue.hi) - (1 : Rat)) = N3.frac (-1821500387533) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (227664057987200005000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (500638557967191863340050677760000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (108623218993522557999 : Int) * (-1821500387533 : Int) * (500638557967191863340050677760000 : Int) = (-197857235491783265611955969026467 : Int) * 227664057987200005000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G014082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082P00LogValue.hi) - (1 : Rat))) = N3.frac (-197857235491783265611955969026467) (500638557967191863340050677760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (45532811597440001 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (1564495493647474572937658368 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (49503717473750000 : Int) * (227347082409 : Int) * (1564495493647474572937658368 : Int) = (703407858503530909016484375 : Int) * 45532811597440001 * 549755813888 := by decide +kernel
  have hBridge72 : (q11EdgeS005G014082Y * q11EdgeS005G014082P00AtanValue.hi) = N3.frac (703407858503530909016484375) (1564495493647474572937658368) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (500638557967191863340050677760000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1564495493647474572937658368 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (500638557967191863340050677760000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-197857235491783265611955969026467 : Int) * 1564495493647474572937658368 + (703407858503530909016484375 : Int) * 500638557967191863340050677760000) * (500638557967191863340050677760000 : Int) = (27233279229346625273319030973533 : Int) * 500638557967191863340050677760000 * 1564495493647474572937658368 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G014082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G014082Y * q11EdgeS005G014082P00AtanValue.hi)) = N3.frac (27233279229346625273319030973533) (500638557967191863340050677760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (100127711593438372668010135552000 : Nat) := by decide +kernel
  have hInt79 : (59810229614 : Int) * 100127711593438372668010135552000 ≤ (5446655833244813931909825559621 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (5446655833244813931909825559621 : Int) * 1099511627776 < ((59810229614 : Int)+1) * 100127711593438372668010135552000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G014082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G014082Y * q11EdgeS005G014082P00AtanValue.lo))) = N3.frac (59810229614) 1099511627776 := root129_rdn_cert (59810229614 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (500638557967191863340050677760000 : Nat) := by decide +kernel
  have hInt83 : ((59810229753 : Int)-1) * 500638557967191863340050677760000 < (27233279229346625273319030973533 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (27233279229346625273319030973533 : Int) * 1099511627776 ≤ (59810229753 : Int) * 500638557967191863340050677760000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G014082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G014082Y * q11EdgeS005G014082P00AtanValue.hi))) = N3.frac (59810229753) 1099511627776 := root129_rup_cert (59810229753 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G014082P00.g.lo = N3.frac (29905114807) (549755813888) := by simp only [q11EdgeS005G014082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (59810229614 : Int) * 549755813888 = (29905114807 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G014082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G014082Y * q11EdgeS005G014082P00AtanValue.lo))) = q11EdgeS005G014082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G014082P00.g.hi = N3.frac (59810229753) (1099511627776) := by simp only [q11EdgeS005G014082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (59810229753 : Int) * 1099511627776 = (59810229753 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G014082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G014082Y * q11EdgeS005G014082P00AtanValue.hi))) = q11EdgeS005G014082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G014082P00.l.lo = N3.frac (377522867447) (2199023255552) := by simp only [q11EdgeS005G014082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (377522867447 : Int) * 2199023255552 = (377522867447 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082P00LogValue.lo) = q11EdgeS005G014082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G014082P00.l.hi = N3.frac (377522868019) (2199023255552) := by simp only [q11EdgeS005G014082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (377522868019 : Int) * 2199023255552 = (377522868019 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082P00LogValue.hi) = q11EdgeS005G014082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G014082P00.a.lo = N3.frac (28418385301) (68719476736) := by simp only [q11EdgeS005G014082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (28418385301 : Int) * 68719476736 = (28418385301 : Int) * 68719476736 := by decide +kernel
  have hBridge110 : q11EdgeS005G014082P00AtanValue.lo = q11EdgeS005G014082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G014082P00.a.hi = N3.frac (227347082409) (549755813888) := by simp only [q11EdgeS005G014082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (227347082409 : Int) * 549755813888 = (227347082409 : Int) * 549755813888 := by decide +kernel
  have hBridge115 : q11EdgeS005G014082P00AtanValue.hi = q11EdgeS005G014082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G014082P00_exact : edge (q11EdgeS005G014082X - pinnedEdge 0) q11EdgeS005G014082Y = q11EdgeS005G014082P00 := by
  rw [q11EdgeS005G014082P00U_exact]
  exact q11EdgeS005G014082P00AtU_exact

end Li2Lean.P0.Q11Data
end
