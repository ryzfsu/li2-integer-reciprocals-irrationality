/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S005G032.Coordinates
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

def q11EdgeS005G032082P05U : Rat := ((-2804309621683359875347 : Rat) / 2984753825286148922500)
def q11EdgeS005G032082P05LogArgument : Rat := ((9376946207784178343997111346208267378370409 : Rat) / 8908755397560298806984888330847911006250000)
def q11EdgeS005G032082P05AtanArgument : Rat := ((-2804309621683359875347 : Rat) / 1229956809615000000000)
theorem q11EdgeS005G032082P05U_exact : q11EdgeS005G032082X - pinnedEdge 5 = q11EdgeS005G032082P05U := by
  have hBridge1 : q11EdgeS005G032082X = N3.frac (-385300049115959136319) (5969507650572297845000) := by simp only [q11EdgeS005G032082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5969507650572297845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2984753825286148922500 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((-385300049115959136319 : Int) * 32 - (28 : Int) * 5969507650572297845000) * (2984753825286148922500 : Int) = (-2804309621683359875347 : Int) * 5969507650572297845000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G032082X - pinnedEdge 5) = N3.frac (-2804309621683359875347) (2984753825286148922500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G032082P05U = N3.frac (-2804309621683359875347) (2984753825286148922500) := by simp only [q11EdgeS005G032082P05U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (2984753825286148922500 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2984753825286148922500 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-2804309621683359875347 : Int) * 2984753825286148922500 = (-2804309621683359875347 : Int) * 2984753825286148922500 := by decide +kernel
  have hBridge12 : (q11EdgeS005G032082X - pinnedEdge 5) = q11EdgeS005G032082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G032082P05LogArgument_exact : q11EdgeS005G032082P05U ^ 2 + q11EdgeS005G032082Y ^ 2 = q11EdgeS005G032082P05LogArgument := by
  have hBridge1 : q11EdgeS005G032082P05U = N3.frac (-2804309621683359875347) (2984753825286148922500) := by simp only [q11EdgeS005G032082P05U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2984753825286148922500 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2984753825286148922500 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (8908755397560298806984888330847911006250000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-2804309621683359875347 : Int) * (-2804309621683359875347 : Int) * (8908755397560298806984888330847911006250000 : Int) = (7864152454265868987548886346208267378370409 : Int) * 2984753825286148922500 * 2984753825286148922500 := by decide +kernel
  have hBridge6 : (q11EdgeS005G032082P05U * q11EdgeS005G032082P05U) = N3.frac (7864152454265868987548886346208267378370409) (8908755397560298806984888330847911006250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082P05U ^ 2) = (q11EdgeS005G032082P05U * q11EdgeS005G032082P05U) := pow_two q11EdgeS005G032082P05U
  have hBridge8 : (q11EdgeS005G032082P05U ^ 2) = N3.frac (7864152454265868987548886346208267378370409) (8908755397560298806984888330847911006250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G032082Y = N3.frac (2148396174000000) (5213543799626461) := by simp only [q11EdgeS005G032082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (5213543799626461 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (5213543799626461 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (27181038950623516125123131384521 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2148396174000000 : Int) * (2148396174000000 : Int) * (27181038950623516125123131384521 : Int) = (4615606120457838276000000000000 : Int) * 5213543799626461 * 5213543799626461 := by decide +kernel
  have hBridge14 : (q11EdgeS005G032082Y * q11EdgeS005G032082Y) = N3.frac (4615606120457838276000000000000) (27181038950623516125123131384521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G032082Y ^ 2) = (q11EdgeS005G032082Y * q11EdgeS005G032082Y) := pow_two q11EdgeS005G032082Y
  have hBridge16 : (q11EdgeS005G032082Y ^ 2) = N3.frac (4615606120457838276000000000000) (27181038950623516125123131384521) := hBridge15.trans hBridge14
  have hInt17 : (8908755397560298806984888330847911006250000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (27181038950623516125123131384521 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8908755397560298806984888330847911006250000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((7864152454265868987548886346208267378370409 : Int) * 27181038950623516125123131384521 + (4615606120457838276000000000000 : Int) * 8908755397560298806984888330847911006250000) * (8908755397560298806984888330847911006250000 : Int) = (9376946207784178343997111346208267378370409 : Int) * 8908755397560298806984888330847911006250000 * 27181038950623516125123131384521 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G032082P05U ^ 2) + (q11EdgeS005G032082Y ^ 2)) = N3.frac (9376946207784178343997111346208267378370409) (8908755397560298806984888330847911006250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G032082P05LogArgument = N3.frac (9376946207784178343997111346208267378370409) (8908755397560298806984888330847911006250000) := by simp only [q11EdgeS005G032082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (8908755397560298806984888330847911006250000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (8908755397560298806984888330847911006250000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (9376946207784178343997111346208267378370409 : Int) * 8908755397560298806984888330847911006250000 = (9376946207784178343997111346208267378370409 : Int) * 8908755397560298806984888330847911006250000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G032082P05U ^ 2) + (q11EdgeS005G032082Y ^ 2)) = q11EdgeS005G032082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G032082P05AtanArgument_exact : q11EdgeS005G032082P05U / q11EdgeS005G032082Y = q11EdgeS005G032082P05AtanArgument := by
  have hBridge1 : q11EdgeS005G032082P05U = N3.frac (-2804309621683359875347) (2984753825286148922500) := by simp only [q11EdgeS005G032082P05U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G032082Y = N3.frac (2148396174000000) (5213543799626461) := by simp only [q11EdgeS005G032082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (2984753825286148922500 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5213543799626461 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1229956809615000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (2148396174000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-2804309621683359875347 : Int) * 5213543799626461 * (1229956809615000000000 : Int) = (-2804309621683359875347 : Int) * 2984753825286148922500 * (2148396174000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G032082P05U / q11EdgeS005G032082Y) = N3.frac (-2804309621683359875347) (1229956809615000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G032082P05AtanArgument = N3.frac (-2804309621683359875347) (1229956809615000000000) := by simp only [q11EdgeS005G032082P05AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1229956809615000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1229956809615000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-2804309621683359875347 : Int) * 1229956809615000000000 = (-2804309621683359875347 : Int) * 1229956809615000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G032082P05U / q11EdgeS005G032082Y) = q11EdgeS005G032082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G032082P05LogK : Int := 0
def q11EdgeS005G032082P05LogDown : Rat := ((1157295371619 : Rat) / 1099511627776)
def q11EdgeS005G032082P05LogUp : Rat := ((289323842905 : Rat) / 274877906944)
def q11EdgeS005G032082P05LogY : Rat := ((57783743843 : Rat) / 2256806999395)
theorem q11EdgeS005G032082P05LogK_exact : logRed q11EdgeS005G032082P05LogArgument = q11EdgeS005G032082P05LogK := by
  have hBridge1 : q11EdgeS005G032082P05LogArgument = N3.frac (9376946207784178343997111346208267378370409) (8908755397560298806984888330847911006250000) := by simp only [q11EdgeS005G032082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (8908755397560298806984888330847911006250000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-2536307393172255321917186584939550679319511 : Int) * 9376946207784178343997111346208267378370409 + (2669600514421417623593085144940850059907715 : Int) * 8908755397560298806984888330847911006250000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G032082P05LogArgument.num = (9376946207784178343997111346208267378370409 : Int) ∧ q11EdgeS005G032082P05LogArgument.den = (8908755397560298806984888330847911006250000 : Nat) := N3.canonical hInt2 (-2536307393172255321917186584939550679319511) (2669600514421417623593085144940850059907715) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 142 ≤ 9376946207784178343997111346208267378370409 := by decide +kernel
  have hInt6 : (9376946207784178343997111346208267378370409 : Nat) < 2 ^ (142 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 9376946207784178343997111346208267378370409 = 142 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 142 ≤ 8908755397560298806984888330847911006250000 := by decide +kernel
  have hInt9 : (8908755397560298806984888330847911006250000 : Nat) < 2 ^ (142 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 8908755397560298806984888330847911006250000 = 142 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (8908755397560298806984888330847911006250000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8908755397560298806984888330847911006250000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (9376946207784178343997111346208267378370409 : Int) * 1 * (8908755397560298806984888330847911006250000 : Int) = (9376946207784178343997111346208267378370409 : Int) * 8908755397560298806984888330847911006250000 * (1 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G032082P05LogArgument / pow2z (0 : Int)) = N3.frac (9376946207784178343997111346208267378370409) (8908755397560298806984888330847911006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (8908755397560298806984888330847911006250000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (9376946207784178343997111346208267378370409 : Int) * 3 ≤ (4 : Int) * 8908755397560298806984888330847911006250000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G032082P05LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (8908755397560298806984888330847911006250000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 8908755397560298806984888330847911006250000 ≤ (9376946207784178343997111346208267378370409 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G032082P05LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (142 : Int) - 142 = 0 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G032082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G032082P05LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 9376946207784178343997111346208267378370409 : Int) - (Nat.log2 8908755397560298806984888330847911006250000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G032082P05LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS005G032082P05LogDown_exact : rdn (q11EdgeS005G032082P05LogArgument / pow2z q11EdgeS005G032082P05LogK) = q11EdgeS005G032082P05LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G032082P05LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G032082P05LogK]
  have hBridge8 : pow2z q11EdgeS005G032082P05LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G032082P05LogArgument = N3.frac (9376946207784178343997111346208267378370409) (8908755397560298806984888330847911006250000) := by simp only [q11EdgeS005G032082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (8908755397560298806984888330847911006250000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (8908755397560298806984888330847911006250000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9376946207784178343997111346208267378370409 : Int) * 1 * (8908755397560298806984888330847911006250000 : Int) = (9376946207784178343997111346208267378370409 : Int) * 8908755397560298806984888330847911006250000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G032082P05LogArgument / pow2z q11EdgeS005G032082P05LogK) = N3.frac (9376946207784178343997111346208267378370409) (8908755397560298806984888330847911006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (8908755397560298806984888330847911006250000 : Nat) := by decide +kernel
  have hInt17 : (1157295371619 : Int) * 8908755397560298806984888330847911006250000 ≤ (9376946207784178343997111346208267378370409 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (9376946207784178343997111346208267378370409 : Int) * 1099511627776 < ((1157295371619 : Int)+1) * 8908755397560298806984888330847911006250000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G032082P05LogArgument / pow2z q11EdgeS005G032082P05LogK)) = N3.frac (1157295371619) 1099511627776 := root129_rdn_cert (1157295371619 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G032082P05LogDown = N3.frac (1157295371619) (1099511627776) := by simp only [q11EdgeS005G032082P05LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1157295371619 : Int) * 1099511627776 = (1157295371619 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G032082P05LogArgument / pow2z q11EdgeS005G032082P05LogK)) = q11EdgeS005G032082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G032082P05LogUp_exact : rup (q11EdgeS005G032082P05LogArgument / pow2z q11EdgeS005G032082P05LogK) = q11EdgeS005G032082P05LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G032082P05LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G032082P05LogK]
  have hBridge8 : pow2z q11EdgeS005G032082P05LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G032082P05LogArgument = N3.frac (9376946207784178343997111346208267378370409) (8908755397560298806984888330847911006250000) := by simp only [q11EdgeS005G032082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (8908755397560298806984888330847911006250000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (8908755397560298806984888330847911006250000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9376946207784178343997111346208267378370409 : Int) * 1 * (8908755397560298806984888330847911006250000 : Int) = (9376946207784178343997111346208267378370409 : Int) * 8908755397560298806984888330847911006250000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G032082P05LogArgument / pow2z q11EdgeS005G032082P05LogK) = N3.frac (9376946207784178343997111346208267378370409) (8908755397560298806984888330847911006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (8908755397560298806984888330847911006250000 : Nat) := by decide +kernel
  have hInt17 : ((1157295371620 : Int)-1) * 8908755397560298806984888330847911006250000 < (9376946207784178343997111346208267378370409 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (9376946207784178343997111346208267378370409 : Int) * 1099511627776 ≤ (1157295371620 : Int) * 8908755397560298806984888330847911006250000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G032082P05LogArgument / pow2z q11EdgeS005G032082P05LogK)) = N3.frac (1157295371620) 1099511627776 := root129_rup_cert (1157295371620 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G032082P05LogUp = N3.frac (289323842905) (274877906944) := by simp only [q11EdgeS005G032082P05LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1157295371620 : Int) * 274877906944 = (289323842905 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G032082P05LogArgument / pow2z q11EdgeS005G032082P05LogK)) = q11EdgeS005G032082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G032082P05LogY_exact : logCoordinate q11EdgeS005G032082P05LogDown = q11EdgeS005G032082P05LogY := by
  have hBridge1 : q11EdgeS005G032082P05LogDown = N3.frac (1157295371619) (1099511627776) := by simp only [q11EdgeS005G032082P05LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1157295371619 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (57783743843 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G032082P05LogDown - (1 : Rat)) = N3.frac (57783743843) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((1157295371619 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2256806999395 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G032082P05LogDown + (1 : Rat)) = N3.frac (2256806999395) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2256806999395 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2256806999395 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (57783743843 : Int) * 1099511627776 * (2256806999395 : Int) = (57783743843 : Int) * 1099511627776 * (2256806999395 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G032082P05LogDown - (1 : Rat)) / (q11EdgeS005G032082P05LogDown + (1 : Rat))) = N3.frac (57783743843) (2256806999395) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G032082P05LogDown = ((q11EdgeS005G032082P05LogDown - (1 : Rat)) / (q11EdgeS005G032082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G032082P05LogDown = N3.frac (57783743843) (2256806999395) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G032082P05LogY = N3.frac (57783743843) (2256806999395) := by simp only [q11EdgeS005G032082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2256806999395 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2256806999395 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (57783743843 : Int) * 2256806999395 = (57783743843 : Int) * 2256806999395 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G032082P05LogDown = q11EdgeS005G032082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G032082P05LogH0 : Rat := ((339370686344065816943858590380558999964475338437579845612991903699167772276091604501725796557905420590527987533187568237480516 : Rat) / 339296512373449527118604124381317110846202620222731817699041605573695284004419166471609629286572095625922595433348739248046875)
def q11EdgeS005G032082P05LogH1 : Rat := ((22214685780912160190452359319622848130031100494426336370263441269908014193581389460895918990696074209 : Rat) / 66617841263494278383174688290204552795020103077306257155726144026814312521018077097161309704663671875)
def q11EdgeS005G032082P05LogH2 : Rat := ((2617189282323587880184478682126123816096233999024944794820954736984400374816 : Rat) / 13079818426555086268364497782516778887173494174229050628283281787151490296875)
def q11EdgeS005G032082P05LogH3 : Rat := ((2569415741323580947490347270321138240485694160856863 : Rat) / 17976739080523217752474233944304377612068438690333125)
def q11EdgeS005G032082P05LogH4 : Rat := ((56055006807173519797704116 : Rat) / 504224605419308089506236475)
def q11EdgeS005G032082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G032082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G032082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G032082P05LogP1 : Rat := ((3338961052513440408649 : Rat) / 5093177832518263530366025)
def q11EdgeS005G032082P05LogP2 : Rat := ((11148660910201661758267570930729652114005201 : Rat) / 25940460433655436872257191838823055717270474300625)
def q11EdgeS005G032082P05LogP3 : Rat := ((37224944566842391090156331838517475823131255717587889137551383449 : Rat) / 132119378046010972407722199823401806941146405800293440689730119062136265625)
def q11EdgeS005G032082P05LogP4 : Rat := ((124292640090658545222919742176903548815250165789834762799580783520286118837289855050401 : Rat) / 672907487510043215991663518082874270656768717952588456118445899260750631525435122193548582875390625)
def q11EdgeS005G032082P05LogP5 : Rat := ((415008284376779495450520480717342402678940126161961455429756478563881543470497660885234715898591865931318249 : Rat) / 3427237498721712395137415397791081927739420406290220380798400056299952363681001681531410396834061571979016115488371103515625)
def q11EdgeS005G032082P05LogP6 : Rat := ((1385696498004488851624633144674202575472337749787486074327991909404714333858031149084023734943996957609931765315281410733831135601 : Rat) / 17455530055264766113483848456823286760223974679211701504395834801057370267768026115370853034172308579551053313608504923038668771354634255820556640625)
theorem q11EdgeS005G032082P05LogH6_exact : hsum (q11EdgeS005G032082P05LogY ^ 2) 6 0 = q11EdgeS005G032082P05LogH6 := by
  have hBridge1 : q11EdgeS005G032082P05LogY = N3.frac (57783743843) (2256806999395) := by simp only [q11EdgeS005G032082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2256806999395 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2256806999395 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5093177832518263530366025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (57783743843 : Int) * (57783743843 : Int) * (5093177832518263530366025 : Int) = (3338961052513440408649 : Int) * 2256806999395 * 2256806999395 := by decide +kernel
  have hBridge6 : (q11EdgeS005G032082P05LogY * q11EdgeS005G032082P05LogY) = N3.frac (3338961052513440408649) (5093177832518263530366025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082P05LogY ^ 2) = (q11EdgeS005G032082P05LogY * q11EdgeS005G032082P05LogY) := pow_two q11EdgeS005G032082P05LogY
  have hBridge8 : (q11EdgeS005G032082P05LogY ^ 2) = N3.frac (3338961052513440408649) (5093177832518263530366025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G032082P05LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G032082P05LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G032082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G032082P05LogH5_exact : hsum (q11EdgeS005G032082P05LogY ^ 2) 5 1 = q11EdgeS005G032082P05LogH5 := by
  have hBridge1 : q11EdgeS005G032082P05LogY = N3.frac (57783743843) (2256806999395) := by simp only [q11EdgeS005G032082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2256806999395 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2256806999395 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5093177832518263530366025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (57783743843 : Int) * (57783743843 : Int) * (5093177832518263530366025 : Int) = (3338961052513440408649 : Int) * 2256806999395 * 2256806999395 := by decide +kernel
  have hBridge6 : (q11EdgeS005G032082P05LogY * q11EdgeS005G032082P05LogY) = N3.frac (3338961052513440408649) (5093177832518263530366025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082P05LogY ^ 2) = (q11EdgeS005G032082P05LogY * q11EdgeS005G032082P05LogY) := pow_two q11EdgeS005G032082P05LogY
  have hBridge8 : (q11EdgeS005G032082P05LogY ^ 2) = N3.frac (3338961052513440408649) (5093177832518263530366025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G032082P05LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G032082P05LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G032082P05LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G032082P05LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5093177832518263530366025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (3338961052513440408649 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5093177832518263530366025 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G032082P05LogY ^ 2) * q11EdgeS005G032082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G032082P05LogY ^ 2) * q11EdgeS005G032082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G032082P05LogY ^ 2) * q11EdgeS005G032082P05LogH6)) = q11EdgeS005G032082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G032082P05LogY ^ 2) 5 0 q11EdgeS005G032082P05LogH6 q11EdgeS005G032082P05LogH5 q11EdgeS005G032082P05LogH6_exact hBridge32
theorem q11EdgeS005G032082P05LogH4_exact : hsum (q11EdgeS005G032082P05LogY ^ 2) 4 2 = q11EdgeS005G032082P05LogH4 := by
  have hBridge1 : q11EdgeS005G032082P05LogY = N3.frac (57783743843) (2256806999395) := by simp only [q11EdgeS005G032082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2256806999395 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2256806999395 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5093177832518263530366025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (57783743843 : Int) * (57783743843 : Int) * (5093177832518263530366025 : Int) = (3338961052513440408649 : Int) * 2256806999395 * 2256806999395 := by decide +kernel
  have hBridge6 : (q11EdgeS005G032082P05LogY * q11EdgeS005G032082P05LogY) = N3.frac (3338961052513440408649) (5093177832518263530366025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082P05LogY ^ 2) = (q11EdgeS005G032082P05LogY * q11EdgeS005G032082P05LogY) := pow_two q11EdgeS005G032082P05LogY
  have hBridge8 : (q11EdgeS005G032082P05LogY ^ 2) = N3.frac (3338961052513440408649) (5093177832518263530366025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G032082P05LogH4 = N3.frac (56055006807173519797704116) (504224605419308089506236475) := by simp only [q11EdgeS005G032082P05LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G032082P05LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G032082P05LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5093177832518263530366025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (56024956157700898834026275 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (3338961052513440408649 : Int) * (1 : Int) * (56024956157700898834026275 : Int) = (3338961052513440408649 : Int) * 5093177832518263530366025 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G032082P05LogY ^ 2) * q11EdgeS005G032082P05LogH5) = N3.frac (3338961052513440408649) (56024956157700898834026275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (56024956157700898834026275 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (504224605419308089506236475 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 56024956157700898834026275 + (3338961052513440408649 : Int) * 9) * (504224605419308089506236475 : Int) = (56055006807173519797704116 : Int) * 9 * 56024956157700898834026275 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G032082P05LogY ^ 2) * q11EdgeS005G032082P05LogH5)) = N3.frac (56055006807173519797704116) (504224605419308089506236475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (504224605419308089506236475 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (504224605419308089506236475 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (56055006807173519797704116 : Int) * 504224605419308089506236475 = (56055006807173519797704116 : Int) * 504224605419308089506236475 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G032082P05LogY ^ 2) * q11EdgeS005G032082P05LogH5)) = q11EdgeS005G032082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G032082P05LogY ^ 2) 4 1 q11EdgeS005G032082P05LogH5 q11EdgeS005G032082P05LogH4 q11EdgeS005G032082P05LogH5_exact hBridge32
theorem q11EdgeS005G032082P05LogH3_exact : hsum (q11EdgeS005G032082P05LogY ^ 2) 3 3 = q11EdgeS005G032082P05LogH3 := by
  have hBridge1 : q11EdgeS005G032082P05LogY = N3.frac (57783743843) (2256806999395) := by simp only [q11EdgeS005G032082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2256806999395 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2256806999395 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5093177832518263530366025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (57783743843 : Int) * (57783743843 : Int) * (5093177832518263530366025 : Int) = (3338961052513440408649 : Int) * 2256806999395 * 2256806999395 := by decide +kernel
  have hBridge6 : (q11EdgeS005G032082P05LogY * q11EdgeS005G032082P05LogY) = N3.frac (3338961052513440408649) (5093177832518263530366025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082P05LogY ^ 2) = (q11EdgeS005G032082P05LogY * q11EdgeS005G032082P05LogY) := pow_two q11EdgeS005G032082P05LogY
  have hBridge8 : (q11EdgeS005G032082P05LogY ^ 2) = N3.frac (3338961052513440408649) (5093177832518263530366025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G032082P05LogH3 = N3.frac (2569415741323580947490347270321138240485694160856863) (17976739080523217752474233944304377612068438690333125) := by simp only [q11EdgeS005G032082P05LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G032082P05LogH4 = N3.frac (56055006807173519797704116) (504224605419308089506236475) := by simp only [q11EdgeS005G032082P05LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5093177832518263530366025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (504224605419308089506236475 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2568105582931888250353461992043482516009776955761875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (3338961052513440408649 : Int) * (56055006807173519797704116 : Int) * (2568105582931888250353461992043482516009776955761875 : Int) = (187165484527528162412182611093674925131029299284 : Int) * 5093177832518263530366025 * 504224605419308089506236475 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G032082P05LogY ^ 2) * q11EdgeS005G032082P05LogH4) = N3.frac (187165484527528162412182611093674925131029299284) (2568105582931888250353461992043482516009776955761875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2568105582931888250353461992043482516009776955761875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (17976739080523217752474233944304377612068438690333125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 2568105582931888250353461992043482516009776955761875 + (187165484527528162412182611093674925131029299284 : Int) * 7) * (17976739080523217752474233944304377612068438690333125 : Int) = (2569415741323580947490347270321138240485694160856863 : Int) * 7 * 2568105582931888250353461992043482516009776955761875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G032082P05LogY ^ 2) * q11EdgeS005G032082P05LogH4)) = N3.frac (2569415741323580947490347270321138240485694160856863) (17976739080523217752474233944304377612068438690333125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (17976739080523217752474233944304377612068438690333125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (17976739080523217752474233944304377612068438690333125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2569415741323580947490347270321138240485694160856863 : Int) * 17976739080523217752474233944304377612068438690333125 = (2569415741323580947490347270321138240485694160856863 : Int) * 17976739080523217752474233944304377612068438690333125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G032082P05LogY ^ 2) * q11EdgeS005G032082P05LogH4)) = q11EdgeS005G032082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G032082P05LogY ^ 2) 3 2 q11EdgeS005G032082P05LogH4 q11EdgeS005G032082P05LogH3 q11EdgeS005G032082P05LogH4_exact hBridge32
theorem q11EdgeS005G032082P05LogH2_exact : hsum (q11EdgeS005G032082P05LogY ^ 2) 2 4 = q11EdgeS005G032082P05LogH2 := by
  have hBridge1 : q11EdgeS005G032082P05LogY = N3.frac (57783743843) (2256806999395) := by simp only [q11EdgeS005G032082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2256806999395 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2256806999395 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5093177832518263530366025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (57783743843 : Int) * (57783743843 : Int) * (5093177832518263530366025 : Int) = (3338961052513440408649 : Int) * 2256806999395 * 2256806999395 := by decide +kernel
  have hBridge6 : (q11EdgeS005G032082P05LogY * q11EdgeS005G032082P05LogY) = N3.frac (3338961052513440408649) (5093177832518263530366025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082P05LogY ^ 2) = (q11EdgeS005G032082P05LogY * q11EdgeS005G032082P05LogY) := pow_two q11EdgeS005G032082P05LogY
  have hBridge8 : (q11EdgeS005G032082P05LogY ^ 2) = N3.frac (3338961052513440408649) (5093177832518263530366025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G032082P05LogH2 = N3.frac (2617189282323587880184478682126123816096233999024944794820954736984400374816) (13079818426555086268364497782516778887173494174229050628283281787151490296875) := by simp only [q11EdgeS005G032082P05LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G032082P05LogH3 = N3.frac (2569415741323580947490347270321138240485694160856863) (17976739080523217752474233944304377612068438690333125) := by simp only [q11EdgeS005G032082P05LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5093177832518263530366025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (17976739080523217752474233944304377612068438690333125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (13079818426555086268364497782516778887173494174229050628283281787151490296875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (3338961052513440408649 : Int) * (2569415741323580947490347270321138240485694160856863 : Int) * (13079818426555086268364497782516778887173494174229050628283281787151490296875 : Int) = (1225597012570626511579125622768038661535164179134669164298379554102315441 : Int) * 5093177832518263530366025 * 17976739080523217752474233944304377612068438690333125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G032082P05LogY ^ 2) * q11EdgeS005G032082P05LogH3) = N3.frac (1225597012570626511579125622768038661535164179134669164298379554102315441) (13079818426555086268364497782516778887173494174229050628283281787151490296875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (13079818426555086268364497782516778887173494174229050628283281787151490296875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (13079818426555086268364497782516778887173494174229050628283281787151490296875 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 13079818426555086268364497782516778887173494174229050628283281787151490296875 + (1225597012570626511579125622768038661535164179134669164298379554102315441 : Int) * 5) * (13079818426555086268364497782516778887173494174229050628283281787151490296875 : Int) = (2617189282323587880184478682126123816096233999024944794820954736984400374816 : Int) * 5 * 13079818426555086268364497782516778887173494174229050628283281787151490296875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G032082P05LogY ^ 2) * q11EdgeS005G032082P05LogH3)) = N3.frac (2617189282323587880184478682126123816096233999024944794820954736984400374816) (13079818426555086268364497782516778887173494174229050628283281787151490296875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13079818426555086268364497782516778887173494174229050628283281787151490296875 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (13079818426555086268364497782516778887173494174229050628283281787151490296875 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2617189282323587880184478682126123816096233999024944794820954736984400374816 : Int) * 13079818426555086268364497782516778887173494174229050628283281787151490296875 = (2617189282323587880184478682126123816096233999024944794820954736984400374816 : Int) * 13079818426555086268364497782516778887173494174229050628283281787151490296875 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G032082P05LogY ^ 2) * q11EdgeS005G032082P05LogH3)) = q11EdgeS005G032082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G032082P05LogY ^ 2) 2 3 q11EdgeS005G032082P05LogH3 q11EdgeS005G032082P05LogH2 q11EdgeS005G032082P05LogH3_exact hBridge32
theorem q11EdgeS005G032082P05LogH1_exact : hsum (q11EdgeS005G032082P05LogY ^ 2) 1 5 = q11EdgeS005G032082P05LogH1 := by
  have hBridge1 : q11EdgeS005G032082P05LogY = N3.frac (57783743843) (2256806999395) := by simp only [q11EdgeS005G032082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2256806999395 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2256806999395 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5093177832518263530366025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (57783743843 : Int) * (57783743843 : Int) * (5093177832518263530366025 : Int) = (3338961052513440408649 : Int) * 2256806999395 * 2256806999395 := by decide +kernel
  have hBridge6 : (q11EdgeS005G032082P05LogY * q11EdgeS005G032082P05LogY) = N3.frac (3338961052513440408649) (5093177832518263530366025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082P05LogY ^ 2) = (q11EdgeS005G032082P05LogY * q11EdgeS005G032082P05LogY) := pow_two q11EdgeS005G032082P05LogY
  have hBridge8 : (q11EdgeS005G032082P05LogY ^ 2) = N3.frac (3338961052513440408649) (5093177832518263530366025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G032082P05LogH1 = N3.frac (22214685780912160190452359319622848130031100494426336370263441269908014193581389460895918990696074209) (66617841263494278383174688290204552795020103077306257155726144026814312521018077097161309704663671875) := by simp only [q11EdgeS005G032082P05LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G032082P05LogH2 = N3.frac (2617189282323587880184478682126123816096233999024944794820954736984400374816) (13079818426555086268364497782516778887173494174229050628283281787151490296875) := by simp only [q11EdgeS005G032082P05LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5093177832518263530366025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (13079818426555086268364497782516778887173494174229050628283281787151490296875 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (66617841263494278383174688290204552795020103077306257155726144026814312521018077097161309704663671875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (3338961052513440408649 : Int) * (2617189282323587880184478682126123816096233999024944794820954736984400374816 : Int) * (66617841263494278383174688290204552795020103077306257155726144026814312521018077097161309704663671875 : Int) = (8738693080734062727463222887997198357732801990917318354726594303243353242030428508815755808183584 : Int) * 5093177832518263530366025 * 13079818426555086268364497782516778887173494174229050628283281787151490296875 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G032082P05LogY ^ 2) * q11EdgeS005G032082P05LogH2) = N3.frac (8738693080734062727463222887997198357732801990917318354726594303243353242030428508815755808183584) (66617841263494278383174688290204552795020103077306257155726144026814312521018077097161309704663671875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (66617841263494278383174688290204552795020103077306257155726144026814312521018077097161309704663671875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (66617841263494278383174688290204552795020103077306257155726144026814312521018077097161309704663671875 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 66617841263494278383174688290204552795020103077306257155726144026814312521018077097161309704663671875 + (8738693080734062727463222887997198357732801990917318354726594303243353242030428508815755808183584 : Int) * 3) * (66617841263494278383174688290204552795020103077306257155726144026814312521018077097161309704663671875 : Int) = (22214685780912160190452359319622848130031100494426336370263441269908014193581389460895918990696074209 : Int) * 3 * 66617841263494278383174688290204552795020103077306257155726144026814312521018077097161309704663671875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G032082P05LogY ^ 2) * q11EdgeS005G032082P05LogH2)) = N3.frac (22214685780912160190452359319622848130031100494426336370263441269908014193581389460895918990696074209) (66617841263494278383174688290204552795020103077306257155726144026814312521018077097161309704663671875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (66617841263494278383174688290204552795020103077306257155726144026814312521018077097161309704663671875 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (66617841263494278383174688290204552795020103077306257155726144026814312521018077097161309704663671875 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (22214685780912160190452359319622848130031100494426336370263441269908014193581389460895918990696074209 : Int) * 66617841263494278383174688290204552795020103077306257155726144026814312521018077097161309704663671875 = (22214685780912160190452359319622848130031100494426336370263441269908014193581389460895918990696074209 : Int) * 66617841263494278383174688290204552795020103077306257155726144026814312521018077097161309704663671875 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G032082P05LogY ^ 2) * q11EdgeS005G032082P05LogH2)) = q11EdgeS005G032082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G032082P05LogY ^ 2) 1 4 q11EdgeS005G032082P05LogH2 q11EdgeS005G032082P05LogH1 q11EdgeS005G032082P05LogH2_exact hBridge32
theorem q11EdgeS005G032082P05LogH0_exact : hsum (q11EdgeS005G032082P05LogY ^ 2) 0 6 = q11EdgeS005G032082P05LogH0 := by
  have hBridge1 : q11EdgeS005G032082P05LogY = N3.frac (57783743843) (2256806999395) := by simp only [q11EdgeS005G032082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2256806999395 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2256806999395 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5093177832518263530366025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (57783743843 : Int) * (57783743843 : Int) * (5093177832518263530366025 : Int) = (3338961052513440408649 : Int) * 2256806999395 * 2256806999395 := by decide +kernel
  have hBridge6 : (q11EdgeS005G032082P05LogY * q11EdgeS005G032082P05LogY) = N3.frac (3338961052513440408649) (5093177832518263530366025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082P05LogY ^ 2) = (q11EdgeS005G032082P05LogY * q11EdgeS005G032082P05LogY) := pow_two q11EdgeS005G032082P05LogY
  have hBridge8 : (q11EdgeS005G032082P05LogY ^ 2) = N3.frac (3338961052513440408649) (5093177832518263530366025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G032082P05LogH0 = N3.frac (339370686344065816943858590380558999964475338437579845612991903699167772276091604501725796557905420590527987533187568237480516) (339296512373449527118604124381317110846202620222731817699041605573695284004419166471609629286572095625922595433348739248046875) := by simp only [q11EdgeS005G032082P05LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G032082P05LogH1 = N3.frac (22214685780912160190452359319622848130031100494426336370263441269908014193581389460895918990696074209) (66617841263494278383174688290204552795020103077306257155726144026814312521018077097161309704663671875) := by simp only [q11EdgeS005G032082P05LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5093177832518263530366025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (66617841263494278383174688290204552795020103077306257155726144026814312521018077097161309704663671875 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (339296512373449527118604124381317110846202620222731817699041605573695284004419166471609629286572095625922595433348739248046875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (3338961052513440408649 : Int) * (22214685780912160190452359319622848130031100494426336370263441269908014193581389460895918990696074209 : Int) * (339296512373449527118604124381317110846202620222731817699041605573695284004419166471609629286572095625922595433348739248046875 : Int) = (74173970616289825254465999241889118272718214848027913950298125472488271672438030116167271333324964605392099838828989433641 : Int) * 5093177832518263530366025 * 66617841263494278383174688290204552795020103077306257155726144026814312521018077097161309704663671875 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G032082P05LogY ^ 2) * q11EdgeS005G032082P05LogH1) = N3.frac (74173970616289825254465999241889118272718214848027913950298125472488271672438030116167271333324964605392099838828989433641) (339296512373449527118604124381317110846202620222731817699041605573695284004419166471609629286572095625922595433348739248046875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (339296512373449527118604124381317110846202620222731817699041605573695284004419166471609629286572095625922595433348739248046875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (339296512373449527118604124381317110846202620222731817699041605573695284004419166471609629286572095625922595433348739248046875 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 339296512373449527118604124381317110846202620222731817699041605573695284004419166471609629286572095625922595433348739248046875 + (74173970616289825254465999241889118272718214848027913950298125472488271672438030116167271333324964605392099838828989433641 : Int) * 1) * (339296512373449527118604124381317110846202620222731817699041605573695284004419166471609629286572095625922595433348739248046875 : Int) = (339370686344065816943858590380558999964475338437579845612991903699167772276091604501725796557905420590527987533187568237480516 : Int) * 1 * 339296512373449527118604124381317110846202620222731817699041605573695284004419166471609629286572095625922595433348739248046875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G032082P05LogY ^ 2) * q11EdgeS005G032082P05LogH1)) = N3.frac (339370686344065816943858590380558999964475338437579845612991903699167772276091604501725796557905420590527987533187568237480516) (339296512373449527118604124381317110846202620222731817699041605573695284004419166471609629286572095625922595433348739248046875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (339296512373449527118604124381317110846202620222731817699041605573695284004419166471609629286572095625922595433348739248046875 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (339296512373449527118604124381317110846202620222731817699041605573695284004419166471609629286572095625922595433348739248046875 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (339370686344065816943858590380558999964475338437579845612991903699167772276091604501725796557905420590527987533187568237480516 : Int) * 339296512373449527118604124381317110846202620222731817699041605573695284004419166471609629286572095625922595433348739248046875 = (339370686344065816943858590380558999964475338437579845612991903699167772276091604501725796557905420590527987533187568237480516 : Int) * 339296512373449527118604124381317110846202620222731817699041605573695284004419166471609629286572095625922595433348739248046875 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G032082P05LogY ^ 2) * q11EdgeS005G032082P05LogH1)) = q11EdgeS005G032082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G032082P05LogY ^ 2) 0 5 q11EdgeS005G032082P05LogH1 q11EdgeS005G032082P05LogH0 q11EdgeS005G032082P05LogH1_exact hBridge32
theorem q11EdgeS005G032082P05LogP0_exact : (q11EdgeS005G032082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G032082P05LogP0 := by
  have hBridge1 : q11EdgeS005G032082P05LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G032082P05LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G032082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G032082P05LogP1_exact : (q11EdgeS005G032082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G032082P05LogP1 := by
  have hBridge1 : q11EdgeS005G032082P05LogP1 = N3.frac (3338961052513440408649) (5093177832518263530366025) := by simp only [q11EdgeS005G032082P05LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G032082P05LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G032082P05LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G032082P05LogY = N3.frac (57783743843) (2256806999395) := by simp only [q11EdgeS005G032082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2256806999395 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2256806999395 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5093177832518263530366025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (57783743843 : Int) * (57783743843 : Int) * (5093177832518263530366025 : Int) = (3338961052513440408649 : Int) * 2256806999395 * 2256806999395 := by decide +kernel
  have hBridge8 : (q11EdgeS005G032082P05LogY * q11EdgeS005G032082P05LogY) = N3.frac (3338961052513440408649) (5093177832518263530366025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G032082P05LogY ^ 2) = (q11EdgeS005G032082P05LogY * q11EdgeS005G032082P05LogY) := pow_two q11EdgeS005G032082P05LogY
  have hBridge10 : (q11EdgeS005G032082P05LogY ^ 2) = N3.frac (3338961052513440408649) (5093177832518263530366025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5093177832518263530366025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (5093177832518263530366025 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (3338961052513440408649 : Int) * (5093177832518263530366025 : Int) = (3338961052513440408649 : Int) * 1 * 5093177832518263530366025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G032082P05LogP0 * (q11EdgeS005G032082P05LogY ^ 2)) = N3.frac (3338961052513440408649) (5093177832518263530366025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5093177832518263530366025 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (5093177832518263530366025 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3338961052513440408649 : Int) * 5093177832518263530366025 = (3338961052513440408649 : Int) * 5093177832518263530366025 := by decide +kernel
  have hBridge19 : (q11EdgeS005G032082P05LogP0 * (q11EdgeS005G032082P05LogY ^ 2)) = q11EdgeS005G032082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G032082P05LogY ^ 2) 0 q11EdgeS005G032082P05LogP0 q11EdgeS005G032082P05LogP1 q11EdgeS005G032082P05LogP0_exact hBridge19
theorem q11EdgeS005G032082P05LogP2_exact : (q11EdgeS005G032082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G032082P05LogP2 := by
  have hBridge1 : q11EdgeS005G032082P05LogP2 = N3.frac (11148660910201661758267570930729652114005201) (25940460433655436872257191838823055717270474300625) := by simp only [q11EdgeS005G032082P05LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G032082P05LogP1 = N3.frac (3338961052513440408649) (5093177832518263530366025) := by simp only [q11EdgeS005G032082P05LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G032082P05LogY = N3.frac (57783743843) (2256806999395) := by simp only [q11EdgeS005G032082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2256806999395 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2256806999395 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5093177832518263530366025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (57783743843 : Int) * (57783743843 : Int) * (5093177832518263530366025 : Int) = (3338961052513440408649 : Int) * 2256806999395 * 2256806999395 := by decide +kernel
  have hBridge8 : (q11EdgeS005G032082P05LogY * q11EdgeS005G032082P05LogY) = N3.frac (3338961052513440408649) (5093177832518263530366025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G032082P05LogY ^ 2) = (q11EdgeS005G032082P05LogY * q11EdgeS005G032082P05LogY) := pow_two q11EdgeS005G032082P05LogY
  have hBridge10 : (q11EdgeS005G032082P05LogY ^ 2) = N3.frac (3338961052513440408649) (5093177832518263530366025) := hBridge9.trans hBridge8
  have hInt11 : (5093177832518263530366025 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5093177832518263530366025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (25940460433655436872257191838823055717270474300625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3338961052513440408649 : Int) * (3338961052513440408649 : Int) * (25940460433655436872257191838823055717270474300625 : Int) = (11148660910201661758267570930729652114005201 : Int) * 5093177832518263530366025 * 5093177832518263530366025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G032082P05LogP1 * (q11EdgeS005G032082P05LogY ^ 2)) = N3.frac (11148660910201661758267570930729652114005201) (25940460433655436872257191838823055717270474300625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (25940460433655436872257191838823055717270474300625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (25940460433655436872257191838823055717270474300625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (11148660910201661758267570930729652114005201 : Int) * 25940460433655436872257191838823055717270474300625 = (11148660910201661758267570930729652114005201 : Int) * 25940460433655436872257191838823055717270474300625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G032082P05LogP1 * (q11EdgeS005G032082P05LogY ^ 2)) = q11EdgeS005G032082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G032082P05LogY ^ 2) 1 q11EdgeS005G032082P05LogP1 q11EdgeS005G032082P05LogP2 q11EdgeS005G032082P05LogP1_exact hBridge19
theorem q11EdgeS005G032082P05LogP3_exact : (q11EdgeS005G032082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G032082P05LogP3 := by
  have hBridge1 : q11EdgeS005G032082P05LogP3 = N3.frac (37224944566842391090156331838517475823131255717587889137551383449) (132119378046010972407722199823401806941146405800293440689730119062136265625) := by simp only [q11EdgeS005G032082P05LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G032082P05LogP2 = N3.frac (11148660910201661758267570930729652114005201) (25940460433655436872257191838823055717270474300625) := by simp only [q11EdgeS005G032082P05LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G032082P05LogY = N3.frac (57783743843) (2256806999395) := by simp only [q11EdgeS005G032082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2256806999395 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2256806999395 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5093177832518263530366025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (57783743843 : Int) * (57783743843 : Int) * (5093177832518263530366025 : Int) = (3338961052513440408649 : Int) * 2256806999395 * 2256806999395 := by decide +kernel
  have hBridge8 : (q11EdgeS005G032082P05LogY * q11EdgeS005G032082P05LogY) = N3.frac (3338961052513440408649) (5093177832518263530366025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G032082P05LogY ^ 2) = (q11EdgeS005G032082P05LogY * q11EdgeS005G032082P05LogY) := pow_two q11EdgeS005G032082P05LogY
  have hBridge10 : (q11EdgeS005G032082P05LogY ^ 2) = N3.frac (3338961052513440408649) (5093177832518263530366025) := hBridge9.trans hBridge8
  have hInt11 : (25940460433655436872257191838823055717270474300625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5093177832518263530366025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (132119378046010972407722199823401806941146405800293440689730119062136265625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11148660910201661758267570930729652114005201 : Int) * (3338961052513440408649 : Int) * (132119378046010972407722199823401806941146405800293440689730119062136265625 : Int) = (37224944566842391090156331838517475823131255717587889137551383449 : Int) * 25940460433655436872257191838823055717270474300625 * 5093177832518263530366025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G032082P05LogP2 * (q11EdgeS005G032082P05LogY ^ 2)) = N3.frac (37224944566842391090156331838517475823131255717587889137551383449) (132119378046010972407722199823401806941146405800293440689730119062136265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (132119378046010972407722199823401806941146405800293440689730119062136265625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (132119378046010972407722199823401806941146405800293440689730119062136265625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (37224944566842391090156331838517475823131255717587889137551383449 : Int) * 132119378046010972407722199823401806941146405800293440689730119062136265625 = (37224944566842391090156331838517475823131255717587889137551383449 : Int) * 132119378046010972407722199823401806941146405800293440689730119062136265625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G032082P05LogP2 * (q11EdgeS005G032082P05LogY ^ 2)) = q11EdgeS005G032082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G032082P05LogY ^ 2) 2 q11EdgeS005G032082P05LogP2 q11EdgeS005G032082P05LogP3 q11EdgeS005G032082P05LogP2_exact hBridge19
theorem q11EdgeS005G032082P05LogP4_exact : (q11EdgeS005G032082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G032082P05LogP4 := by
  have hBridge1 : q11EdgeS005G032082P05LogP4 = N3.frac (124292640090658545222919742176903548815250165789834762799580783520286118837289855050401) (672907487510043215991663518082874270656768717952588456118445899260750631525435122193548582875390625) := by simp only [q11EdgeS005G032082P05LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G032082P05LogP3 = N3.frac (37224944566842391090156331838517475823131255717587889137551383449) (132119378046010972407722199823401806941146405800293440689730119062136265625) := by simp only [q11EdgeS005G032082P05LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G032082P05LogY = N3.frac (57783743843) (2256806999395) := by simp only [q11EdgeS005G032082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2256806999395 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2256806999395 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5093177832518263530366025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (57783743843 : Int) * (57783743843 : Int) * (5093177832518263530366025 : Int) = (3338961052513440408649 : Int) * 2256806999395 * 2256806999395 := by decide +kernel
  have hBridge8 : (q11EdgeS005G032082P05LogY * q11EdgeS005G032082P05LogY) = N3.frac (3338961052513440408649) (5093177832518263530366025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G032082P05LogY ^ 2) = (q11EdgeS005G032082P05LogY * q11EdgeS005G032082P05LogY) := pow_two q11EdgeS005G032082P05LogY
  have hBridge10 : (q11EdgeS005G032082P05LogY ^ 2) = N3.frac (3338961052513440408649) (5093177832518263530366025) := hBridge9.trans hBridge8
  have hInt11 : (132119378046010972407722199823401806941146405800293440689730119062136265625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5093177832518263530366025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (672907487510043215991663518082874270656768717952588456118445899260750631525435122193548582875390625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (37224944566842391090156331838517475823131255717587889137551383449 : Int) * (3338961052513440408649 : Int) * (672907487510043215991663518082874270656768717952588456118445899260750631525435122193548582875390625 : Int) = (124292640090658545222919742176903548815250165789834762799580783520286118837289855050401 : Int) * 132119378046010972407722199823401806941146405800293440689730119062136265625 * 5093177832518263530366025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G032082P05LogP3 * (q11EdgeS005G032082P05LogY ^ 2)) = N3.frac (124292640090658545222919742176903548815250165789834762799580783520286118837289855050401) (672907487510043215991663518082874270656768717952588456118445899260750631525435122193548582875390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (672907487510043215991663518082874270656768717952588456118445899260750631525435122193548582875390625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (672907487510043215991663518082874270656768717952588456118445899260750631525435122193548582875390625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (124292640090658545222919742176903548815250165789834762799580783520286118837289855050401 : Int) * 672907487510043215991663518082874270656768717952588456118445899260750631525435122193548582875390625 = (124292640090658545222919742176903548815250165789834762799580783520286118837289855050401 : Int) * 672907487510043215991663518082874270656768717952588456118445899260750631525435122193548582875390625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G032082P05LogP3 * (q11EdgeS005G032082P05LogY ^ 2)) = q11EdgeS005G032082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G032082P05LogY ^ 2) 3 q11EdgeS005G032082P05LogP3 q11EdgeS005G032082P05LogP4 q11EdgeS005G032082P05LogP3_exact hBridge19
theorem q11EdgeS005G032082P05LogP5_exact : (q11EdgeS005G032082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G032082P05LogP5 := by
  have hBridge1 : q11EdgeS005G032082P05LogP5 = N3.frac (415008284376779495450520480717342402678940126161961455429756478563881543470497660885234715898591865931318249) (3427237498721712395137415397791081927739420406290220380798400056299952363681001681531410396834061571979016115488371103515625) := by simp only [q11EdgeS005G032082P05LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G032082P05LogP4 = N3.frac (124292640090658545222919742176903548815250165789834762799580783520286118837289855050401) (672907487510043215991663518082874270656768717952588456118445899260750631525435122193548582875390625) := by simp only [q11EdgeS005G032082P05LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G032082P05LogY = N3.frac (57783743843) (2256806999395) := by simp only [q11EdgeS005G032082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2256806999395 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2256806999395 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5093177832518263530366025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (57783743843 : Int) * (57783743843 : Int) * (5093177832518263530366025 : Int) = (3338961052513440408649 : Int) * 2256806999395 * 2256806999395 := by decide +kernel
  have hBridge8 : (q11EdgeS005G032082P05LogY * q11EdgeS005G032082P05LogY) = N3.frac (3338961052513440408649) (5093177832518263530366025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G032082P05LogY ^ 2) = (q11EdgeS005G032082P05LogY * q11EdgeS005G032082P05LogY) := pow_two q11EdgeS005G032082P05LogY
  have hBridge10 : (q11EdgeS005G032082P05LogY ^ 2) = N3.frac (3338961052513440408649) (5093177832518263530366025) := hBridge9.trans hBridge8
  have hInt11 : (672907487510043215991663518082874270656768717952588456118445899260750631525435122193548582875390625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5093177832518263530366025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3427237498721712395137415397791081927739420406290220380798400056299952363681001681531410396834061571979016115488371103515625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (124292640090658545222919742176903548815250165789834762799580783520286118837289855050401 : Int) * (3338961052513440408649 : Int) * (3427237498721712395137415397791081927739420406290220380798400056299952363681001681531410396834061571979016115488371103515625 : Int) = (415008284376779495450520480717342402678940126161961455429756478563881543470497660885234715898591865931318249 : Int) * 672907487510043215991663518082874270656768717952588456118445899260750631525435122193548582875390625 * 5093177832518263530366025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G032082P05LogP4 * (q11EdgeS005G032082P05LogY ^ 2)) = N3.frac (415008284376779495450520480717342402678940126161961455429756478563881543470497660885234715898591865931318249) (3427237498721712395137415397791081927739420406290220380798400056299952363681001681531410396834061571979016115488371103515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3427237498721712395137415397791081927739420406290220380798400056299952363681001681531410396834061571979016115488371103515625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3427237498721712395137415397791081927739420406290220380798400056299952363681001681531410396834061571979016115488371103515625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (415008284376779495450520480717342402678940126161961455429756478563881543470497660885234715898591865931318249 : Int) * 3427237498721712395137415397791081927739420406290220380798400056299952363681001681531410396834061571979016115488371103515625 = (415008284376779495450520480717342402678940126161961455429756478563881543470497660885234715898591865931318249 : Int) * 3427237498721712395137415397791081927739420406290220380798400056299952363681001681531410396834061571979016115488371103515625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G032082P05LogP4 * (q11EdgeS005G032082P05LogY ^ 2)) = q11EdgeS005G032082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G032082P05LogY ^ 2) 4 q11EdgeS005G032082P05LogP4 q11EdgeS005G032082P05LogP5 q11EdgeS005G032082P05LogP4_exact hBridge19
theorem q11EdgeS005G032082P05LogP6_exact : (q11EdgeS005G032082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G032082P05LogP6 := by
  have hBridge1 : q11EdgeS005G032082P05LogP6 = N3.frac (1385696498004488851624633144674202575472337749787486074327991909404714333858031149084023734943996957609931765315281410733831135601) (17455530055264766113483848456823286760223974679211701504395834801057370267768026115370853034172308579551053313608504923038668771354634255820556640625) := by simp only [q11EdgeS005G032082P05LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G032082P05LogP5 = N3.frac (415008284376779495450520480717342402678940126161961455429756478563881543470497660885234715898591865931318249) (3427237498721712395137415397791081927739420406290220380798400056299952363681001681531410396834061571979016115488371103515625) := by simp only [q11EdgeS005G032082P05LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G032082P05LogY = N3.frac (57783743843) (2256806999395) := by simp only [q11EdgeS005G032082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2256806999395 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2256806999395 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5093177832518263530366025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (57783743843 : Int) * (57783743843 : Int) * (5093177832518263530366025 : Int) = (3338961052513440408649 : Int) * 2256806999395 * 2256806999395 := by decide +kernel
  have hBridge8 : (q11EdgeS005G032082P05LogY * q11EdgeS005G032082P05LogY) = N3.frac (3338961052513440408649) (5093177832518263530366025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G032082P05LogY ^ 2) = (q11EdgeS005G032082P05LogY * q11EdgeS005G032082P05LogY) := pow_two q11EdgeS005G032082P05LogY
  have hBridge10 : (q11EdgeS005G032082P05LogY ^ 2) = N3.frac (3338961052513440408649) (5093177832518263530366025) := hBridge9.trans hBridge8
  have hInt11 : (3427237498721712395137415397791081927739420406290220380798400056299952363681001681531410396834061571979016115488371103515625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5093177832518263530366025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (17455530055264766113483848456823286760223974679211701504395834801057370267768026115370853034172308579551053313608504923038668771354634255820556640625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (415008284376779495450520480717342402678940126161961455429756478563881543470497660885234715898591865931318249 : Int) * (3338961052513440408649 : Int) * (17455530055264766113483848456823286760223974679211701504395834801057370267768026115370853034172308579551053313608504923038668771354634255820556640625 : Int) = (1385696498004488851624633144674202575472337749787486074327991909404714333858031149084023734943996957609931765315281410733831135601 : Int) * 3427237498721712395137415397791081927739420406290220380798400056299952363681001681531410396834061571979016115488371103515625 * 5093177832518263530366025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G032082P05LogP5 * (q11EdgeS005G032082P05LogY ^ 2)) = N3.frac (1385696498004488851624633144674202575472337749787486074327991909404714333858031149084023734943996957609931765315281410733831135601) (17455530055264766113483848456823286760223974679211701504395834801057370267768026115370853034172308579551053313608504923038668771354634255820556640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (17455530055264766113483848456823286760223974679211701504395834801057370267768026115370853034172308579551053313608504923038668771354634255820556640625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (17455530055264766113483848456823286760223974679211701504395834801057370267768026115370853034172308579551053313608504923038668771354634255820556640625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1385696498004488851624633144674202575472337749787486074327991909404714333858031149084023734943996957609931765315281410733831135601 : Int) * 17455530055264766113483848456823286760223974679211701504395834801057370267768026115370853034172308579551053313608504923038668771354634255820556640625 = (1385696498004488851624633144674202575472337749787486074327991909404714333858031149084023734943996957609931765315281410733831135601 : Int) * 17455530055264766113483848456823286760223974679211701504395834801057370267768026115370853034172308579551053313608504923038668771354634255820556640625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G032082P05LogP5 * (q11EdgeS005G032082P05LogY ^ 2)) = q11EdgeS005G032082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G032082P05LogY ^ 2) 5 q11EdgeS005G032082P05LogP5 q11EdgeS005G032082P05LogP6 q11EdgeS005G032082P05LogP5_exact hBridge19
def q11EdgeS005G032082P05LogPositive : QI := ⟨((28158272941 : Rat) / 549755813888), ((14079136471 : Rat) / 274877906944)⟩
theorem q11EdgeS005G032082P05LogPositive_exact : logPos q11EdgeS005G032082P05LogArgument q11EdgeS005G032082P05LogK = q11EdgeS005G032082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G032082P05LogArgument q11EdgeS005G032082P05LogK q11EdgeS005G032082P05LogDown q11EdgeS005G032082P05LogUp q11EdgeS005G032082P05LogY q11EdgeS005G032082P05LogH0 q11EdgeS005G032082P05LogP6 q11EdgeS005G032082P05LogPositive
    q11EdgeS005G032082P05LogDown_exact q11EdgeS005G032082P05LogUp_exact q11EdgeS005G032082P05LogY_exact q11EdgeS005G032082P05LogH0_exact q11EdgeS005G032082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G032082P05LogDown = N3.frac (1157295371619) (1099511627776) := by simp only [q11EdgeS005G032082P05LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G032082P05LogUp = N3.frac (289323842905) (274877906944) := by simp only [q11EdgeS005G032082P05LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G032082P05LogY = N3.frac (57783743843) (2256806999395) := by simp only [q11EdgeS005G032082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G032082P05LogH0 = N3.frac (339370686344065816943858590380558999964475338437579845612991903699167772276091604501725796557905420590527987533187568237480516) (339296512373449527118604124381317110846202620222731817699041605573695284004419166471609629286572095625922595433348739248046875) := by simp only [q11EdgeS005G032082P05LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G032082P05LogP6 = N3.frac (1385696498004488851624633144674202575472337749787486074327991909404714333858031149084023734943996957609931765315281410733831135601) (17455530055264766113483848456823286760223974679211701504395834801057370267768026115370853034172308579551053313608504923038668771354634255820556640625) := by simp only [q11EdgeS005G032082P05LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (1157295371619 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G032082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (2256806999395 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 2256806999395 ≤ (57783743843 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G032082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2256806999395 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (339296512373449527118604124381317110846202620222731817699041605573695284004419166471609629286572095625922595433348739248046875 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (765726743994713116962018654225871629726789144675050140071168239042034361436075559004620316926017085694875376978466297938990936583056640625 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (57783743843 : Int) * (339370686344065816943858590380558999964475338437579845612991903699167772276091604501725796557905420590527987533187568237480516 : Int) * (765726743994713116962018654225871629726789144675050140071168239042034361436075559004620316926017085694875376978466297938990936583056640625 : Int) = (19610108807528597329416453898565285141095489056167845643760611476185634685482634347730589079727137940024247023740007904306657128247462988 : Int) * 2256806999395 * 339296512373449527118604124381317110846202620222731817699041605573695284004419166471609629286572095625922595433348739248046875 := by decide +kernel
  have hBridge21 : (q11EdgeS005G032082P05LogY * q11EdgeS005G032082P05LogH0) = N3.frac (19610108807528597329416453898565285141095489056167845643760611476185634685482634347730589079727137940024247023740007904306657128247462988) (765726743994713116962018654225871629726789144675050140071168239042034361436075559004620316926017085694875376978466297938990936583056640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (765726743994713116962018654225871629726789144675050140071168239042034361436075559004620316926017085694875376978466297938990936583056640625 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (765726743994713116962018654225871629726789144675050140071168239042034361436075559004620316926017085694875376978466297938990936583056640625 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (19610108807528597329416453898565285141095489056167845643760611476185634685482634347730589079727137940024247023740007904306657128247462988 : Int) * (765726743994713116962018654225871629726789144675050140071168239042034361436075559004620316926017085694875376978466297938990936583056640625 : Int) = (39220217615057194658832907797130570282190978112335691287521222952371269370965268695461178159454275880048494047480015808613314256494925976 : Int) * 1 * 765726743994713116962018654225871629726789144675050140071168239042034361436075559004620316926017085694875376978466297938990936583056640625 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G032082P05LogY * q11EdgeS005G032082P05LogH0)) = N3.frac (39220217615057194658832907797130570282190978112335691287521222952371269370965268695461178159454275880048494047480015808613314256494925976) (765726743994713116962018654225871629726789144675050140071168239042034361436075559004620316926017085694875376978466297938990936583056640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2256806999395 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (17455530055264766113483848456823286760223974679211701504395834801057370267768026115370853034172308579551053313608504923038668771354634255820556640625 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (39393762406871315334837960085640263007102699133932217756107971339710400567251046701352092923691939122816627284896481915114983475436143464306069245687547607421875 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (57783743843 : Int) * (1385696498004488851624633144674202575472337749787486074327991909404714333858031149084023734943996957609931765315281410733831135601 : Int) * (39393762406871315334837960085640263007102699133932217756107971339710400567251046701352092923691939122816627284896481915114983475436143464306069245687547607421875 : Int) = (80070731484833544466427036020701681311384439266099123005898342857618475684242853846986171583736048149103626639687013171303368993585981854643 : Int) * 2256806999395 * 17455530055264766113483848456823286760223974679211701504395834801057370267768026115370853034172308579551053313608504923038668771354634255820556640625 := by decide +kernel
  have hBridge31 : (q11EdgeS005G032082P05LogY * q11EdgeS005G032082P05LogP6) = N3.frac (80070731484833544466427036020701681311384439266099123005898342857618475684242853846986171583736048149103626639687013171303368993585981854643) (39393762406871315334837960085640263007102699133932217756107971339710400567251046701352092923691939122816627284896481915114983475436143464306069245687547607421875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2256806999395 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2256806999395 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (5093177832518263530366025 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (57783743843 : Int) * (57783743843 : Int) * (5093177832518263530366025 : Int) = (3338961052513440408649 : Int) * 2256806999395 * 2256806999395 := by decide +kernel
  have hBridge36 : (q11EdgeS005G032082P05LogY * q11EdgeS005G032082P05LogY) = N3.frac (3338961052513440408649) (5093177832518263530366025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G032082P05LogY ^ 2) = (q11EdgeS005G032082P05LogY * q11EdgeS005G032082P05LogY) := pow_two q11EdgeS005G032082P05LogY
  have hBridge38 : (q11EdgeS005G032082P05LogY ^ 2) = N3.frac (3338961052513440408649) (5093177832518263530366025) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (5093177832518263530366025 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (5093177832518263530366025 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 5093177832518263530366025 - (3338961052513440408649 : Int) * 1) * (5093177832518263530366025 : Int) = (5089838871465750089957376 : Int) * 1 * 5093177832518263530366025 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G032082P05LogY ^ 2)) = N3.frac (5089838871465750089957376) (5093177832518263530366025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (39393762406871315334837960085640263007102699133932217756107971339710400567251046701352092923691939122816627284896481915114983475436143464306069245687547607421875 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (5093177832518263530366025 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (39367936833385797384900588221405655532621414215594828626325048206533294669935114187028157635532645781586088725869168286052419129251104092799940480204800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (5089838871465750089957376 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (80070731484833544466427036020701681311384439266099123005898342857618475684242853846986171583736048149103626639687013171303368993585981854643 : Int) * 5093177832518263530366025 * (39367936833385797384900588221405655532621414215594828626325048206533294669935114187028157635532645781586088725869168286052419129251104092799940480204800000000000 : Int) = (80070731484833544466427036020701681311384439266099123005898342857618475684242853846986171583736048149103626639687013171303368993585981854643 : Int) * 39393762406871315334837960085640263007102699133932217756107971339710400567251046701352092923691939122816627284896481915114983475436143464306069245687547607421875 * (5089838871465750089957376 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G032082P05LogY * q11EdgeS005G032082P05LogP6) / ((1 : Rat) - (q11EdgeS005G032082P05LogY ^ 2))) = N3.frac (80070731484833544466427036020701681311384439266099123005898342857618475684242853846986171583736048149103626639687013171303368993585981854643) (39367936833385797384900588221405655532621414215594828626325048206533294669935114187028157635532645781586088725869168286052419129251104092799940480204800000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (39367936833385797384900588221405655532621414215594828626325048206533294669935114187028157635532645781586088725869168286052419129251104092799940480204800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (19683968416692898692450294110702827766310707107797414313162524103266647334967557093514078817766322890793044362934584143026209564625552046399970240102400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (80070731484833544466427036020701681311384439266099123005898342857618475684242853846986171583736048149103626639687013171303368993585981854643 : Int) * (19683968416692898692450294110702827766310707107797414313162524103266647334967557093514078817766322890793044362934584143026209564625552046399970240102400000000000 : Int) = (80070731484833544466427036020701681311384439266099123005898342857618475684242853846986171583736048149103626639687013171303368993585981854643 : Int) * 1 * 39367936833385797384900588221405655532621414215594828626325048206533294669935114187028157635532645781586088725869168286052419129251104092799940480204800000000000 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G032082P05LogY * q11EdgeS005G032082P05LogP6) / ((1 : Rat) - (q11EdgeS005G032082P05LogY ^ 2)))) = N3.frac (80070731484833544466427036020701681311384439266099123005898342857618475684242853846986171583736048149103626639687013171303368993585981854643) (19683968416692898692450294110702827766310707107797414313162524103266647334967557093514078817766322890793044362934584143026209564625552046399970240102400000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS005G032082P05LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS005G032082P05LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS005G032082P05LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G032082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((289323842905 : Int) * 1099511627776 - (1157295371619 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := by decide +kernel
  have hBridge70 : (q11EdgeS005G032082P05LogUp - q11EdgeS005G032082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1157295371619 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1157295371619 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 1099511627776 * (1157295371619 : Int) = (1 : Int) * 1099511627776 * (1157295371619 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G032082P05LogUp - q11EdgeS005G032082P05LogDown) / q11EdgeS005G032082P05LogDown) = N3.frac (1) (1157295371619) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (765726743994713116962018654225871629726789144675050140071168239042034361436075559004620316926017085694875376978466297938990936583056640625 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (19683968416692898692450294110702827766310707107797414313162524103266647334967557093514078817766322890793044362934584143026209564625552046399970240102400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (649570957750865656850859705653193316288253334557314672334363295407799362053929384085964600986288655396170463976841276719864915632643217531199017923379200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((39220217615057194658832907797130570282190978112335691287521222952371269370965268695461178159454275880048494047480015808613314256494925976 : Int) * 19683968416692898692450294110702827766310707107797414313162524103266647334967557093514078817766322890793044362934584143026209564625552046399970240102400000000000 - (80070731484833544466427036020701681311384439266099123005898342857618475684242853846986171583736048149103626639687013171303368993585981854643 : Int) * 765726743994713116962018654225871629726789144675050140071168239042034361436075559004620316926017085694875376978466297938990936583056640625) * (649570957750865656850859705653193316288253334557314672334363295407799362053929384085964600986288655396170463976841276719864915632643217531199017923379200000000000 : Int) = (33270764694077307354874677329611977552779616216385725540254618153677345179053425221188125329680621194353637079740833796119853343661932589221467831044412284663277 : Int) * 765726743994713116962018654225871629726789144675050140071168239042034361436075559004620316926017085694875376978466297938990936583056640625 * 19683968416692898692450294110702827766310707107797414313162524103266647334967557093514078817766322890793044362934584143026209564625552046399970240102400000000000 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G032082P05LogY * q11EdgeS005G032082P05LogH0)) - ((2 : Rat) * ((q11EdgeS005G032082P05LogY * q11EdgeS005G032082P05LogP6) / ((1 : Rat) - (q11EdgeS005G032082P05LogY ^ 2))))) = N3.frac (33270764694077307354874677329611977552779616216385725540254618153677345179053425221188125329680621194353637079740833796119853343661932589221467831044412284663277) (649570957750865656850859705653193316288253334557314672334363295407799362053929384085964600986288655396170463976841276719864915632643217531199017923379200000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G032082P05LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (649570957750865656850859705653193316288253334557314672334363295407799362053929384085964600986288655396170463976841276719864915632643217531199017923379200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (649570957750865656850859705653193316288253334557314672334363295407799362053929384085964600986288655396170463976841276719864915632643217531199017923379200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((33270764694077307354874677329611977552779616216385725540254618153677345179053425221188125329680621194353637079740833796119853343661932589221467831044412284663277 : Int) * 1 + (0 : Int) * 649570957750865656850859705653193316288253334557314672334363295407799362053929384085964600986288655396170463976841276719864915632643217531199017923379200000000000) * (649570957750865656850859705653193316288253334557314672334363295407799362053929384085964600986288655396170463976841276719864915632643217531199017923379200000000000 : Int) = (33270764694077307354874677329611977552779616216385725540254618153677345179053425221188125329680621194353637079740833796119853343661932589221467831044412284663277 : Int) * 649570957750865656850859705653193316288253334557314672334363295407799362053929384085964600986288655396170463976841276719864915632643217531199017923379200000000000 * 1 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G032082P05LogY * q11EdgeS005G032082P05LogH0)) - ((2 : Rat) * ((q11EdgeS005G032082P05LogY * q11EdgeS005G032082P05LogP6) / ((1 : Rat) - (q11EdgeS005G032082P05LogY ^ 2))))) + ((q11EdgeS005G032082P05LogK : Rat) * L2.lo)) = N3.frac (33270764694077307354874677329611977552779616216385725540254618153677345179053425221188125329680621194353637079740833796119853343661932589221467831044412284663277) (649570957750865656850859705653193316288253334557314672334363295407799362053929384085964600986288655396170463976841276719864915632643217531199017923379200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (765726743994713116962018654225871629726789144675050140071168239042034361436075559004620316926017085694875376978466297938990936583056640625 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (19683968416692898692450294110702827766310707107797414313162524103266647334967557093514078817766322890793044362934584143026209564625552046399970240102400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (129914191550173131370171941130638663257650666911462934466872659081559872410785876817192920197257731079234092795368255343972983126528643506239803584675840000000000 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((39220217615057194658832907797130570282190978112335691287521222952371269370965268695461178159454275880048494047480015808613314256494925976 : Int) * 19683968416692898692450294110702827766310707107797414313162524103266647334967557093514078817766322890793044362934584143026209564625552046399970240102400000000000 + (80070731484833544466427036020701681311384439266099123005898342857618475684242853846986171583736048149103626639687013171303368993585981854643 : Int) * 765726743994713116962018654225871629726789144675050140071168239042034361436075559004620316926017085694875376978466297938990936583056640625) * (129914191550173131370171941130638663257650666911462934466872659081559872410785876817192920197257731079234092795368255343972983126528643506239803584675840000000000 : Int) = (6654152938815461472031869121522198297512760118750407301361198229047977459488543169958188944968129909650944880853482594792138540376255091705498036924217417413943 : Int) * 765726743994713116962018654225871629726789144675050140071168239042034361436075559004620316926017085694875376978466297938990936583056640625 * 19683968416692898692450294110702827766310707107797414313162524103266647334967557093514078817766322890793044362934584143026209564625552046399970240102400000000000 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G032082P05LogY * q11EdgeS005G032082P05LogH0)) + ((2 : Rat) * ((q11EdgeS005G032082P05LogY * q11EdgeS005G032082P05LogP6) / ((1 : Rat) - (q11EdgeS005G032082P05LogY ^ 2))))) = N3.frac (6654152938815461472031869121522198297512760118750407301361198229047977459488543169958188944968129909650944880853482594792138540376255091705498036924217417413943) (129914191550173131370171941130638663257650666911462934466872659081559872410785876817192920197257731079234092795368255343972983126528643506239803584675840000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (129914191550173131370171941130638663257650666911462934466872659081559872410785876817192920197257731079234092795368255343972983126528643506239803584675840000000000 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1157295371619 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (129914191550173131370171941130638663257650666911462934466872659081559872410785876817192920197257731079234092795368255343972983126528643506239803584675840000000000 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((6654152938815461472031869121522198297512760118750407301361198229047977459488543169958188944968129909650944880853482594792138540376255091705498036924217417413943 : Int) * 1157295371619 + (1 : Int) * 129914191550173131370171941130638663257650666911462934466872659081559872410785876817192920197257731079234092795368255343972983126528643506239803584675840000000000) * (129914191550173131370171941130638663257650666911462934466872659081559872410785876817192920197257731079234092795368255343972983126528643506239803584675840000000000 : Int) = (6654152938927718199861368248451404671709395454320183285709943714659186392154550993375402832814863138846700354247717276099212555809169294188344356171577417413943 : Int) * 129914191550173131370171941130638663257650666911462934466872659081559872410785876817192920197257731079234092795368255343972983126528643506239803584675840000000000 * 1157295371619 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G032082P05LogY * q11EdgeS005G032082P05LogH0)) + ((2 : Rat) * ((q11EdgeS005G032082P05LogY * q11EdgeS005G032082P05LogP6) / ((1 : Rat) - (q11EdgeS005G032082P05LogY ^ 2))))) + ((q11EdgeS005G032082P05LogUp - q11EdgeS005G032082P05LogDown) / q11EdgeS005G032082P05LogDown)) = N3.frac (6654152938927718199861368248451404671709395454320183285709943714659186392154550993375402832814863138846700354247717276099212555809169294188344356171577417413943) (129914191550173131370171941130638663257650666911462934466872659081559872410785876817192920197257731079234092795368255343972983126528643506239803584675840000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G032082P05LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (129914191550173131370171941130638663257650666911462934466872659081559872410785876817192920197257731079234092795368255343972983126528643506239803584675840000000000 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (129914191550173131370171941130638663257650666911462934466872659081559872410785876817192920197257731079234092795368255343972983126528643506239803584675840000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((6654152938927718199861368248451404671709395454320183285709943714659186392154550993375402832814863138846700354247717276099212555809169294188344356171577417413943 : Int) * 1 + (0 : Int) * 129914191550173131370171941130638663257650666911462934466872659081559872410785876817192920197257731079234092795368255343972983126528643506239803584675840000000000) * (129914191550173131370171941130638663257650666911462934466872659081559872410785876817192920197257731079234092795368255343972983126528643506239803584675840000000000 : Int) = (6654152938927718199861368248451404671709395454320183285709943714659186392154550993375402832814863138846700354247717276099212555809169294188344356171577417413943 : Int) * 129914191550173131370171941130638663257650666911462934466872659081559872410785876817192920197257731079234092795368255343972983126528643506239803584675840000000000 * 1 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G032082P05LogY * q11EdgeS005G032082P05LogH0)) + ((2 : Rat) * ((q11EdgeS005G032082P05LogY * q11EdgeS005G032082P05LogP6) / ((1 : Rat) - (q11EdgeS005G032082P05LogY ^ 2))))) + ((q11EdgeS005G032082P05LogUp - q11EdgeS005G032082P05LogDown) / q11EdgeS005G032082P05LogDown)) + ((q11EdgeS005G032082P05LogK : Rat) * L2.hi)) = N3.frac (6654152938927718199861368248451404671709395454320183285709943714659186392154550993375402832814863138846700354247717276099212555809169294188344356171577417413943) (129914191550173131370171941130638663257650666911462934466872659081559872410785876817192920197257731079234092795368255343972983126528643506239803584675840000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (649570957750865656850859705653193316288253334557314672334363295407799362053929384085964600986288655396170463976841276719864915632643217531199017923379200000000000 : Nat) := by decide +kernel
  have hInt113 : (56316545882 : Int) * 649570957750865656850859705653193316288253334557314672334363295407799362053929384085964600986288655396170463976841276719864915632643217531199017923379200000000000 ≤ (33270764694077307354874677329611977552779616216385725540254618153677345179053425221188125329680621194353637079740833796119853343661932589221467831044412284663277 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (33270764694077307354874677329611977552779616216385725540254618153677345179053425221188125329680621194353637079740833796119853343661932589221467831044412284663277 : Int) * 1099511627776 < ((56316545882 : Int)+1) * 649570957750865656850859705653193316288253334557314672334363295407799362053929384085964600986288655396170463976841276719864915632643217531199017923379200000000000 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G032082P05LogY * q11EdgeS005G032082P05LogH0)) - ((2 : Rat) * ((q11EdgeS005G032082P05LogY * q11EdgeS005G032082P05LogP6) / ((1 : Rat) - (q11EdgeS005G032082P05LogY ^ 2))))) + ((q11EdgeS005G032082P05LogK : Rat) * L2.lo))) = N3.frac (56316545882) 1099511627776 := root129_rdn_cert (56316545882 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (129914191550173131370171941130638663257650666911462934466872659081559872410785876817192920197257731079234092795368255343972983126528643506239803584675840000000000 : Nat) := by decide +kernel
  have hInt117 : ((56316545884 : Int)-1) * 129914191550173131370171941130638663257650666911462934466872659081559872410785876817192920197257731079234092795368255343972983126528643506239803584675840000000000 < (6654152938927718199861368248451404671709395454320183285709943714659186392154550993375402832814863138846700354247717276099212555809169294188344356171577417413943 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (6654152938927718199861368248451404671709395454320183285709943714659186392154550993375402832814863138846700354247717276099212555809169294188344356171577417413943 : Int) * 1099511627776 ≤ (56316545884 : Int) * 129914191550173131370171941130638663257650666911462934466872659081559872410785876817192920197257731079234092795368255343972983126528643506239803584675840000000000 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G032082P05LogY * q11EdgeS005G032082P05LogH0)) + ((2 : Rat) * ((q11EdgeS005G032082P05LogY * q11EdgeS005G032082P05LogP6) / ((1 : Rat) - (q11EdgeS005G032082P05LogY ^ 2))))) + ((q11EdgeS005G032082P05LogUp - q11EdgeS005G032082P05LogDown) / q11EdgeS005G032082P05LogDown)) + ((q11EdgeS005G032082P05LogK : Rat) * L2.hi))) = N3.frac (56316545884) 1099511627776 := root129_rup_cert (56316545884 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G032082P05LogPositive.lo = N3.frac (28158272941) (549755813888) := by simp only [q11EdgeS005G032082P05LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G032082P05LogPositive.hi = N3.frac (14079136471) (274877906944) := by simp only [q11EdgeS005G032082P05LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (56316545882 : Int) * 549755813888 = (28158272941 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G032082P05LogY * q11EdgeS005G032082P05LogH0)) - ((2 : Rat) * ((q11EdgeS005G032082P05LogY * q11EdgeS005G032082P05LogP6) / ((1 : Rat) - (q11EdgeS005G032082P05LogY ^ 2))))) + ((q11EdgeS005G032082P05LogK : Rat) * L2.lo))) = q11EdgeS005G032082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (56316545884 : Int) * 274877906944 = (14079136471 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G032082P05LogY * q11EdgeS005G032082P05LogH0)) + ((2 : Rat) * ((q11EdgeS005G032082P05LogY * q11EdgeS005G032082P05LogP6) / ((1 : Rat) - (q11EdgeS005G032082P05LogY ^ 2))))) + ((q11EdgeS005G032082P05LogUp - q11EdgeS005G032082P05LogDown) / q11EdgeS005G032082P05LogDown)) + ((q11EdgeS005G032082P05LogK : Rat) * L2.hi))) = q11EdgeS005G032082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G032082P05LogValue : QI := ⟨((28158272941 : Rat) / 549755813888), ((14079136471 : Rat) / 274877906944)⟩
theorem q11EdgeS005G032082P05LogValue_exact : logI q11EdgeS005G032082P05LogArgument = q11EdgeS005G032082P05LogValue := by
  refine q11LogI082_exact q11EdgeS005G032082P05LogArgument q11EdgeS005G032082P05LogK q11EdgeS005G032082P05LogPositive q11EdgeS005G032082P05LogValue q11EdgeS005G032082P05LogK_exact q11EdgeS005G032082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G032082P05LogArgument = N3.frac (9376946207784178343997111346208267378370409) (8908755397560298806984888330847911006250000) := by simp only [q11EdgeS005G032082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (8908755397560298806984888330847911006250000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 8908755397560298806984888330847911006250000 < (9376946207784178343997111346208267378370409 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G032082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G032082P05LogPositive.lo = N3.frac (28158272941) (549755813888) := by simp only [q11EdgeS005G032082P05LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G032082P05LogPositive.hi = N3.frac (14079136471) (274877906944) := by simp only [q11EdgeS005G032082P05LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G032082P05LogValue.lo = N3.frac (28158272941) (549755813888) := by simp only [q11EdgeS005G032082P05LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G032082P05LogValue.hi = N3.frac (14079136471) (274877906944) := by simp only [q11EdgeS005G032082P05LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (28158272941 : Int) * 549755813888 = (28158272941 : Int) * 549755813888 := by decide +kernel
  have hBridge16 : q11EdgeS005G032082P05LogPositive.lo = q11EdgeS005G032082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (14079136471 : Int) * 274877906944 = (14079136471 : Int) * 274877906944 := by decide +kernel
  have hBridge20 : q11EdgeS005G032082P05LogPositive.hi = q11EdgeS005G032082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G032082P05AtanMagnitude : Rat := ((2804309621683359875347 : Rat) / 1229956809615000000000)
def q11EdgeS005G032082P05AtanReduced : Rat := ((1229956809615000000000 : Rat) / 2804309621683359875347)
def q11EdgeS005G032082P05AtanRatio : Rat := ((-344396002453359875347 : Rat) / 6838576052981719750694)
def q11EdgeS005G032082P05AtanDown : Rat := ((-55372259711 : Rat) / 1099511627776)
def q11EdgeS005G032082P05AtanUp : Rat := ((-27686129855 : Rat) / 549755813888)
def q11EdgeS005G032082P05AtanIndex : Nat := 2
theorem q11EdgeS005G032082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G032082P05AtanArgument = q11EdgeS005G032082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS005G032082P05AtanArgument = N3.frac (-2804309621683359875347) (1229956809615000000000) := by simp only [q11EdgeS005G032082P05AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1229956809615000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-2804309621683359875347 : Int) * 1 < (0 : Int) * 1229956809615000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G032082P05AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G032082P05AtanArgument) = N3.frac (2804309621683359875347) (1229956809615000000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-2804309621683359875347) (1229956809615000000000))
  have hBridge8 : q11EdgeS005G032082P05AtanMagnitude = N3.frac (2804309621683359875347) (1229956809615000000000) := by simp only [q11EdgeS005G032082P05AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (1229956809615000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1229956809615000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (2804309621683359875347 : Int) * 1229956809615000000000 = (2804309621683359875347 : Int) * 1229956809615000000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G032082P05AtanArgument) = q11EdgeS005G032082P05AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G032082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS005G032082P05AtanMagnitude = q11EdgeS005G032082P05AtanReduced := by
  have hBridge1 : q11EdgeS005G032082P05AtanMagnitude = N3.frac (2804309621683359875347) (1229956809615000000000) := by simp only [q11EdgeS005G032082P05AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (1229956809615000000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 1229956809615000000000 < (2804309621683359875347 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G032082P05AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1229956809615000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (2804309621683359875347 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2804309621683359875347 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 1229956809615000000000 * (2804309621683359875347 : Int) = (1229956809615000000000 : Int) * 1 * (2804309621683359875347 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G032082P05AtanMagnitude) = N3.frac (1229956809615000000000) (2804309621683359875347) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G032082P05AtanReduced = N3.frac (1229956809615000000000) (2804309621683359875347) := by simp only [q11EdgeS005G032082P05AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (2804309621683359875347 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (2804309621683359875347 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1229956809615000000000 : Int) * 2804309621683359875347 = (1229956809615000000000 : Int) * 2804309621683359875347 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G032082P05AtanMagnitude) = q11EdgeS005G032082P05AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G032082P05AtanIndex_exact : atIdx q11EdgeS005G032082P05AtanReduced = q11EdgeS005G032082P05AtanIndex := by
  have hBridge1 : q11EdgeS005G032082P05AtanReduced = N3.frac (1229956809615000000000) (2804309621683359875347) := by simp only [q11EdgeS005G032082P05AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (2804309621683359875347 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 2804309621683359875347 ≤ (1229956809615000000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G032082P05AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (2804309621683359875347 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 2804309621683359875347 ≤ (1229956809615000000000 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G032082P05AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (2804309621683359875347 : Int) := by decide +kernel
  have hInt35 : 0 < (8 : Int) := by decide +kernel
  have hInt36 : (1229956809615000000000 : Int) * 8 < (5 : Int) * 2804309621683359875347 := by decide +kernel
  have hBridge37 : q11EdgeS005G032082P05AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS005G032082P05AtanIndex]
theorem q11EdgeS005G032082P05AtanRatio_exact : (q11EdgeS005G032082P05AtanReduced - (q11EdgeS005G032082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS005G032082P05AtanReduced * ((q11EdgeS005G032082P05AtanIndex : Rat) / 4)) = q11EdgeS005G032082P05AtanRatio := by
  have hBridge1 : q11EdgeS005G032082P05AtanReduced = N3.frac (1229956809615000000000) (2804309621683359875347) := by simp only [q11EdgeS005G032082P05AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS005G032082P05AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS005G032082P05AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G032082P05AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G032082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2804309621683359875347 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5608619243366719750694 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((1229956809615000000000 : Int) * 2 - (1 : Int) * 2804309621683359875347) * (5608619243366719750694 : Int) = (-344396002453359875347 : Int) * 2804309621683359875347 * 2 := by decide +kernel
  have hBridge16 : (q11EdgeS005G032082P05AtanReduced - ((q11EdgeS005G032082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (-344396002453359875347) (5608619243366719750694) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2804309621683359875347 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2804309621683359875347 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1229956809615000000000 : Int) * (1 : Int) * (2804309621683359875347 : Int) = (614978404807500000000 : Int) * 2804309621683359875347 * 2 := by decide +kernel
  have hBridge22 : (q11EdgeS005G032082P05AtanReduced * ((q11EdgeS005G032082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (614978404807500000000) (2804309621683359875347) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2804309621683359875347 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2804309621683359875347 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 2804309621683359875347 + (614978404807500000000 : Int) * 1) * (2804309621683359875347 : Int) = (3419288026490859875347 : Int) * 1 * 2804309621683359875347 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G032082P05AtanReduced * ((q11EdgeS005G032082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (3419288026490859875347) (2804309621683359875347) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (5608619243366719750694 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (2804309621683359875347 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (6838576052981719750694 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (3419288026490859875347 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-344396002453359875347 : Int) * 2804309621683359875347 * (6838576052981719750694 : Int) = (-344396002453359875347 : Int) * 5608619243366719750694 * (3419288026490859875347 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G032082P05AtanReduced - ((q11EdgeS005G032082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G032082P05AtanReduced * ((q11EdgeS005G032082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-344396002453359875347) (6838576052981719750694) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G032082P05AtanRatio = N3.frac (-344396002453359875347) (6838576052981719750694) := by simp only [q11EdgeS005G032082P05AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (6838576052981719750694 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (6838576052981719750694 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-344396002453359875347 : Int) * 6838576052981719750694 = (-344396002453359875347 : Int) * 6838576052981719750694 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G032082P05AtanReduced - ((q11EdgeS005G032082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G032082P05AtanReduced * ((q11EdgeS005G032082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G032082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G032082P05AtanDown_exact : rdn q11EdgeS005G032082P05AtanRatio = q11EdgeS005G032082P05AtanDown := by
  have hBridge1 : q11EdgeS005G032082P05AtanRatio = N3.frac (-344396002453359875347) (6838576052981719750694) := by simp only [q11EdgeS005G032082P05AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (6838576052981719750694 : Nat) := by decide +kernel
  have hInt3 : (-55372259711 : Int) * 6838576052981719750694 ≤ (-344396002453359875347 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-344396002453359875347 : Int) * 1099511627776 < ((-55372259711 : Int)+1) * 6838576052981719750694 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G032082P05AtanRatio) = N3.frac (-55372259711) 1099511627776 := root129_rdn_cert (-55372259711 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G032082P05AtanDown = N3.frac (-55372259711) (1099511627776) := by simp only [q11EdgeS005G032082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-55372259711 : Int) * 1099511627776 = (-55372259711 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G032082P05AtanRatio) = q11EdgeS005G032082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G032082P05AtanUp_exact : rup q11EdgeS005G032082P05AtanRatio = q11EdgeS005G032082P05AtanUp := by
  have hBridge1 : q11EdgeS005G032082P05AtanRatio = N3.frac (-344396002453359875347) (6838576052981719750694) := by simp only [q11EdgeS005G032082P05AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (6838576052981719750694 : Nat) := by decide +kernel
  have hInt3 : ((-55372259710 : Int)-1) * 6838576052981719750694 < (-344396002453359875347 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-344396002453359875347 : Int) * 1099511627776 ≤ (-55372259710 : Int) * 6838576052981719750694 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G032082P05AtanRatio) = N3.frac (-55372259710) 1099511627776 := root129_rup_cert (-55372259710 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G032082P05AtanUp = N3.frac (-27686129855) (549755813888) := by simp only [q11EdgeS005G032082P05AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-55372259710 : Int) * 549755813888 = (-27686129855 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G032082P05AtanRatio) = q11EdgeS005G032082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G032082P05AtanH0 : Rat := ((8939943081080215581634013532933223532476983841498131796592370260725041305299274529613020856557591037013629271362330076869573 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS005G032082P05AtanH1 : Rat := ((2463317620310177936085263107222283369094853296084931050218715881439267607584007683792460997381799227 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS005G032082P05AtanH2 : Rat := ((1222211242094075847904678891436111597406674445043291340912713308243845386693 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS005G032082P05AtanH3 : Rat := ((144403840614368815804267603169170843586826465674815 : Rat) / (693 * 2 ^ 160))
def q11EdgeS005G032082P05AtanH4 : Rat := ((13270589231451399017536247 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G032082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G032082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G032082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G032082P05AtanP1 : Rat := ((3066087145502433803521 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G032082P05AtanP2 : Rat := ((9400890383815262677630827402010578831997441 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G032082P05AtanP3 : Rat := ((28823949162093418062706454919552154407470914568235228939368789761 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G032082P05AtanP4 : Rat := ((88376740008510276821181602329326037214350374127934756451829506265042994081537830548481 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G032082P05AtanP5 : Rat := ((270970786501504011987078726904731496852503845757705792191907874031570780277475274314866837584069094419001601 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G032082P05AtanP6 : Rat := ((830820045298945857224535496395272024040480683915615661287974146958351190273697523201099566940368489753884842265524193045818437121 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G032082P05AtanH6_exact : hsum (-q11EdgeS005G032082P05AtanDown ^ 2) 6 0 = q11EdgeS005G032082P05AtanH6 := by
  have hBridge1 : q11EdgeS005G032082P05AtanDown = N3.frac (-55372259711) (1099511627776) := by simp only [q11EdgeS005G032082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-55372259711 : Int) * (-55372259711 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3066087145502433803521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G032082P05AtanDown * q11EdgeS005G032082P05AtanDown) = N3.frac (3066087145502433803521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082P05AtanDown ^ 2) = (q11EdgeS005G032082P05AtanDown * q11EdgeS005G032082P05AtanDown) := pow_two q11EdgeS005G032082P05AtanDown
  have hBridge8 : (q11EdgeS005G032082P05AtanDown ^ 2) = N3.frac (3066087145502433803521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G032082P05AtanDown ^ 2)) = N3.frac (-3066087145502433803521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3066087145502433803521) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G032082P05AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G032082P05AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G032082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G032082P05AtanH5_exact : hsum (-q11EdgeS005G032082P05AtanDown ^ 2) 5 1 = q11EdgeS005G032082P05AtanH5 := by
  have hBridge1 : q11EdgeS005G032082P05AtanDown = N3.frac (-55372259711) (1099511627776) := by simp only [q11EdgeS005G032082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-55372259711 : Int) * (-55372259711 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3066087145502433803521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G032082P05AtanDown * q11EdgeS005G032082P05AtanDown) = N3.frac (3066087145502433803521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082P05AtanDown ^ 2) = (q11EdgeS005G032082P05AtanDown * q11EdgeS005G032082P05AtanDown) := pow_two q11EdgeS005G032082P05AtanDown
  have hBridge8 : (q11EdgeS005G032082P05AtanDown ^ 2) = N3.frac (3066087145502433803521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G032082P05AtanDown ^ 2)) = N3.frac (-3066087145502433803521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3066087145502433803521) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G032082P05AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G032082P05AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G032082P05AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G032082P05AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-3066087145502433803521 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G032082P05AtanDown ^ 2)) * q11EdgeS005G032082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G032082P05AtanDown ^ 2)) * q11EdgeS005G032082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G032082P05AtanDown ^ 2)) * q11EdgeS005G032082P05AtanH6)) = q11EdgeS005G032082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G032082P05AtanDown ^ 2) 5 0 q11EdgeS005G032082P05AtanH6 q11EdgeS005G032082P05AtanH5 q11EdgeS005G032082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_826844c11fb0cf90 : q11EdgeS005G032082P05AtanH4 = N3.frac (13270589231451399017536247) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G032082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082P05AtanH4_exact : hsum (-q11EdgeS005G032082P05AtanDown ^ 2) 4 2 = q11EdgeS005G032082P05AtanH4 := by
  have hBridge1 : q11EdgeS005G032082P05AtanDown = N3.frac (-55372259711) (1099511627776) := by simp only [q11EdgeS005G032082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-55372259711 : Int) * (-55372259711 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3066087145502433803521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G032082P05AtanDown * q11EdgeS005G032082P05AtanDown) = N3.frac (3066087145502433803521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082P05AtanDown ^ 2) = (q11EdgeS005G032082P05AtanDown * q11EdgeS005G032082P05AtanDown) := pow_two q11EdgeS005G032082P05AtanDown
  have hBridge8 : (q11EdgeS005G032082P05AtanDown ^ 2) = N3.frac (3066087145502433803521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G032082P05AtanDown ^ 2)) = N3.frac (-3066087145502433803521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3066087145502433803521) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G032082P05AtanH4 = N3.frac (13270589231451399017536247) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_826844c11fb0cf90
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G032082P05AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G032082P05AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3066087145502433803521 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-3066087145502433803521 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G032082P05AtanDown ^ 2)) * q11EdgeS005G032082P05AtanH5) = N3.frac (-3066087145502433803521) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-3066087145502433803521 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13270589231451399017536247 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G032082P05AtanDown ^ 2)) * q11EdgeS005G032082P05AtanH5)) = N3.frac (13270589231451399017536247) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13270589231451399017536247 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13270589231451399017536247 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G032082P05AtanDown ^ 2)) * q11EdgeS005G032082P05AtanH5)) = q11EdgeS005G032082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G032082P05AtanDown ^ 2) 4 1 q11EdgeS005G032082P05AtanH5 q11EdgeS005G032082P05AtanH4 q11EdgeS005G032082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_29f4865d91e119e6 : q11EdgeS005G032082P05AtanH3 = N3.frac (144403840614368815804267603169170843586826465674815) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G032082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082P05AtanH3_exact : hsum (-q11EdgeS005G032082P05AtanDown ^ 2) 3 3 = q11EdgeS005G032082P05AtanH3 := by
  have hBridge1 : q11EdgeS005G032082P05AtanDown = N3.frac (-55372259711) (1099511627776) := by simp only [q11EdgeS005G032082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-55372259711 : Int) * (-55372259711 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3066087145502433803521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G032082P05AtanDown * q11EdgeS005G032082P05AtanDown) = N3.frac (3066087145502433803521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082P05AtanDown ^ 2) = (q11EdgeS005G032082P05AtanDown * q11EdgeS005G032082P05AtanDown) := pow_two q11EdgeS005G032082P05AtanDown
  have hBridge8 : (q11EdgeS005G032082P05AtanDown ^ 2) = N3.frac (3066087145502433803521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G032082P05AtanDown ^ 2)) = N3.frac (-3066087145502433803521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3066087145502433803521) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G032082P05AtanH3 = N3.frac (144403840614368815804267603169170843586826465674815) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_29f4865d91e119e6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G032082P05AtanH4 = N3.frac (13270589231451399017536247) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_826844c11fb0cf90
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-3066087145502433803521 : Int) * (13270589231451399017536247 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-40688783055796156842456467105882194158693725687 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G032082P05AtanDown ^ 2)) * q11EdgeS005G032082P05AtanH4) = N3.frac (-40688783055796156842456467105882194158693725687) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-40688783055796156842456467105882194158693725687 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144403840614368815804267603169170843586826465674815 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G032082P05AtanDown ^ 2)) * q11EdgeS005G032082P05AtanH4)) = N3.frac (144403840614368815804267603169170843586826465674815) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144403840614368815804267603169170843586826465674815 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144403840614368815804267603169170843586826465674815 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G032082P05AtanDown ^ 2)) * q11EdgeS005G032082P05AtanH4)) = q11EdgeS005G032082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G032082P05AtanDown ^ 2) 3 2 q11EdgeS005G032082P05AtanH4 q11EdgeS005G032082P05AtanH3 q11EdgeS005G032082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_0e71b2c03d64d8eb : q11EdgeS005G032082P05AtanH2 = N3.frac (1222211242094075847904678891436111597406674445043291340912713308243845386693) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G032082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082P05AtanH2_exact : hsum (-q11EdgeS005G032082P05AtanDown ^ 2) 2 4 = q11EdgeS005G032082P05AtanH2 := by
  have hBridge1 : q11EdgeS005G032082P05AtanDown = N3.frac (-55372259711) (1099511627776) := by simp only [q11EdgeS005G032082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-55372259711 : Int) * (-55372259711 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3066087145502433803521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G032082P05AtanDown * q11EdgeS005G032082P05AtanDown) = N3.frac (3066087145502433803521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082P05AtanDown ^ 2) = (q11EdgeS005G032082P05AtanDown * q11EdgeS005G032082P05AtanDown) := pow_two q11EdgeS005G032082P05AtanDown
  have hBridge8 : (q11EdgeS005G032082P05AtanDown ^ 2) = N3.frac (3066087145502433803521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G032082P05AtanDown ^ 2)) = N3.frac (-3066087145502433803521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3066087145502433803521) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G032082P05AtanH2 = N3.frac (1222211242094075847904678891436111597406674445043291340912713308243845386693) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0e71b2c03d64d8eb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G032082P05AtanH3 = N3.frac (144403840614368815804267603169170843586826465674815) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_29f4865d91e119e6
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-3066087145502433803521 : Int) * (144403840614368815804267603169170843586826465674815 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-442754759468898499309255315746186812354379098302519413111957850388023615 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G032082P05AtanDown ^ 2)) * q11EdgeS005G032082P05AtanH3) = N3.frac (-442754759468898499309255315746186812354379098302519413111957850388023615) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-442754759468898499309255315746186812354379098302519413111957850388023615 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1222211242094075847904678891436111597406674445043291340912713308243845386693 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G032082P05AtanDown ^ 2)) * q11EdgeS005G032082P05AtanH3)) = N3.frac (1222211242094075847904678891436111597406674445043291340912713308243845386693) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1222211242094075847904678891436111597406674445043291340912713308243845386693 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1222211242094075847904678891436111597406674445043291340912713308243845386693 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G032082P05AtanDown ^ 2)) * q11EdgeS005G032082P05AtanH3)) = q11EdgeS005G032082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G032082P05AtanDown ^ 2) 2 3 q11EdgeS005G032082P05AtanH3 q11EdgeS005G032082P05AtanH2 q11EdgeS005G032082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_3873376f7736eacc : q11EdgeS005G032082P05AtanH1 = N3.frac (2463317620310177936085263107222283369094853296084931050218715881439267607584007683792460997381799227) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G032082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082P05AtanH1_exact : hsum (-q11EdgeS005G032082P05AtanDown ^ 2) 1 5 = q11EdgeS005G032082P05AtanH1 := by
  have hBridge1 : q11EdgeS005G032082P05AtanDown = N3.frac (-55372259711) (1099511627776) := by simp only [q11EdgeS005G032082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-55372259711 : Int) * (-55372259711 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3066087145502433803521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G032082P05AtanDown * q11EdgeS005G032082P05AtanDown) = N3.frac (3066087145502433803521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082P05AtanDown ^ 2) = (q11EdgeS005G032082P05AtanDown * q11EdgeS005G032082P05AtanDown) := pow_two q11EdgeS005G032082P05AtanDown
  have hBridge8 : (q11EdgeS005G032082P05AtanDown ^ 2) = N3.frac (3066087145502433803521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G032082P05AtanDown ^ 2)) = N3.frac (-3066087145502433803521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3066087145502433803521) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G032082P05AtanH1 = N3.frac (2463317620310177936085263107222283369094853296084931050218715881439267607584007683792460997381799227) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3873376f7736eacc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G032082P05AtanH2 = N3.frac (1222211242094075847904678891436111597406674445043291340912713308243845386693) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0e71b2c03d64d8eb
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-3066087145502433803521 : Int) * (1222211242094075847904678891436111597406674445043291340912713308243845386693 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-3747406178473209080986963403549323271270427237002899070117175595396175692632151484060213029946053 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G032082P05AtanDown ^ 2)) * q11EdgeS005G032082P05AtanH2) = N3.frac (-3747406178473209080986963403549323271270427237002899070117175595396175692632151484060213029946053) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-3747406178473209080986963403549323271270427237002899070117175595396175692632151484060213029946053 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2463317620310177936085263107222283369094853296084931050218715881439267607584007683792460997381799227 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G032082P05AtanDown ^ 2)) * q11EdgeS005G032082P05AtanH2)) = N3.frac (2463317620310177936085263107222283369094853296084931050218715881439267607584007683792460997381799227) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2463317620310177936085263107222283369094853296084931050218715881439267607584007683792460997381799227 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2463317620310177936085263107222283369094853296084931050218715881439267607584007683792460997381799227 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G032082P05AtanDown ^ 2)) * q11EdgeS005G032082P05AtanH2)) = q11EdgeS005G032082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G032082P05AtanDown ^ 2) 1 4 q11EdgeS005G032082P05AtanH2 q11EdgeS005G032082P05AtanH1 q11EdgeS005G032082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_2d9dd63713a79adc : q11EdgeS005G032082P05AtanH0 = N3.frac (8939943081080215581634013532933223532476983841498131796592370260725041305299274529613020856557591037013629271362330076869573) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G032082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082P05AtanH0_exact : hsum (-q11EdgeS005G032082P05AtanDown ^ 2) 0 6 = q11EdgeS005G032082P05AtanH0 := by
  have hBridge1 : q11EdgeS005G032082P05AtanDown = N3.frac (-55372259711) (1099511627776) := by simp only [q11EdgeS005G032082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-55372259711 : Int) * (-55372259711 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3066087145502433803521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G032082P05AtanDown * q11EdgeS005G032082P05AtanDown) = N3.frac (3066087145502433803521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082P05AtanDown ^ 2) = (q11EdgeS005G032082P05AtanDown * q11EdgeS005G032082P05AtanDown) := pow_two q11EdgeS005G032082P05AtanDown
  have hBridge8 : (q11EdgeS005G032082P05AtanDown ^ 2) = N3.frac (3066087145502433803521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G032082P05AtanDown ^ 2)) = N3.frac (-3066087145502433803521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3066087145502433803521) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G032082P05AtanH0 = N3.frac (8939943081080215581634013532933223532476983841498131796592370260725041305299274529613020856557591037013629271362330076869573) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2d9dd63713a79adc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G032082P05AtanH1 = N3.frac (2463317620310177936085263107222283369094853296084931050218715881439267607584007683792460997381799227) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3873376f7736eacc
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-3066087145502433803521 : Int) * (2463317620310177936085263107222283369094853296084931050218715881439267607584007683792460997381799227 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-7552746490922681523746398057212612075446730655127675365864409688302704989080209778700292558086548911775219523239987678267 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G032082P05AtanDown ^ 2)) * q11EdgeS005G032082P05AtanH1) = N3.frac (-7552746490922681523746398057212612075446730655127675365864409688302704989080209778700292558086548911775219523239987678267) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-7552746490922681523746398057212612075446730655127675365864409688302704989080209778700292558086548911775219523239987678267 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8939943081080215581634013532933223532476983841498131796592370260725041305299274529613020856557591037013629271362330076869573 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G032082P05AtanDown ^ 2)) * q11EdgeS005G032082P05AtanH1)) = N3.frac (8939943081080215581634013532933223532476983841498131796592370260725041305299274529613020856557591037013629271362330076869573) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8939943081080215581634013532933223532476983841498131796592370260725041305299274529613020856557591037013629271362330076869573 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8939943081080215581634013532933223532476983841498131796592370260725041305299274529613020856557591037013629271362330076869573 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G032082P05AtanDown ^ 2)) * q11EdgeS005G032082P05AtanH1)) = q11EdgeS005G032082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G032082P05AtanDown ^ 2) 0 5 q11EdgeS005G032082P05AtanH1 q11EdgeS005G032082P05AtanH0 q11EdgeS005G032082P05AtanH1_exact hBridge33
theorem q11EdgeS005G032082P05AtanP0_exact : (q11EdgeS005G032082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G032082P05AtanP0 := by
  have hBridge1 : q11EdgeS005G032082P05AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G032082P05AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G032082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_fe000acd99ec07a2 : q11EdgeS005G032082P05AtanP1 = N3.frac (3066087145502433803521) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G032082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082P05AtanP1_exact : (q11EdgeS005G032082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G032082P05AtanP1 := by
  have hBridge1 : q11EdgeS005G032082P05AtanP1 = N3.frac (3066087145502433803521) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_fe000acd99ec07a2
  have hBridge2 : q11EdgeS005G032082P05AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G032082P05AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G032082P05AtanDown = N3.frac (-55372259711) (1099511627776) := by simp only [q11EdgeS005G032082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-55372259711 : Int) * (-55372259711 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3066087145502433803521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G032082P05AtanDown * q11EdgeS005G032082P05AtanDown) = N3.frac (3066087145502433803521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G032082P05AtanDown ^ 2) = (q11EdgeS005G032082P05AtanDown * q11EdgeS005G032082P05AtanDown) := pow_two q11EdgeS005G032082P05AtanDown
  have hBridge10 : (q11EdgeS005G032082P05AtanDown ^ 2) = N3.frac (3066087145502433803521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3066087145502433803521 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3066087145502433803521 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G032082P05AtanP0 * (q11EdgeS005G032082P05AtanDown ^ 2)) = N3.frac (3066087145502433803521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3066087145502433803521 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (3066087145502433803521 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G032082P05AtanP0 * (q11EdgeS005G032082P05AtanDown ^ 2)) = q11EdgeS005G032082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G032082P05AtanDown ^ 2) 0 q11EdgeS005G032082P05AtanP0 q11EdgeS005G032082P05AtanP1 q11EdgeS005G032082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_3c035dc8ef28c098 : q11EdgeS005G032082P05AtanP2 = N3.frac (9400890383815262677630827402010578831997441) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G032082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082P05AtanP2_exact : (q11EdgeS005G032082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G032082P05AtanP2 := by
  have hBridge1 : q11EdgeS005G032082P05AtanP2 = N3.frac (9400890383815262677630827402010578831997441) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3c035dc8ef28c098
  have hBridge2 : q11EdgeS005G032082P05AtanP1 = N3.frac (3066087145502433803521) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_fe000acd99ec07a2
  have hBridge3 : q11EdgeS005G032082P05AtanDown = N3.frac (-55372259711) (1099511627776) := by simp only [q11EdgeS005G032082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-55372259711 : Int) * (-55372259711 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3066087145502433803521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G032082P05AtanDown * q11EdgeS005G032082P05AtanDown) = N3.frac (3066087145502433803521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G032082P05AtanDown ^ 2) = (q11EdgeS005G032082P05AtanDown * q11EdgeS005G032082P05AtanDown) := pow_two q11EdgeS005G032082P05AtanDown
  have hBridge10 : (q11EdgeS005G032082P05AtanDown ^ 2) = N3.frac (3066087145502433803521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3066087145502433803521 : Int) * (3066087145502433803521 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (9400890383815262677630827402010578831997441 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G032082P05AtanP1 * (q11EdgeS005G032082P05AtanDown ^ 2)) = N3.frac (9400890383815262677630827402010578831997441) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9400890383815262677630827402010578831997441 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (9400890383815262677630827402010578831997441 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G032082P05AtanP1 * (q11EdgeS005G032082P05AtanDown ^ 2)) = q11EdgeS005G032082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G032082P05AtanDown ^ 2) 1 q11EdgeS005G032082P05AtanP1 q11EdgeS005G032082P05AtanP2 q11EdgeS005G032082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_760a6dc0554acc37 : q11EdgeS005G032082P05AtanP3 = N3.frac (28823949162093418062706454919552154407470914568235228939368789761) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G032082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082P05AtanP3_exact : (q11EdgeS005G032082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G032082P05AtanP3 := by
  have hBridge1 : q11EdgeS005G032082P05AtanP3 = N3.frac (28823949162093418062706454919552154407470914568235228939368789761) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_760a6dc0554acc37
  have hBridge2 : q11EdgeS005G032082P05AtanP2 = N3.frac (9400890383815262677630827402010578831997441) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3c035dc8ef28c098
  have hBridge3 : q11EdgeS005G032082P05AtanDown = N3.frac (-55372259711) (1099511627776) := by simp only [q11EdgeS005G032082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-55372259711 : Int) * (-55372259711 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3066087145502433803521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G032082P05AtanDown * q11EdgeS005G032082P05AtanDown) = N3.frac (3066087145502433803521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G032082P05AtanDown ^ 2) = (q11EdgeS005G032082P05AtanDown * q11EdgeS005G032082P05AtanDown) := pow_two q11EdgeS005G032082P05AtanDown
  have hBridge10 : (q11EdgeS005G032082P05AtanDown ^ 2) = N3.frac (3066087145502433803521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9400890383815262677630827402010578831997441 : Int) * (3066087145502433803521 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (28823949162093418062706454919552154407470914568235228939368789761 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G032082P05AtanP2 * (q11EdgeS005G032082P05AtanDown ^ 2)) = N3.frac (28823949162093418062706454919552154407470914568235228939368789761) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (28823949162093418062706454919552154407470914568235228939368789761 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (28823949162093418062706454919552154407470914568235228939368789761 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G032082P05AtanP2 * (q11EdgeS005G032082P05AtanDown ^ 2)) = q11EdgeS005G032082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G032082P05AtanDown ^ 2) 2 q11EdgeS005G032082P05AtanP2 q11EdgeS005G032082P05AtanP3 q11EdgeS005G032082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_b35cb7b802cb64fb : q11EdgeS005G032082P05AtanP4 = N3.frac (88376740008510276821181602329326037214350374127934756451829506265042994081537830548481) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G032082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082P05AtanP4_exact : (q11EdgeS005G032082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G032082P05AtanP4 := by
  have hBridge1 : q11EdgeS005G032082P05AtanP4 = N3.frac (88376740008510276821181602329326037214350374127934756451829506265042994081537830548481) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b35cb7b802cb64fb
  have hBridge2 : q11EdgeS005G032082P05AtanP3 = N3.frac (28823949162093418062706454919552154407470914568235228939368789761) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_760a6dc0554acc37
  have hBridge3 : q11EdgeS005G032082P05AtanDown = N3.frac (-55372259711) (1099511627776) := by simp only [q11EdgeS005G032082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-55372259711 : Int) * (-55372259711 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3066087145502433803521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G032082P05AtanDown * q11EdgeS005G032082P05AtanDown) = N3.frac (3066087145502433803521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G032082P05AtanDown ^ 2) = (q11EdgeS005G032082P05AtanDown * q11EdgeS005G032082P05AtanDown) := pow_two q11EdgeS005G032082P05AtanDown
  have hBridge10 : (q11EdgeS005G032082P05AtanDown ^ 2) = N3.frac (3066087145502433803521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (28823949162093418062706454919552154407470914568235228939368789761 : Int) * (3066087145502433803521 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (88376740008510276821181602329326037214350374127934756451829506265042994081537830548481 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G032082P05AtanP3 * (q11EdgeS005G032082P05AtanDown ^ 2)) = N3.frac (88376740008510276821181602329326037214350374127934756451829506265042994081537830548481) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (88376740008510276821181602329326037214350374127934756451829506265042994081537830548481 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (88376740008510276821181602329326037214350374127934756451829506265042994081537830548481 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G032082P05AtanP3 * (q11EdgeS005G032082P05AtanDown ^ 2)) = q11EdgeS005G032082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G032082P05AtanDown ^ 2) 3 q11EdgeS005G032082P05AtanP3 q11EdgeS005G032082P05AtanP4 q11EdgeS005G032082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_756fddf085b01a28 : q11EdgeS005G032082P05AtanP5 = N3.frac (270970786501504011987078726904731496852503845757705792191907874031570780277475274314866837584069094419001601) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G032082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082P05AtanP5_exact : (q11EdgeS005G032082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G032082P05AtanP5 := by
  have hBridge1 : q11EdgeS005G032082P05AtanP5 = N3.frac (270970786501504011987078726904731496852503845757705792191907874031570780277475274314866837584069094419001601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_756fddf085b01a28
  have hBridge2 : q11EdgeS005G032082P05AtanP4 = N3.frac (88376740008510276821181602329326037214350374127934756451829506265042994081537830548481) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b35cb7b802cb64fb
  have hBridge3 : q11EdgeS005G032082P05AtanDown = N3.frac (-55372259711) (1099511627776) := by simp only [q11EdgeS005G032082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-55372259711 : Int) * (-55372259711 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3066087145502433803521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G032082P05AtanDown * q11EdgeS005G032082P05AtanDown) = N3.frac (3066087145502433803521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G032082P05AtanDown ^ 2) = (q11EdgeS005G032082P05AtanDown * q11EdgeS005G032082P05AtanDown) := pow_two q11EdgeS005G032082P05AtanDown
  have hBridge10 : (q11EdgeS005G032082P05AtanDown ^ 2) = N3.frac (3066087145502433803521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (88376740008510276821181602329326037214350374127934756451829506265042994081537830548481 : Int) * (3066087145502433803521 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (270970786501504011987078726904731496852503845757705792191907874031570780277475274314866837584069094419001601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G032082P05AtanP4 * (q11EdgeS005G032082P05AtanDown ^ 2)) = N3.frac (270970786501504011987078726904731496852503845757705792191907874031570780277475274314866837584069094419001601) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (270970786501504011987078726904731496852503845757705792191907874031570780277475274314866837584069094419001601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (270970786501504011987078726904731496852503845757705792191907874031570780277475274314866837584069094419001601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G032082P05AtanP4 * (q11EdgeS005G032082P05AtanDown ^ 2)) = q11EdgeS005G032082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G032082P05AtanDown ^ 2) 4 q11EdgeS005G032082P05AtanP4 q11EdgeS005G032082P05AtanP5 q11EdgeS005G032082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_f66ec14244ebb768 : q11EdgeS005G032082P05AtanP6 = N3.frac (830820045298945857224535496395272024040480683915615661287974146958351190273697523201099566940368489753884842265524193045818437121) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G032082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082P05AtanP6_exact : (q11EdgeS005G032082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G032082P05AtanP6 := by
  have hBridge1 : q11EdgeS005G032082P05AtanP6 = N3.frac (830820045298945857224535496395272024040480683915615661287974146958351190273697523201099566940368489753884842265524193045818437121) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_f66ec14244ebb768
  have hBridge2 : q11EdgeS005G032082P05AtanP5 = N3.frac (270970786501504011987078726904731496852503845757705792191907874031570780277475274314866837584069094419001601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_756fddf085b01a28
  have hBridge3 : q11EdgeS005G032082P05AtanDown = N3.frac (-55372259711) (1099511627776) := by simp only [q11EdgeS005G032082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-55372259711 : Int) * (-55372259711 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3066087145502433803521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G032082P05AtanDown * q11EdgeS005G032082P05AtanDown) = N3.frac (3066087145502433803521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G032082P05AtanDown ^ 2) = (q11EdgeS005G032082P05AtanDown * q11EdgeS005G032082P05AtanDown) := pow_two q11EdgeS005G032082P05AtanDown
  have hBridge10 : (q11EdgeS005G032082P05AtanDown ^ 2) = N3.frac (3066087145502433803521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (270970786501504011987078726904731496852503845757705792191907874031570780277475274314866837584069094419001601 : Int) * (3066087145502433803521 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (830820045298945857224535496395272024040480683915615661287974146958351190273697523201099566940368489753884842265524193045818437121 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G032082P05AtanP5 * (q11EdgeS005G032082P05AtanDown ^ 2)) = N3.frac (830820045298945857224535496395272024040480683915615661287974146958351190273697523201099566940368489753884842265524193045818437121) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (830820045298945857224535496395272024040480683915615661287974146958351190273697523201099566940368489753884842265524193045818437121 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (830820045298945857224535496395272024040480683915615661287974146958351190273697523201099566940368489753884842265524193045818437121 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G032082P05AtanP5 * (q11EdgeS005G032082P05AtanDown ^ 2)) = q11EdgeS005G032082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G032082P05AtanDown ^ 2) 5 q11EdgeS005G032082P05AtanP5 q11EdgeS005G032082P05AtanP6 q11EdgeS005G032082P05AtanP5_exact hBridge19
def q11EdgeS005G032082P05AtanSeries : QI := ⟨((-7779828194075522884377834115152790083337569964118506091359270968308647131658156040402615401374922244697920657826335465311520648246428596289214191047807203967479 : Rat) / (45045 * 2 ^ 520)), ((-7779828193934903402118473827801964575623516114056524172324352533931406725705608511257164598321189017530703883340865364876985964125877736739503394120368898014729 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS005G032082P05AtanShifted : QI := ⟨((6094536194350077304348575600020770967750058775963389522915058179227754518376299551628610441591436269821361808419410942537135551945109931466203847784301878913494812097200694713 : Rat) / (4295825958251953125 * 2 ^ 520)), ((1218907238872697564645006042028902369457523155621627119475797076117399925625707647683909901112053407978881643681415370854705912121921947520178099362275756719569894017191501531 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS005G032082P05AtanPositive : QI := ⟨((3413367356819401821349587683544177321928363407164758192101759389217123505211232682837811288427924062318453721518155248027339930970024471561242655033447232109127089929237700901 : Rat) / (859165191650390625 * 2 ^ 520)), ((17066836784110419625698117967810968344446746102915336636878523467926867562529539530817940679537975364327673468232852328252524508857885135640205019854867768995033699397577038407 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G032082P05AtanValue : QI := ⟨((-79540525491 : Rat) / 68719476736), ((-636324203927 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_a255059391728bd0 : q11EdgeS005G032082P05AtanSeries.lo = N3.frac (-7779828194075522884377834115152790083337569964118506091359270968308647131658156040402615401374922244697920657826335465311520648246428596289214191047807203967479) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G032082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4f40ed5658811869 : q11EdgeS005G032082P05AtanSeries.hi = N3.frac (-7779828193934903402118473827801964575623516114056524172324352533931406725705608511257164598321189017530703883340865364876985964125877736739503394120368898014729) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G032082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082P05AtanSeries_exact : atser q11EdgeS005G032082P05AtanRatio = q11EdgeS005G032082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G032082P05AtanRatio q11EdgeS005G032082P05AtanDown q11EdgeS005G032082P05AtanUp q11EdgeS005G032082P05AtanH0 q11EdgeS005G032082P05AtanP6 q11EdgeS005G032082P05AtanSeries
    q11EdgeS005G032082P05AtanDown_exact q11EdgeS005G032082P05AtanUp_exact q11EdgeS005G032082P05AtanH0_exact q11EdgeS005G032082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G032082P05AtanDown = N3.frac (-55372259711) (1099511627776) := by simp only [q11EdgeS005G032082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G032082P05AtanUp = N3.frac (-27686129855) (549755813888) := by simp only [q11EdgeS005G032082P05AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G032082P05AtanH0 = N3.frac (8939943081080215581634013532933223532476983841498131796592370260725041305299274529613020856557591037013629271362330076869573) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2d9dd63713a79adc
  have hBridge7 : q11EdgeS005G032082P05AtanP6 = N3.frac (830820045298945857224535496395272024040480683915615661287974146958351190273697523201099566940368489753884842265524193045818437121) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_f66ec14244ebb768
  have hInt8 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-55372259711 : Int) * 1 < (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge11 : q11EdgeS005G032082P05AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-55372259711 : Int) * (8939943081080215581634013532933223532476983841498131796592370260725041305299274529613020856557591037013629271362330076869573 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-495024850087131227610107519096867105060732392401385013162219750877939770318233869833619551196566608330044493860546635798528590029673403 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G032082P05AtanDown * q11EdgeS005G032082P05AtanH0) = N3.frac (-495024850087131227610107519096867105060732392401385013162219750877939770318233869833619551196566608330044493860546635798528590029673403) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G032082P05AtanDown) = N3.frac (55372259711) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-55372259711) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (55372259711 : Int) * (830820045298945857224535496395272024040480683915615661287974146958351190273697523201099566940368489753884842265524193045818437121 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (46004383321398014640764505147737306827662132007054370805296713226431502808181156426948733301391713664692953957112875238886758622816135132031 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G032082P05AtanDown) * q11EdgeS005G032082P05AtanP6) = N3.frac (46004383321398014640764505147737306827662132007054370805296713226431502808181156426948733301391713664692953957112875238886758622816135132031) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (46004383321398014640764505147737306827662132007054370805296713226431502808181156426948733301391713664692953957112875238886758622816135132031 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (46004383321398014640764505147737306827662132007054370805296713226431502808181156426948733301391713664692953957112875238886758622816135132031 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G032082P05AtanDown) * q11EdgeS005G032082P05AtanP6) / (13 : Rat)) = N3.frac (46004383321398014640764505147737306827662132007054370805296713226431502808181156426948733301391713664692953957112875238886758622816135132031) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-495024850087131227610107519096867105060732392401385013162219750877939770318233869833619551196566608330044493860546635798528590029673403 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (46004383321398014640764505147737306827662132007054370805296713226431502808181156426948733301391713664692953957112875238886758622816135132031 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-7779828194075522884377834115152790083337569964118506091359270968308647131658156040402615401374922244697920657826335465311520648246428596289214191047807203967479 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G032082P05AtanDown * q11EdgeS005G032082P05AtanH0) - (((-q11EdgeS005G032082P05AtanDown) * q11EdgeS005G032082P05AtanP6) / (13 : Rat))) = N3.frac (-7779828194075522884377834115152790083337569964118506091359270968308647131658156040402615401374922244697920657826335465311520648246428596289214191047807203967479) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-495024850087131227610107519096867105060732392401385013162219750877939770318233869833619551196566608330044493860546635798528590029673403 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (46004383321398014640764505147737306827662132007054370805296713226431502808181156426948733301391713664692953957112875238886758622816135132031 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-7779828194075522565567457697864548622839549290298969775660696159421857450951933381232300940679508205943198879181759768989349725454203190803976934931990738992649 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G032082P05AtanDown * q11EdgeS005G032082P05AtanH0) + (((-q11EdgeS005G032082P05AtanDown) * q11EdgeS005G032082P05AtanP6) / (13 : Rat))) = N3.frac (-7779828194075522565567457697864548622839549290298969775660696159421857450951933381232300940679508205943198879181759768989349725454203190803976934931990738992649) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-27686129855 : Int) * 1099511627776 - (-55372259711 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge44 : (q11EdgeS005G032082P05AtanUp - q11EdgeS005G032082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-7779828194075522565567457697864548622839549290298969775660696159421857450951933381232300940679508205943198879181759768989349725454203190803976934931990738992649 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-7779828193934903402118473827801964575623516114056524172324352533931406725705608511257164598321189017530703883340865364876985964125877736739503394120368898014729 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G032082P05AtanDown * q11EdgeS005G032082P05AtanH0) + (((-q11EdgeS005G032082P05AtanDown) * q11EdgeS005G032082P05AtanP6) / (13 : Rat))) + (q11EdgeS005G032082P05AtanUp - q11EdgeS005G032082P05AtanDown)) = N3.frac (-7779828193934903402118473827801964575623516114056524172324352533931406725705608511257164598321189017530703883340865364876985964125877736739503394120368898014729) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G032082P05AtanSeries.lo = N3.frac (-7779828194075522884377834115152790083337569964118506091359270968308647131658156040402615401374922244697920657826335465311520648246428596289214191047807203967479) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a255059391728bd0
  have hBridge53 : q11EdgeS005G032082P05AtanSeries.hi = N3.frac (-7779828193934903402118473827801964575623516114056524172324352533931406725705608511257164598321189017530703883340865364876985964125877736739503394120368898014729) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4f40ed5658811869
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-7779828194075522884377834115152790083337569964118506091359270968308647131658156040402615401374922244697920657826335465311520648246428596289214191047807203967479 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-7779828194075522884377834115152790083337569964118506091359270968308647131658156040402615401374922244697920657826335465311520648246428596289214191047807203967479 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G032082P05AtanDown * q11EdgeS005G032082P05AtanH0) - (((-q11EdgeS005G032082P05AtanDown) * q11EdgeS005G032082P05AtanP6) / (13 : Rat))) = q11EdgeS005G032082P05AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-7779828193934903402118473827801964575623516114056524172324352533931406725705608511257164598321189017530703883340865364876985964125877736739503394120368898014729 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-7779828193934903402118473827801964575623516114056524172324352533931406725705608511257164598321189017530703883340865364876985964125877736739503394120368898014729 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G032082P05AtanDown * q11EdgeS005G032082P05AtanH0) + (((-q11EdgeS005G032082P05AtanDown) * q11EdgeS005G032082P05AtanP6) / (13 : Rat))) + (q11EdgeS005G032082P05AtanUp - q11EdgeS005G032082P05AtanDown)) = q11EdgeS005G032082P05AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_13f1ba3f2664719f : q11EdgeS005G032082P05AtanShifted.lo = N3.frac (6094536194350077304348575600020770967750058775963389522915058179227754518376299551628610441591436269821361808419410942537135551945109931466203847784301878913494812097200694713) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G032082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4e4969d1b4695f07 : q11EdgeS005G032082P05AtanShifted.hi = N3.frac (1218907238872697564645006042028902369457523155621627119475797076117399925625707647683909901112053407978881643681415370854705912121921947520178099362275756719569894017191501531) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G032082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082P05AtanShifted_exact : atanS q11EdgeS005G032082P05AtanReduced = q11EdgeS005G032082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G032082P05AtanReduced q11EdgeS005G032082P05AtanRatio q11EdgeS005G032082P05AtanIndex q11EdgeS005G032082P05AtanSeries q11EdgeS005G032082P05AtanShifted
    q11EdgeS005G032082P05AtanIndex_exact q11EdgeS005G032082P05AtanRatio_exact q11EdgeS005G032082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G032082P05AtanSeries.lo = N3.frac (-7779828194075522884377834115152790083337569964118506091359270968308647131658156040402615401374922244697920657826335465311520648246428596289214191047807203967479) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a255059391728bd0
  have hBridge9 : q11EdgeS005G032082P05AtanSeries.hi = N3.frac (-7779828193934903402118473827801964575623516114056524172324352533931406725705608511257164598321189017530703883340865364876985964125877736739503394120368898014729) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4f40ed5658811869
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((463647609000806116214 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-7779828194075522884377834115152790083337569964118506091359270968308647131658156040402615401374922244697920657826335465311520648246428596289214191047807203967479 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (6094536194350077304348575600020770967750058775963389522915058179227754518376299551628610441591436269821361808419410942537135551945109931466203847784301878913494812097200694713 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS005G032082P05AtanSeries.lo) = N3.frac (6094536194350077304348575600020770967750058775963389522915058179227754518376299551628610441591436269821361808419410942537135551945109931466203847784301878913494812097200694713) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((463647609000806116215 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-7779828193934903402118473827801964575623516114056524172324352533931406725705608511257164598321189017530703883340865364876985964125877736739503394120368898014729 : Int) * 1000000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (1218907238872697564645006042028902369457523155621627119475797076117399925625707647683909901112053407978881643681415370854705912121921947520178099362275756719569894017191501531 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS005G032082P05AtanSeries.hi) = N3.frac (1218907238872697564645006042028902369457523155621627119475797076117399925625707647683909901112053407978881643681415370854705912121921947520178099362275756719569894017191501531) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G032082P05AtanShifted.lo = N3.frac (6094536194350077304348575600020770967750058775963389522915058179227754518376299551628610441591436269821361808419410942537135551945109931466203847784301878913494812097200694713) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_13f1ba3f2664719f
  have hBridge21 : q11EdgeS005G032082P05AtanShifted.hi = N3.frac (1218907238872697564645006042028902369457523155621627119475797076117399925625707647683909901112053407978881643681415370854705912121921947520178099362275756719569894017191501531) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4e4969d1b4695f07
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (6094536194350077304348575600020770967750058775963389522915058179227754518376299551628610441591436269821361808419410942537135551945109931466203847784301878913494812097200694713 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (6094536194350077304348575600020770967750058775963389522915058179227754518376299551628610441591436269821361808419410942537135551945109931466203847784301878913494812097200694713 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS005G032082P05AtanSeries.lo) = q11EdgeS005G032082P05AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt27 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt28 : (1218907238872697564645006042028902369457523155621627119475797076117399925625707647683909901112053407978881643681415370854705912121921947520178099362275756719569894017191501531 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (1218907238872697564645006042028902369457523155621627119475797076117399925625707647683909901112053407978881643681415370854705912121921947520178099362275756719569894017191501531 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS005G032082P05AtanSeries.hi) = q11EdgeS005G032082P05AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G032082P05AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_1d33c24c89ac56cc : q11EdgeS005G032082P05AtanPositive.lo = N3.frac (3413367356819401821349587683544177321928363407164758192101759389217123505211232682837811288427924062318453721518155248027339930970024471561242655033447232109127089929237700901) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G032082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3780614014b595c3 : q11EdgeS005G032082P05AtanPositive.hi = N3.frac (17066836784110419625698117967810968344446746102915336636878523467926867562529539530817940679537975364327673468232852328252524508857885135640205019854867768995033699397577038407) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G032082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082P05AtanPositive_exact : atanP q11EdgeS005G032082P05AtanMagnitude = q11EdgeS005G032082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G032082P05AtanMagnitude q11EdgeS005G032082P05AtanReduced q11EdgeS005G032082P05AtanShifted q11EdgeS005G032082P05AtanPositive
    q11EdgeS005G032082P05AtanReduced_exact q11EdgeS005G032082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G032082P05AtanMagnitude = N3.frac (2804309621683359875347) (1229956809615000000000) := by simp only [q11EdgeS005G032082P05AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (1229956809615000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 1229956809615000000000 < (2804309621683359875347 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G032082P05AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G032082P05AtanShifted.lo = N3.frac (6094536194350077304348575600020770967750058775963389522915058179227754518376299551628610441591436269821361808419410942537135551945109931466203847784301878913494812097200694713) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_13f1ba3f2664719f
  have hBridge24 : q11EdgeS005G032082P05AtanShifted.hi = N3.frac (1218907238872697564645006042028902369457523155621627119475797076117399925625707647683909901112053407978881643681415370854705912121921947520178099362275756719569894017191501531) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4e4969d1b4695f07
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) - (1218907238872697564645006042028902369457523155621627119475797076117399925625707647683909901112053407978881643681415370854705912121921947520178099362275756719569894017191501531 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (3413367356819401821349587683544177321928363407164758192101759389217123505211232682837811288427924062318453721518155248027339930970024471561242655033447232109127089929237700901 : Int) * 100000000000000000000 * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G032082P05AtanShifted.hi) = N3.frac (3413367356819401821349587683544177321928363407164758192101759389217123505211232682837811288427924062318453721518155248027339930970024471561242655033447232109127089929237700901) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (6094536194350077304348575600020770967750058775963389522915058179227754518376299551628610441591436269821361808419410942537135551945109931466203847784301878913494812097200694713 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (17066836784110419625698117967810968344446746102915336636878523467926867562529539530817940679537975364327673468232852328252524508857885135640205019854867768995033699397577038407 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G032082P05AtanShifted.lo) = N3.frac (17066836784110419625698117967810968344446746102915336636878523467926867562529539530817940679537975364327673468232852328252524508857885135640205019854867768995033699397577038407) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G032082P05AtanPositive.lo = N3.frac (3413367356819401821349587683544177321928363407164758192101759389217123505211232682837811288427924062318453721518155248027339930970024471561242655033447232109127089929237700901) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1d33c24c89ac56cc
  have hBridge46 : q11EdgeS005G032082P05AtanPositive.hi = N3.frac (17066836784110419625698117967810968344446746102915336636878523467926867562529539530817940679537975364327673468232852328252524508857885135640205019854867768995033699397577038407) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3780614014b595c3
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (3413367356819401821349587683544177321928363407164758192101759389217123505211232682837811288427924062318453721518155248027339930970024471561242655033447232109127089929237700901 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (3413367356819401821349587683544177321928363407164758192101759389217123505211232682837811288427924062318453721518155248027339930970024471561242655033447232109127089929237700901 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G032082P05AtanShifted.hi) = q11EdgeS005G032082P05AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (17066836784110419625698117967810968344446746102915336636878523467926867562529539530817940679537975364327673468232852328252524508857885135640205019854867768995033699397577038407 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (17066836784110419625698117967810968344446746102915336636878523467926867562529539530817940679537975364327673468232852328252524508857885135640205019854867768995033699397577038407 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G032082P05AtanShifted.lo) = q11EdgeS005G032082P05AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G032082P05AtanValue_exact : atanI q11EdgeS005G032082P05AtanArgument = q11EdgeS005G032082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G032082P05AtanArgument q11EdgeS005G032082P05AtanMagnitude q11EdgeS005G032082P05AtanPositive q11EdgeS005G032082P05AtanValue
    q11EdgeS005G032082P05AtanMagnitude_exact q11EdgeS005G032082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G032082P05AtanArgument = N3.frac (-2804309621683359875347) (1229956809615000000000) := by simp only [q11EdgeS005G032082P05AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1229956809615000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-2804309621683359875347 : Int) * 1 < (0 : Int) * 1229956809615000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G032082P05AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G032082P05AtanPositive.lo = N3.frac (3413367356819401821349587683544177321928363407164758192101759389217123505211232682837811288427924062318453721518155248027339930970024471561242655033447232109127089929237700901) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1d33c24c89ac56cc
  have hBridge10 : q11EdgeS005G032082P05AtanPositive.hi = N3.frac (17066836784110419625698117967810968344446746102915336636878523467926867562529539530817940679537975364327673468232852328252524508857885135640205019854867768995033699397577038407) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3780614014b595c3
  have hBridge11 : (-q11EdgeS005G032082P05AtanPositive.hi) = N3.frac (-17066836784110419625698117967810968344446746102915336636878523467926867562529539530817940679537975364327673468232852328252524508857885135640205019854867768995033699397577038407) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (17066836784110419625698117967810968344446746102915336636878523467926867562529539530817940679537975364327673468232852328252524508857885135640205019854867768995033699397577038407) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)))
  have hInt12 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : (-1272648407856 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (-17066836784110419625698117967810968344446746102915336636878523467926867562529539530817940679537975364327673468232852328252524508857885135640205019854867768995033699397577038407 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 4013762471523600775597165752576043131025893351385347130079930139147237134824136197403582370053875812247656171598658482875457534294779778787211280085725867394999910758160007168 rfl
  have hInt14 : (-17066836784110419625698117967810968344446746102915336636878523467926867562529539530817940679537975364327673468232852328252524508857885135640205019854867768995033699397577038407 : Int) * 1099511627776 < ((-1272648407856 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 10731225521744570277877247236783877250133970745015638214147555828441797551080720335068107760828159463638512897053935856985561597816160974221507072440618324605000089241839992831 rfl
  have hBridge15 : (rdn (-q11EdgeS005G032082P05AtanPositive.hi)) = N3.frac (-1272648407856) 1099511627776 := root129_rdn_cert (-1272648407856 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G032082P05AtanPositive.lo) = N3.frac (-3413367356819401821349587683544177321928363407164758192101759389217123505211232682837811288427924062318453721518155248027339930970024471561242655033447232109127089929237700901) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (3413367356819401821349587683544177321928363407164758192101759389217123505211232682837811288427924062318453721518155248027339930970024471561242655033447232109127089929237700901) (((859165191650390625 * 2 ^ 520 : Nat) : Int)))
  have hInt17 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((-1272648407854 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (-3413367356819401821349587683544177321928363407164758192101759389217123505211232682837811288427924062318453721518155248027339930970024471561242655033447232109127089929237700901 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 802759199697648297827169686293927027181705977623453644696817687403869385965081845093134323414232057462600652644611639601449519699910746204504677597265317445918827513668173823 rfl
  have hInt19 : (-3413367356819401821349587683544177321928363407164758192101759389217123505211232682837811288427924062318453721518155248027339930970024471561242655033447232109127089929237700901 : Int) * 1099511627776 ≤ (-1272648407854 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2146238398955985912867712911578057049050266841656743424148679506113937551215889461401203702762174997714633161085907228370754306722277404397238992908003520954081172486331826176 rfl
  have hBridge20 : (rup (-q11EdgeS005G032082P05AtanPositive.lo)) = N3.frac (-1272648407854) 1099511627776 := root129_rup_cert (-1272648407854 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G032082P05AtanValue.lo = N3.frac (-79540525491) (68719476736) := by simp only [q11EdgeS005G032082P05AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G032082P05AtanValue.hi = N3.frac (-636324203927) (549755813888) := by simp only [q11EdgeS005G032082P05AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-1272648407856 : Int) * 68719476736 = (-79540525491 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G032082P05AtanPositive.hi)) = q11EdgeS005G032082P05AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-1272648407854 : Int) * 549755813888 = (-636324203927 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G032082P05AtanPositive.lo)) = q11EdgeS005G032082P05AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G032082P05 : EV := ⟨⟨((482151637935 : Rat) / 1099511627776), ((241075818969 : Rat) / 549755813888)⟩, ⟨((28158272941 : Rat) / 1099511627776), ((14079136471 : Rat) / 549755813888)⟩, ⟨((-79540525491 : Rat) / 68719476736), ((-636324203927 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS005G032082P05AtU_exact : edge q11EdgeS005G032082P05U q11EdgeS005G032082Y = q11EdgeS005G032082P05 := by
  refine q11Edge082_exact q11EdgeS005G032082P05U q11EdgeS005G032082Y q11EdgeS005G032082P05LogArgument q11EdgeS005G032082P05AtanArgument q11EdgeS005G032082P05LogValue q11EdgeS005G032082P05AtanValue q11EdgeS005G032082P05
    q11EdgeS005G032082P05LogArgument_exact q11EdgeS005G032082P05AtanArgument_exact q11EdgeS005G032082P05LogValue_exact q11EdgeS005G032082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G032082P05U = N3.frac (-2804309621683359875347) (2984753825286148922500) := by simp only [q11EdgeS005G032082P05U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G032082Y = N3.frac (2148396174000000) (5213543799626461) := by simp only [q11EdgeS005G032082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (2984753825286148922500 : Int) := by decide +kernel
  have hInt17 : 0 < (1 : Int) := by decide +kernel
  have hInt18 : (-2804309621683359875347 : Int) * 1 < (0 : Int) * 2984753825286148922500 := by decide +kernel
  have hBridge19 : q11EdgeS005G032082P05U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (5213543799626461 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 5213543799626461 ≤ (2148396174000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G032082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G032082P05LogValue.lo = N3.frac (28158272941) (549755813888) := by simp only [q11EdgeS005G032082P05LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G032082P05LogValue.hi = N3.frac (14079136471) (274877906944) := by simp only [q11EdgeS005G032082P05LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (28158272941 : Int) * (1099511627776 : Int) = (28158272941 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082P05LogValue.lo) = N3.frac (28158272941) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (14079136471 : Int) * (549755813888 : Int) = (14079136471 : Int) * 2 * 274877906944 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082P05LogValue.hi) = N3.frac (14079136471) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G032082P05AtanValue.lo = N3.frac (-79540525491) (68719476736) := by simp only [q11EdgeS005G032082P05AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G032082P05AtanValue.hi = N3.frac (-636324203927) (549755813888) := by simp only [q11EdgeS005G032082P05AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((14079136471 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-535676677417 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082P05LogValue.hi) - (1 : Rat)) = N3.frac (-535676677417) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (2984753825286148922500 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (1640885768475508155382161735680000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-2804309621683359875347 : Int) * (-535676677417 : Int) * (1640885768475508155382161735680000 : Int) = (1502203260591866476462976249938699 : Int) * 2984753825286148922500 * 549755813888 := by decide +kernel
  have hBridge47 : (q11EdgeS005G032082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082P05LogValue.hi) - (1 : Rat))) = N3.frac (1502203260591866476462976249938699) (1640885768475508155382161735680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (5213543799626461 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (2799000014457403376402432 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (2148396174000000 : Int) * (-79540525491 : Int) * (2799000014457403376402432 : Int) = (-1335035630021983370578125 : Int) * 5213543799626461 * 68719476736 := by decide +kernel
  have hBridge52 : (q11EdgeS005G032082Y * q11EdgeS005G032082P05AtanValue.lo) = N3.frac (-1335035630021983370578125) (2799000014457403376402432) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1640885768475508155382161735680000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2799000014457403376402432 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (1640885768475508155382161735680000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((1502203260591866476462976249938699 : Int) * 2799000014457403376402432 + (-1335035630021983370578125 : Int) * 1640885768475508155382161735680000) * (1640885768475508155382161735680000 : Int) = (719551972847778945295256249938699 : Int) * 1640885768475508155382161735680000 * 2799000014457403376402432 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G032082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS005G032082Y * q11EdgeS005G032082P05AtanValue.lo)) = N3.frac (719551972847778945295256249938699) (1640885768475508155382161735680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((28158272941 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-1071353354835 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082P05LogValue.lo) - (1 : Rat)) = N3.frac (-1071353354835) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (2984753825286148922500 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (656354307390203262152864694272000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-2804309621683359875347 : Int) * (-1071353354835 : Int) * (656354307390203262152864694272000 : Int) = (600881304237307452509527171950549 : Int) * 2984753825286148922500 * 1099511627776 := by decide +kernel
  have hBridge67 : (q11EdgeS005G032082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082P05LogValue.lo) - (1 : Rat))) = N3.frac (600881304237307452509527171950549) (656354307390203262152864694272000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (5213543799626461 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (22392000115659227011219456 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (2148396174000000 : Int) * (-636324203927 : Int) * (22392000115659227011219456 : Int) = (-10680285040159082619515625 : Int) * 5213543799626461 * 549755813888 := by decide +kernel
  have hBridge72 : (q11EdgeS005G032082Y * q11EdgeS005G032082P05AtanValue.hi) = N3.frac (-10680285040159082619515625) (22392000115659227011219456) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (656354307390203262152864694272000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (22392000115659227011219456 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (656354307390203262152864694272000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((600881304237307452509527171950549 : Int) * 22392000115659227011219456 + (-10680285040159082619515625 : Int) * 656354307390203262152864694272000) * (656354307390203262152864694272000 : Int) = (287820789140164422766285171950549 : Int) * 656354307390203262152864694272000 * 22392000115659227011219456 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G032082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS005G032082Y * q11EdgeS005G032082P05AtanValue.hi)) = N3.frac (287820789140164422766285171950549) (656354307390203262152864694272000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1640885768475508155382161735680000 : Nat) := by decide +kernel
  have hInt79 : (482151637935 : Int) * 1640885768475508155382161735680000 ≤ (719551972847778945295256249938699 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (719551972847778945295256249938699 : Int) * 1099511627776 < ((482151637935 : Int)+1) * 1640885768475508155382161735680000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G032082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS005G032082Y * q11EdgeS005G032082P05AtanValue.lo))) = N3.frac (482151637935) 1099511627776 := root129_rdn_cert (482151637935 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (656354307390203262152864694272000 : Nat) := by decide +kernel
  have hInt83 : ((482151637938 : Int)-1) * 656354307390203262152864694272000 < (287820789140164422766285171950549 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (287820789140164422766285171950549 : Int) * 1099511627776 ≤ (482151637938 : Int) * 656354307390203262152864694272000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G032082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS005G032082Y * q11EdgeS005G032082P05AtanValue.hi))) = N3.frac (482151637938) 1099511627776 := root129_rup_cert (482151637938 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G032082P05.g.lo = N3.frac (482151637935) (1099511627776) := by simp only [q11EdgeS005G032082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (482151637935 : Int) * 1099511627776 = (482151637935 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G032082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS005G032082Y * q11EdgeS005G032082P05AtanValue.lo))) = q11EdgeS005G032082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G032082P05.g.hi = N3.frac (241075818969) (549755813888) := by simp only [q11EdgeS005G032082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (482151637938 : Int) * 549755813888 = (241075818969 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G032082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS005G032082Y * q11EdgeS005G032082P05AtanValue.hi))) = q11EdgeS005G032082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G032082P05.l.lo = N3.frac (28158272941) (1099511627776) := by simp only [q11EdgeS005G032082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (28158272941 : Int) * 1099511627776 = (28158272941 : Int) * 1099511627776 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082P05LogValue.lo) = q11EdgeS005G032082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G032082P05.l.hi = N3.frac (14079136471) (549755813888) := by simp only [q11EdgeS005G032082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (14079136471 : Int) * 549755813888 = (14079136471 : Int) * 549755813888 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082P05LogValue.hi) = q11EdgeS005G032082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G032082P05.a.lo = N3.frac (-79540525491) (68719476736) := by simp only [q11EdgeS005G032082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-79540525491 : Int) * 68719476736 = (-79540525491 : Int) * 68719476736 := by decide +kernel
  have hBridge110 : q11EdgeS005G032082P05AtanValue.lo = q11EdgeS005G032082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G032082P05.a.hi = N3.frac (-636324203927) (549755813888) := by simp only [q11EdgeS005G032082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-636324203927 : Int) * 549755813888 = (-636324203927 : Int) * 549755813888 := by decide +kernel
  have hBridge115 : q11EdgeS005G032082P05AtanValue.hi = q11EdgeS005G032082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G032082P05_exact : edge (q11EdgeS005G032082X - pinnedEdge 5) q11EdgeS005G032082Y = q11EdgeS005G032082P05 := by
  rw [q11EdgeS005G032082P05U_exact]
  exact q11EdgeS005G032082P05AtU_exact

end Li2Lean.P0.Q11Data
end
