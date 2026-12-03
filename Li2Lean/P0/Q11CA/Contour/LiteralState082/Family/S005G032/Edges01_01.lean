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

def q11EdgeS005G032082P01U : Rat := ((-1311932709040285414097 : Rat) / 2984753825286148922500)
def q11EdgeS005G032082P01LogArgument : Rat := ((3233961186568091542348775912134966766325409 : Rat) / 8908755397560298806984888330847911006250000)
def q11EdgeS005G032082P01AtanArgument : Rat := ((-1311932709040285414097 : Rat) / 1229956809615000000000)
theorem q11EdgeS005G032082P01U_exact : q11EdgeS005G032082X - pinnedEdge 1 = q11EdgeS005G032082P01U := by
  have hBridge1 : q11EdgeS005G032082X = N3.frac (-385300049115959136319) (5969507650572297845000) := by simp only [q11EdgeS005G032082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5969507650572297845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2984753825286148922500 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((-385300049115959136319 : Int) * 32 - (12 : Int) * 5969507650572297845000) * (2984753825286148922500 : Int) = (-1311932709040285414097 : Int) * 5969507650572297845000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G032082X - pinnedEdge 1) = N3.frac (-1311932709040285414097) (2984753825286148922500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G032082P01U = N3.frac (-1311932709040285414097) (2984753825286148922500) := by simp only [q11EdgeS005G032082P01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (2984753825286148922500 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2984753825286148922500 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-1311932709040285414097 : Int) * 2984753825286148922500 = (-1311932709040285414097 : Int) * 2984753825286148922500 := by decide +kernel
  have hBridge12 : (q11EdgeS005G032082X - pinnedEdge 1) = q11EdgeS005G032082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G032082P01LogArgument_exact : q11EdgeS005G032082P01U ^ 2 + q11EdgeS005G032082Y ^ 2 = q11EdgeS005G032082P01LogArgument := by
  have hBridge1 : q11EdgeS005G032082P01U = N3.frac (-1311932709040285414097) (2984753825286148922500) := by simp only [q11EdgeS005G032082P01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2984753825286148922500 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2984753825286148922500 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (8908755397560298806984888330847911006250000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-1311932709040285414097 : Int) * (-1311932709040285414097 : Int) * (8908755397560298806984888330847911006250000 : Int) = (1721167433049782185900550912134966766325409 : Int) * 2984753825286148922500 * 2984753825286148922500 := by decide +kernel
  have hBridge6 : (q11EdgeS005G032082P01U * q11EdgeS005G032082P01U) = N3.frac (1721167433049782185900550912134966766325409) (8908755397560298806984888330847911006250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082P01U ^ 2) = (q11EdgeS005G032082P01U * q11EdgeS005G032082P01U) := pow_two q11EdgeS005G032082P01U
  have hBridge8 : (q11EdgeS005G032082P01U ^ 2) = N3.frac (1721167433049782185900550912134966766325409) (8908755397560298806984888330847911006250000) := hBridge7.trans hBridge6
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
  have hInt20 : ((1721167433049782185900550912134966766325409 : Int) * 27181038950623516125123131384521 + (4615606120457838276000000000000 : Int) * 8908755397560298806984888330847911006250000) * (8908755397560298806984888330847911006250000 : Int) = (3233961186568091542348775912134966766325409 : Int) * 8908755397560298806984888330847911006250000 * 27181038950623516125123131384521 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G032082P01U ^ 2) + (q11EdgeS005G032082Y ^ 2)) = N3.frac (3233961186568091542348775912134966766325409) (8908755397560298806984888330847911006250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G032082P01LogArgument = N3.frac (3233961186568091542348775912134966766325409) (8908755397560298806984888330847911006250000) := by simp only [q11EdgeS005G032082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (8908755397560298806984888330847911006250000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (8908755397560298806984888330847911006250000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (3233961186568091542348775912134966766325409 : Int) * 8908755397560298806984888330847911006250000 = (3233961186568091542348775912134966766325409 : Int) * 8908755397560298806984888330847911006250000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G032082P01U ^ 2) + (q11EdgeS005G032082Y ^ 2)) = q11EdgeS005G032082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G032082P01AtanArgument_exact : q11EdgeS005G032082P01U / q11EdgeS005G032082Y = q11EdgeS005G032082P01AtanArgument := by
  have hBridge1 : q11EdgeS005G032082P01U = N3.frac (-1311932709040285414097) (2984753825286148922500) := by simp only [q11EdgeS005G032082P01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G032082Y = N3.frac (2148396174000000) (5213543799626461) := by simp only [q11EdgeS005G032082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (2984753825286148922500 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5213543799626461 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1229956809615000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (2148396174000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-1311932709040285414097 : Int) * 5213543799626461 * (1229956809615000000000 : Int) = (-1311932709040285414097 : Int) * 2984753825286148922500 * (2148396174000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G032082P01U / q11EdgeS005G032082Y) = N3.frac (-1311932709040285414097) (1229956809615000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G032082P01AtanArgument = N3.frac (-1311932709040285414097) (1229956809615000000000) := by simp only [q11EdgeS005G032082P01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1229956809615000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1229956809615000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-1311932709040285414097 : Int) * 1229956809615000000000 = (-1311932709040285414097 : Int) * 1229956809615000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G032082P01U / q11EdgeS005G032082Y) = q11EdgeS005G032082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G032082P01LogK : Int := -1
def q11EdgeS005G032082P01LogDown : Rat := ((199566480935 : Rat) / 274877906944)
def q11EdgeS005G032082P01LogUp : Rat := ((798265923741 : Rat) / 1099511627776)
def q11EdgeS005G032082P01LogY : Rat := ((-75311426009 : Rat) / 474444387879)
theorem q11EdgeS005G032082P01LogK_exact : logRed q11EdgeS005G032082P01LogArgument = q11EdgeS005G032082P01LogK := by
  have hBridge1 : q11EdgeS005G032082P01LogArgument = N3.frac (3233961186568091542348775912134966766325409) (8908755397560298806984888330847911006250000) := by simp only [q11EdgeS005G032082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (8908755397560298806984888330847911006250000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (3867120769625961103367825534632398933125489 : Int) * 3233961186568091542348775912134966766325409 + (-1403800858217135378669287749322903130927521 : Int) * 8908755397560298806984888330847911006250000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G032082P01LogArgument.num = (3233961186568091542348775912134966766325409 : Int) ∧ q11EdgeS005G032082P01LogArgument.den = (8908755397560298806984888330847911006250000 : Nat) := N3.canonical hInt2 (3867120769625961103367825534632398933125489) (-1403800858217135378669287749322903130927521) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 3233961186568091542348775912134966766325409 := by decide +kernel
  have hInt6 : (3233961186568091542348775912134966766325409 : Nat) < 2 ^ (141 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 3233961186568091542348775912134966766325409 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 142 ≤ 8908755397560298806984888330847911006250000 := by decide +kernel
  have hInt9 : (8908755397560298806984888330847911006250000 : Nat) < 2 ^ (142 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 8908755397560298806984888330847911006250000 = 142 := N3.log2 hInt8 hInt9
  have hInt11 : (-1 : Int) < 0 := by decide +kernel
  have hInt12 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge13 : ((2 : Rat) ^ 1) = 2 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 2) = N3.frac (1) (2) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-1 : Int) = ((1 : Rat) / 2) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 1 = ((1 : Rat) / 2); rw [hBridge13]
  have hBridge16 : pow2z (-1 : Int) = ((1 : Rat) / 2) := hBridge15
  have hBridge17 : pow2z (-1 : Int) = N3.frac (1) (2) := hBridge16.trans hBridge14
  have hInt18 : (8908755397560298806984888330847911006250000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (4454377698780149403492444165423955503125000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (3233961186568091542348775912134966766325409 : Int) * 2 * (4454377698780149403492444165423955503125000 : Int) = (3233961186568091542348775912134966766325409 : Int) * 8908755397560298806984888330847911006250000 * (1 : Int) := by decide +kernel
  have hBridge23 : (q11EdgeS005G032082P01LogArgument / pow2z (-1 : Int)) = N3.frac (3233961186568091542348775912134966766325409) (4454377698780149403492444165423955503125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hBridge24 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge25 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (4 : Int) * 1 * (3 : Int) = (4 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge31 : ((4 : Rat) / (3 : Rat)) = N3.frac (4) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge24 hBridge25).trans (N3.div hInt26 hInt29 hInt27 hInt28 hInt30)
  have hBridge32 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge33 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt34 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (2 : Int) * 1 * (3 : Int) = (2 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge39 : ((2 : Rat) / (3 : Rat)) = N3.frac (2) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge33).trans (N3.div hInt34 hInt37 hInt35 hInt36 hInt38)
  have hInt40 : 0 < (4454377698780149403492444165423955503125000 : Int) := by decide +kernel
  have hInt41 : 0 < (3 : Int) := by decide +kernel
  have hInt42 : (3233961186568091542348775912134966766325409 : Int) * 3 ≤ (4 : Int) * 4454377698780149403492444165423955503125000 := by decide +kernel
  have hBridge43 : (q11EdgeS005G032082P01LogArgument / pow2z (-1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge23, hBridge31] using N3.le hInt40 hInt41 hInt42
  have hInt44 : 0 < (3 : Int) := by decide +kernel
  have hInt45 : 0 < (4454377698780149403492444165423955503125000 : Int) := by decide +kernel
  have hInt46 : (2 : Int) * 4454377698780149403492444165423955503125000 ≤ (3233961186568091542348775912134966766325409 : Int) * 3 := by decide +kernel
  have hBridge47 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G032082P01LogArgument / pow2z (-1 : Int)) := by simpa only [hBridge39, hBridge23] using N3.le hInt44 hInt45 hInt46
  have hInt48 : (141 : Int) - 142 = -1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G032082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G032082P01LogArgument.den : Int) = -1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 3233961186568091542348775912134966766325409 : Int) - (Nat.log2 8908755397560298806984888330847911006250000 : Int)) = -1
    rw [hBridge7, hBridge10]
    exact hInt48
  exact root129_logRed_middle q11EdgeS005G032082P01LogArgument (-1) he hBridge43 hBridge47
theorem q11EdgeS005G032082P01LogDown_exact : rdn (q11EdgeS005G032082P01LogArgument / pow2z q11EdgeS005G032082P01LogK) = q11EdgeS005G032082P01LogDown := by
  have hInt1 : (-1 : Int) < 0 := by decide +kernel
  have hInt2 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge3 : ((2 : Rat) ^ 1) = 2 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 2) = N3.frac (1) (2) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-1 : Int) = ((1 : Rat) / 2) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 1 = ((1 : Rat) / 2); rw [hBridge3]
  have hBridge6 : pow2z (-1 : Int) = ((1 : Rat) / 2) := hBridge5
  have hBridge7 : pow2z (-1 : Int) = N3.frac (1) (2) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS005G032082P01LogK = pow2z (-1 : Int) := by simp only [q11EdgeS005G032082P01LogK]
  have hBridge9 : pow2z q11EdgeS005G032082P01LogK = N3.frac (1) (2) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS005G032082P01LogArgument = N3.frac (3233961186568091542348775912134966766325409) (8908755397560298806984888330847911006250000) := by simp only [q11EdgeS005G032082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (8908755397560298806984888330847911006250000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4454377698780149403492444165423955503125000 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3233961186568091542348775912134966766325409 : Int) * 2 * (4454377698780149403492444165423955503125000 : Int) = (3233961186568091542348775912134966766325409 : Int) * 8908755397560298806984888330847911006250000 * (1 : Int) := by decide +kernel
  have hBridge16 : (q11EdgeS005G032082P01LogArgument / pow2z q11EdgeS005G032082P01LogK) = N3.frac (3233961186568091542348775912134966766325409) (4454377698780149403492444165423955503125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (4454377698780149403492444165423955503125000 : Nat) := by decide +kernel
  have hInt18 : (798265923740 : Int) * 4454377698780149403492444165423955503125000 ≤ (3233961186568091542348775912134966766325409 : Int) * 1099511627776 := by decide +kernel
  have hInt19 : (3233961186568091542348775912134966766325409 : Int) * 1099511627776 < ((798265923740 : Int)+1) * 4454377698780149403492444165423955503125000 := by decide +kernel
  have hBridge20 : (rdn (q11EdgeS005G032082P01LogArgument / pow2z q11EdgeS005G032082P01LogK)) = N3.frac (798265923740) 1099511627776 := root129_rdn_cert (798265923740 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G032082P01LogDown = N3.frac (199566480935) (274877906944) := by simp only [q11EdgeS005G032082P01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (798265923740 : Int) * 274877906944 = (199566480935 : Int) * 1099511627776 := by decide +kernel
  have hBridge25 : (rdn (q11EdgeS005G032082P01LogArgument / pow2z q11EdgeS005G032082P01LogK)) = q11EdgeS005G032082P01LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS005G032082P01LogUp_exact : rup (q11EdgeS005G032082P01LogArgument / pow2z q11EdgeS005G032082P01LogK) = q11EdgeS005G032082P01LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (2 : Int) := by decide +kernel
  have hBridge8 : ((1 : Rat) / (2 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hInt9 : (-1 : Int) < 0 := by decide +kernel
  have hInt10 : (-(-1 : Int)).toNat = 1 := by decide +kernel
  have hInt11 : (2 : Nat) ^ 1 = 2 := by decide +kernel
  have hBridge12 : (2 : Rat) ^ 1 = 2 := by exact_mod_cast hInt11
  have hBridge13 : pow2z (-1 : Int) = ((1 : Rat) / (2 : Rat)) := by rw [root129_pow2z_neg _ hInt9, hInt10, hBridge12]
  have hBridge14 : pow2z (-1 : Int) = N3.frac (1) (2) := hBridge13.trans hBridge8
  have hBridge15 : pow2z q11EdgeS005G032082P01LogK = pow2z (-1 : Int) := by simp only [q11EdgeS005G032082P01LogK]
  have hBridge16 : pow2z q11EdgeS005G032082P01LogK = N3.frac (1) (2) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS005G032082P01LogArgument = N3.frac (3233961186568091542348775912134966766325409) (8908755397560298806984888330847911006250000) := by simp only [q11EdgeS005G032082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt18 : (8908755397560298806984888330847911006250000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (4454377698780149403492444165423955503125000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (3233961186568091542348775912134966766325409 : Int) * 2 * (4454377698780149403492444165423955503125000 : Int) = (3233961186568091542348775912134966766325409 : Int) * 8908755397560298806984888330847911006250000 * (1 : Int) := by decide +kernel
  have hBridge23 : (q11EdgeS005G032082P01LogArgument / pow2z q11EdgeS005G032082P01LogK) = N3.frac (3233961186568091542348775912134966766325409) (4454377698780149403492444165423955503125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (4454377698780149403492444165423955503125000 : Nat) := by decide +kernel
  have hInt25 : ((798265923741 : Int)-1) * 4454377698780149403492444165423955503125000 < (3233961186568091542348775912134966766325409 : Int) * 1099511627776 := by decide +kernel
  have hInt26 : (3233961186568091542348775912134966766325409 : Int) * 1099511627776 ≤ (798265923741 : Int) * 4454377698780149403492444165423955503125000 := by decide +kernel
  have hBridge27 : (rup (q11EdgeS005G032082P01LogArgument / pow2z q11EdgeS005G032082P01LogK)) = N3.frac (798265923741) 1099511627776 := root129_rup_cert (798265923741 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS005G032082P01LogUp = N3.frac (798265923741) (1099511627776) := by simp only [q11EdgeS005G032082P01LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt29 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (798265923741 : Int) * 1099511627776 = (798265923741 : Int) * 1099511627776 := by decide +kernel
  have hBridge32 : (rup (q11EdgeS005G032082P01LogArgument / pow2z q11EdgeS005G032082P01LogK)) = q11EdgeS005G032082P01LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS005G032082P01LogY_exact : logCoordinate q11EdgeS005G032082P01LogDown = q11EdgeS005G032082P01LogY := by
  have hBridge1 : q11EdgeS005G032082P01LogDown = N3.frac (199566480935) (274877906944) := by simp only [q11EdgeS005G032082P01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((199566480935 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-75311426009 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G032082P01LogDown - (1 : Rat)) = N3.frac (-75311426009) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((199566480935 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (474444387879 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G032082P01LogDown + (1 : Rat)) = N3.frac (474444387879) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (474444387879 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (474444387879 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-75311426009 : Int) * 274877906944 * (474444387879 : Int) = (-75311426009 : Int) * 274877906944 * (474444387879 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G032082P01LogDown - (1 : Rat)) / (q11EdgeS005G032082P01LogDown + (1 : Rat))) = N3.frac (-75311426009) (474444387879) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G032082P01LogDown = ((q11EdgeS005G032082P01LogDown - (1 : Rat)) / (q11EdgeS005G032082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G032082P01LogDown = N3.frac (-75311426009) (474444387879) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G032082P01LogY = N3.frac (-75311426009) (474444387879) := by simp only [q11EdgeS005G032082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (474444387879 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (474444387879 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-75311426009 : Int) * 474444387879 = (-75311426009 : Int) * 474444387879 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G032082P01LogDown = q11EdgeS005G032082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G032082P01LogH0 : Rat := ((10685200739280486340440520409697995961997330476260567709051038727612048511883797631370611215537449672488680119318568732 : Rat) / 10594844155301127761249744926582888810296782365853819206455751356036386916468710067083213635991019027042343584318368685)
def q11EdgeS005G032082P01LogH1 : Rat := ((15930817471074206508307914974197603524700959644298706846652717296908072073078321169476801717087 : Rat) / 47067804968617839825427171410957814264496068455900532607798172502496406990599307406958264316285)
def q11EdgeS005G032082P01LogH2 : Rat := ((42587659037354754572077655157373453020928867399306847569847040837214432 : Rat) / 209099655652356360559324680806395138342178597205175251505218317309559885)
def q11EdgeS005G032082P01LogH3 : Rat := ((27071703274671397587040213673142357035410023611 : Rat) / 185785872203243024754878917604644535677678851897)
def q11EdgeS005G032082P01LogH4 : Rat := ((93596983225046324382140 : Rat) / 825357416362889674435017)
def q11EdgeS005G032082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G032082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G032082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G032082P01LogP1 : Rat := ((5671810887509081668081 : Rat) / 225097477189879002118641)
def q11EdgeS005G032082P01LogP2 : Rat := ((32169438743666556664047036540470133454222561 : Rat) / 50668874237248097660421522983084873366639686881)
def q11EdgeS005G032082P01LogP3 : Rat := ((182458972911384449921799702970911891106269732603657910806903775441 : Rat) / 11405435762855801485054073498530643909573378029373195536648271853248721)
def q11EdgeS005G032082P01LogP4 : Rat := ((1034872789082514927595043442705058711088301300286063818449663788783537116859360921398721 : Rat) / 2567334816470063990477845713324971687154331006685483596788991227408894926759962222197723508161)
def q11EdgeS005G032082P01LogP5 : Rat := ((5869602752305097673391347710463180381004767172836625256693945189886109490699060055133757921420813014379924401 : Rat) / 577900590289152423340895177813612116925279038137481047624859164874712013625566003659084380144964674202309650053729201)
def q11EdgeS005G032082P01LogP6 : Rat := ((33291276795877324489655723947217289718382922535289281802416587573145766527980960971310951267583347073562297582740479440939754744481 : Rat) / 130083964940630098370349272949656478583957664573597810452869510974216312956929218485166244569206508992898827407415813945533443256161888135841)
theorem q11EdgeS005G032082P01LogH6_exact : hsum (q11EdgeS005G032082P01LogY ^ 2) 6 0 = q11EdgeS005G032082P01LogH6 := by
  have hBridge1 : q11EdgeS005G032082P01LogY = N3.frac (-75311426009) (474444387879) := by simp only [q11EdgeS005G032082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (474444387879 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (474444387879 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (225097477189879002118641 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-75311426009 : Int) * (-75311426009 : Int) * (225097477189879002118641 : Int) = (5671810887509081668081 : Int) * 474444387879 * 474444387879 := by decide +kernel
  have hBridge6 : (q11EdgeS005G032082P01LogY * q11EdgeS005G032082P01LogY) = N3.frac (5671810887509081668081) (225097477189879002118641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082P01LogY ^ 2) = (q11EdgeS005G032082P01LogY * q11EdgeS005G032082P01LogY) := pow_two q11EdgeS005G032082P01LogY
  have hBridge8 : (q11EdgeS005G032082P01LogY ^ 2) = N3.frac (5671810887509081668081) (225097477189879002118641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G032082P01LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G032082P01LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G032082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G032082P01LogH5_exact : hsum (q11EdgeS005G032082P01LogY ^ 2) 5 1 = q11EdgeS005G032082P01LogH5 := by
  have hBridge1 : q11EdgeS005G032082P01LogY = N3.frac (-75311426009) (474444387879) := by simp only [q11EdgeS005G032082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (474444387879 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (474444387879 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (225097477189879002118641 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-75311426009 : Int) * (-75311426009 : Int) * (225097477189879002118641 : Int) = (5671810887509081668081 : Int) * 474444387879 * 474444387879 := by decide +kernel
  have hBridge6 : (q11EdgeS005G032082P01LogY * q11EdgeS005G032082P01LogY) = N3.frac (5671810887509081668081) (225097477189879002118641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082P01LogY ^ 2) = (q11EdgeS005G032082P01LogY * q11EdgeS005G032082P01LogY) := pow_two q11EdgeS005G032082P01LogY
  have hBridge8 : (q11EdgeS005G032082P01LogY ^ 2) = N3.frac (5671810887509081668081) (225097477189879002118641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G032082P01LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G032082P01LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G032082P01LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G032082P01LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (225097477189879002118641 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (5671810887509081668081 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 225097477189879002118641 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G032082P01LogY ^ 2) * q11EdgeS005G032082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G032082P01LogY ^ 2) * q11EdgeS005G032082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G032082P01LogY ^ 2) * q11EdgeS005G032082P01LogH6)) = q11EdgeS005G032082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G032082P01LogY ^ 2) 5 0 q11EdgeS005G032082P01LogH6 q11EdgeS005G032082P01LogH5 q11EdgeS005G032082P01LogH6_exact hBridge32
theorem q11EdgeS005G032082P01LogH4_exact : hsum (q11EdgeS005G032082P01LogY ^ 2) 4 2 = q11EdgeS005G032082P01LogH4 := by
  have hBridge1 : q11EdgeS005G032082P01LogY = N3.frac (-75311426009) (474444387879) := by simp only [q11EdgeS005G032082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (474444387879 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (474444387879 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (225097477189879002118641 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-75311426009 : Int) * (-75311426009 : Int) * (225097477189879002118641 : Int) = (5671810887509081668081 : Int) * 474444387879 * 474444387879 := by decide +kernel
  have hBridge6 : (q11EdgeS005G032082P01LogY * q11EdgeS005G032082P01LogY) = N3.frac (5671810887509081668081) (225097477189879002118641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082P01LogY ^ 2) = (q11EdgeS005G032082P01LogY * q11EdgeS005G032082P01LogY) := pow_two q11EdgeS005G032082P01LogY
  have hBridge8 : (q11EdgeS005G032082P01LogY ^ 2) = N3.frac (5671810887509081668081) (225097477189879002118641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G032082P01LogH4 = N3.frac (93596983225046324382140) (825357416362889674435017) := by simp only [q11EdgeS005G032082P01LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G032082P01LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G032082P01LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (225097477189879002118641 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2476072249088669023305051 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (5671810887509081668081 : Int) * (1 : Int) * (2476072249088669023305051 : Int) = (5671810887509081668081 : Int) * 225097477189879002118641 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G032082P01LogY ^ 2) * q11EdgeS005G032082P01LogH5) = N3.frac (5671810887509081668081) (2476072249088669023305051) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2476072249088669023305051 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (825357416362889674435017 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 2476072249088669023305051 + (5671810887509081668081 : Int) * 9) * (825357416362889674435017 : Int) = (93596983225046324382140 : Int) * 9 * 2476072249088669023305051 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G032082P01LogY ^ 2) * q11EdgeS005G032082P01LogH5)) = N3.frac (93596983225046324382140) (825357416362889674435017) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (825357416362889674435017 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (825357416362889674435017 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (93596983225046324382140 : Int) * 825357416362889674435017 = (93596983225046324382140 : Int) * 825357416362889674435017 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G032082P01LogY ^ 2) * q11EdgeS005G032082P01LogH5)) = q11EdgeS005G032082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G032082P01LogY ^ 2) 4 1 q11EdgeS005G032082P01LogH5 q11EdgeS005G032082P01LogH4 q11EdgeS005G032082P01LogH5_exact hBridge32
theorem q11EdgeS005G032082P01LogH3_exact : hsum (q11EdgeS005G032082P01LogY ^ 2) 3 3 = q11EdgeS005G032082P01LogH3 := by
  have hBridge1 : q11EdgeS005G032082P01LogY = N3.frac (-75311426009) (474444387879) := by simp only [q11EdgeS005G032082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (474444387879 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (474444387879 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (225097477189879002118641 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-75311426009 : Int) * (-75311426009 : Int) * (225097477189879002118641 : Int) = (5671810887509081668081 : Int) * 474444387879 * 474444387879 := by decide +kernel
  have hBridge6 : (q11EdgeS005G032082P01LogY * q11EdgeS005G032082P01LogY) = N3.frac (5671810887509081668081) (225097477189879002118641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082P01LogY ^ 2) = (q11EdgeS005G032082P01LogY * q11EdgeS005G032082P01LogY) := pow_two q11EdgeS005G032082P01LogY
  have hBridge8 : (q11EdgeS005G032082P01LogY ^ 2) = N3.frac (5671810887509081668081) (225097477189879002118641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G032082P01LogH3 = N3.frac (27071703274671397587040213673142357035410023611) (185785872203243024754878917604644535677678851897) := by simp only [q11EdgeS005G032082P01LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G032082P01LogH4 = N3.frac (93596983225046324382140) (825357416362889674435017) := by simp only [q11EdgeS005G032082P01LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (225097477189879002118641 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (825357416362889674435017 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (185785872203243024754878917604644535677678851897 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (5671810887509081668081 : Int) * (93596983225046324382140 : Int) * (185785872203243024754878917604644535677678851897 : Int) = (530864388493822622057511158193137652884473340 : Int) * 225097477189879002118641 * 825357416362889674435017 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G032082P01LogY ^ 2) * q11EdgeS005G032082P01LogH4) = N3.frac (530864388493822622057511158193137652884473340) (185785872203243024754878917604644535677678851897) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (185785872203243024754878917604644535677678851897 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (185785872203243024754878917604644535677678851897 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 185785872203243024754878917604644535677678851897 + (530864388493822622057511158193137652884473340 : Int) * 7) * (185785872203243024754878917604644535677678851897 : Int) = (27071703274671397587040213673142357035410023611 : Int) * 7 * 185785872203243024754878917604644535677678851897 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G032082P01LogY ^ 2) * q11EdgeS005G032082P01LogH4)) = N3.frac (27071703274671397587040213673142357035410023611) (185785872203243024754878917604644535677678851897) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (185785872203243024754878917604644535677678851897 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (185785872203243024754878917604644535677678851897 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (27071703274671397587040213673142357035410023611 : Int) * 185785872203243024754878917604644535677678851897 = (27071703274671397587040213673142357035410023611 : Int) * 185785872203243024754878917604644535677678851897 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G032082P01LogY ^ 2) * q11EdgeS005G032082P01LogH4)) = q11EdgeS005G032082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G032082P01LogY ^ 2) 3 2 q11EdgeS005G032082P01LogH4 q11EdgeS005G032082P01LogH3 q11EdgeS005G032082P01LogH4_exact hBridge32
theorem q11EdgeS005G032082P01LogH2_exact : hsum (q11EdgeS005G032082P01LogY ^ 2) 2 4 = q11EdgeS005G032082P01LogH2 := by
  have hBridge1 : q11EdgeS005G032082P01LogY = N3.frac (-75311426009) (474444387879) := by simp only [q11EdgeS005G032082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (474444387879 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (474444387879 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (225097477189879002118641 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-75311426009 : Int) * (-75311426009 : Int) * (225097477189879002118641 : Int) = (5671810887509081668081 : Int) * 474444387879 * 474444387879 := by decide +kernel
  have hBridge6 : (q11EdgeS005G032082P01LogY * q11EdgeS005G032082P01LogY) = N3.frac (5671810887509081668081) (225097477189879002118641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082P01LogY ^ 2) = (q11EdgeS005G032082P01LogY * q11EdgeS005G032082P01LogY) := pow_two q11EdgeS005G032082P01LogY
  have hBridge8 : (q11EdgeS005G032082P01LogY ^ 2) = N3.frac (5671810887509081668081) (225097477189879002118641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G032082P01LogH2 = N3.frac (42587659037354754572077655157373453020928867399306847569847040837214432) (209099655652356360559324680806395138342178597205175251505218317309559885) := by simp only [q11EdgeS005G032082P01LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G032082P01LogH3 = N3.frac (27071703274671397587040213673142357035410023611) (185785872203243024754878917604644535677678851897) := by simp only [q11EdgeS005G032082P01LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (225097477189879002118641 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (185785872203243024754878917604644535677678851897 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (41819931130471272111864936161279027668435719441035050301043663461911977 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (5671810887509081668081 : Int) * (27071703274671397587040213673142357035410023611 : Int) * (41819931130471272111864936161279027668435719441035050301043663461911977 : Int) = (153545581376696492042543799218885070498629591654359453760675475060491 : Int) * 225097477189879002118641 * 185785872203243024754878917604644535677678851897 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G032082P01LogY ^ 2) * q11EdgeS005G032082P01LogH3) = N3.frac (153545581376696492042543799218885070498629591654359453760675475060491) (41819931130471272111864936161279027668435719441035050301043663461911977) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (41819931130471272111864936161279027668435719441035050301043663461911977 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (209099655652356360559324680806395138342178597205175251505218317309559885 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 41819931130471272111864936161279027668435719441035050301043663461911977 + (153545581376696492042543799218885070498629591654359453760675475060491 : Int) * 5) * (209099655652356360559324680806395138342178597205175251505218317309559885 : Int) = (42587659037354754572077655157373453020928867399306847569847040837214432 : Int) * 5 * 41819931130471272111864936161279027668435719441035050301043663461911977 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G032082P01LogY ^ 2) * q11EdgeS005G032082P01LogH3)) = N3.frac (42587659037354754572077655157373453020928867399306847569847040837214432) (209099655652356360559324680806395138342178597205175251505218317309559885) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (209099655652356360559324680806395138342178597205175251505218317309559885 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (209099655652356360559324680806395138342178597205175251505218317309559885 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (42587659037354754572077655157373453020928867399306847569847040837214432 : Int) * 209099655652356360559324680806395138342178597205175251505218317309559885 = (42587659037354754572077655157373453020928867399306847569847040837214432 : Int) * 209099655652356360559324680806395138342178597205175251505218317309559885 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G032082P01LogY ^ 2) * q11EdgeS005G032082P01LogH3)) = q11EdgeS005G032082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G032082P01LogY ^ 2) 2 3 q11EdgeS005G032082P01LogH3 q11EdgeS005G032082P01LogH2 q11EdgeS005G032082P01LogH3_exact hBridge32
theorem q11EdgeS005G032082P01LogH1_exact : hsum (q11EdgeS005G032082P01LogY ^ 2) 1 5 = q11EdgeS005G032082P01LogH1 := by
  have hBridge1 : q11EdgeS005G032082P01LogY = N3.frac (-75311426009) (474444387879) := by simp only [q11EdgeS005G032082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (474444387879 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (474444387879 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (225097477189879002118641 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-75311426009 : Int) * (-75311426009 : Int) * (225097477189879002118641 : Int) = (5671810887509081668081 : Int) * 474444387879 * 474444387879 := by decide +kernel
  have hBridge6 : (q11EdgeS005G032082P01LogY * q11EdgeS005G032082P01LogY) = N3.frac (5671810887509081668081) (225097477189879002118641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082P01LogY ^ 2) = (q11EdgeS005G032082P01LogY * q11EdgeS005G032082P01LogY) := pow_two q11EdgeS005G032082P01LogY
  have hBridge8 : (q11EdgeS005G032082P01LogY ^ 2) = N3.frac (5671810887509081668081) (225097477189879002118641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G032082P01LogH1 = N3.frac (15930817471074206508307914974197603524700959644298706846652717296908072073078321169476801717087) (47067804968617839825427171410957814264496068455900532607798172502496406990599307406958264316285) := by simp only [q11EdgeS005G032082P01LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G032082P01LogH2 = N3.frac (42587659037354754572077655157373453020928867399306847569847040837214432) (209099655652356360559324680806395138342178597205175251505218317309559885) := by simp only [q11EdgeS005G032082P01LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (225097477189879002118641 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (209099655652356360559324680806395138342178597205175251505218317309559885 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (47067804968617839825427171410957814264496068455900532607798172502496406990599307406958264316285 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (5671810887509081668081 : Int) * (42587659037354754572077655157373453020928867399306847569847040837214432 : Int) * (47067804968617839825427171410957814264496068455900532607798172502496406990599307406958264316285 : Int) = (241549148201593233165524503878332103202270158998529310719993129409269742878552033824046944992 : Int) * 225097477189879002118641 * 209099655652356360559324680806395138342178597205175251505218317309559885 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G032082P01LogY ^ 2) * q11EdgeS005G032082P01LogH2) = N3.frac (241549148201593233165524503878332103202270158998529310719993129409269742878552033824046944992) (47067804968617839825427171410957814264496068455900532607798172502496406990599307406958264316285) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (47067804968617839825427171410957814264496068455900532607798172502496406990599307406958264316285 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (47067804968617839825427171410957814264496068455900532607798172502496406990599307406958264316285 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 47067804968617839825427171410957814264496068455900532607798172502496406990599307406958264316285 + (241549148201593233165524503878332103202270158998529310719993129409269742878552033824046944992 : Int) * 3) * (47067804968617839825427171410957814264496068455900532607798172502496406990599307406958264316285 : Int) = (15930817471074206508307914974197603524700959644298706846652717296908072073078321169476801717087 : Int) * 3 * 47067804968617839825427171410957814264496068455900532607798172502496406990599307406958264316285 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G032082P01LogY ^ 2) * q11EdgeS005G032082P01LogH2)) = N3.frac (15930817471074206508307914974197603524700959644298706846652717296908072073078321169476801717087) (47067804968617839825427171410957814264496068455900532607798172502496406990599307406958264316285) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (47067804968617839825427171410957814264496068455900532607798172502496406990599307406958264316285 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (47067804968617839825427171410957814264496068455900532607798172502496406990599307406958264316285 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (15930817471074206508307914974197603524700959644298706846652717296908072073078321169476801717087 : Int) * 47067804968617839825427171410957814264496068455900532607798172502496406990599307406958264316285 = (15930817471074206508307914974197603524700959644298706846652717296908072073078321169476801717087 : Int) * 47067804968617839825427171410957814264496068455900532607798172502496406990599307406958264316285 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G032082P01LogY ^ 2) * q11EdgeS005G032082P01LogH2)) = q11EdgeS005G032082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G032082P01LogY ^ 2) 1 4 q11EdgeS005G032082P01LogH2 q11EdgeS005G032082P01LogH1 q11EdgeS005G032082P01LogH2_exact hBridge32
theorem q11EdgeS005G032082P01LogH0_exact : hsum (q11EdgeS005G032082P01LogY ^ 2) 0 6 = q11EdgeS005G032082P01LogH0 := by
  have hBridge1 : q11EdgeS005G032082P01LogY = N3.frac (-75311426009) (474444387879) := by simp only [q11EdgeS005G032082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (474444387879 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (474444387879 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (225097477189879002118641 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-75311426009 : Int) * (-75311426009 : Int) * (225097477189879002118641 : Int) = (5671810887509081668081 : Int) * 474444387879 * 474444387879 := by decide +kernel
  have hBridge6 : (q11EdgeS005G032082P01LogY * q11EdgeS005G032082P01LogY) = N3.frac (5671810887509081668081) (225097477189879002118641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082P01LogY ^ 2) = (q11EdgeS005G032082P01LogY * q11EdgeS005G032082P01LogY) := pow_two q11EdgeS005G032082P01LogY
  have hBridge8 : (q11EdgeS005G032082P01LogY ^ 2) = N3.frac (5671810887509081668081) (225097477189879002118641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G032082P01LogH0 = N3.frac (10685200739280486340440520409697995961997330476260567709051038727612048511883797631370611215537449672488680119318568732) (10594844155301127761249744926582888810296782365853819206455751356036386916468710067083213635991019027042343584318368685) := by simp only [q11EdgeS005G032082P01LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G032082P01LogH1 = N3.frac (15930817471074206508307914974197603524700959644298706846652717296908072073078321169476801717087) (47067804968617839825427171410957814264496068455900532607798172502496406990599307406958264316285) := by simp only [q11EdgeS005G032082P01LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (225097477189879002118641 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (47067804968617839825427171410957814264496068455900532607798172502496406990599307406958264316285 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (10594844155301127761249744926582888810296782365853819206455751356036386916468710067083213635991019027042343584318368685 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (5671810887509081668081 : Int) * (15930817471074206508307914974197603524700959644298706846652717296908072073078321169476801717087 : Int) * (10594844155301127761249744926582888810296782365853819206455751356036386916468710067083213635991019027042343584318368685 : Int) = (90356583979358579190775483115107151700548110406748502595287371575661595415087564287397579546430645446336535000200047 : Int) * 225097477189879002118641 * 47067804968617839825427171410957814264496068455900532607798172502496406990599307406958264316285 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G032082P01LogY ^ 2) * q11EdgeS005G032082P01LogH1) = N3.frac (90356583979358579190775483115107151700548110406748502595287371575661595415087564287397579546430645446336535000200047) (10594844155301127761249744926582888810296782365853819206455751356036386916468710067083213635991019027042343584318368685) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (10594844155301127761249744926582888810296782365853819206455751356036386916468710067083213635991019027042343584318368685 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (10594844155301127761249744926582888810296782365853819206455751356036386916468710067083213635991019027042343584318368685 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 10594844155301127761249744926582888810296782365853819206455751356036386916468710067083213635991019027042343584318368685 + (90356583979358579190775483115107151700548110406748502595287371575661595415087564287397579546430645446336535000200047 : Int) * 1) * (10594844155301127761249744926582888810296782365853819206455751356036386916468710067083213635991019027042343584318368685 : Int) = (10685200739280486340440520409697995961997330476260567709051038727612048511883797631370611215537449672488680119318568732 : Int) * 1 * 10594844155301127761249744926582888810296782365853819206455751356036386916468710067083213635991019027042343584318368685 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G032082P01LogY ^ 2) * q11EdgeS005G032082P01LogH1)) = N3.frac (10685200739280486340440520409697995961997330476260567709051038727612048511883797631370611215537449672488680119318568732) (10594844155301127761249744926582888810296782365853819206455751356036386916468710067083213635991019027042343584318368685) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10594844155301127761249744926582888810296782365853819206455751356036386916468710067083213635991019027042343584318368685 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (10594844155301127761249744926582888810296782365853819206455751356036386916468710067083213635991019027042343584318368685 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (10685200739280486340440520409697995961997330476260567709051038727612048511883797631370611215537449672488680119318568732 : Int) * 10594844155301127761249744926582888810296782365853819206455751356036386916468710067083213635991019027042343584318368685 = (10685200739280486340440520409697995961997330476260567709051038727612048511883797631370611215537449672488680119318568732 : Int) * 10594844155301127761249744926582888810296782365853819206455751356036386916468710067083213635991019027042343584318368685 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G032082P01LogY ^ 2) * q11EdgeS005G032082P01LogH1)) = q11EdgeS005G032082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G032082P01LogY ^ 2) 0 5 q11EdgeS005G032082P01LogH1 q11EdgeS005G032082P01LogH0 q11EdgeS005G032082P01LogH1_exact hBridge32
theorem q11EdgeS005G032082P01LogP0_exact : (q11EdgeS005G032082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G032082P01LogP0 := by
  have hBridge1 : q11EdgeS005G032082P01LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G032082P01LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G032082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G032082P01LogP1_exact : (q11EdgeS005G032082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G032082P01LogP1 := by
  have hBridge1 : q11EdgeS005G032082P01LogP1 = N3.frac (5671810887509081668081) (225097477189879002118641) := by simp only [q11EdgeS005G032082P01LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G032082P01LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G032082P01LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G032082P01LogY = N3.frac (-75311426009) (474444387879) := by simp only [q11EdgeS005G032082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (474444387879 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (474444387879 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (225097477189879002118641 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-75311426009 : Int) * (-75311426009 : Int) * (225097477189879002118641 : Int) = (5671810887509081668081 : Int) * 474444387879 * 474444387879 := by decide +kernel
  have hBridge8 : (q11EdgeS005G032082P01LogY * q11EdgeS005G032082P01LogY) = N3.frac (5671810887509081668081) (225097477189879002118641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G032082P01LogY ^ 2) = (q11EdgeS005G032082P01LogY * q11EdgeS005G032082P01LogY) := pow_two q11EdgeS005G032082P01LogY
  have hBridge10 : (q11EdgeS005G032082P01LogY ^ 2) = N3.frac (5671810887509081668081) (225097477189879002118641) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (225097477189879002118641 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (225097477189879002118641 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (5671810887509081668081 : Int) * (225097477189879002118641 : Int) = (5671810887509081668081 : Int) * 1 * 225097477189879002118641 := by decide +kernel
  have hBridge15 : (q11EdgeS005G032082P01LogP0 * (q11EdgeS005G032082P01LogY ^ 2)) = N3.frac (5671810887509081668081) (225097477189879002118641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (225097477189879002118641 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (225097477189879002118641 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (5671810887509081668081 : Int) * 225097477189879002118641 = (5671810887509081668081 : Int) * 225097477189879002118641 := by decide +kernel
  have hBridge19 : (q11EdgeS005G032082P01LogP0 * (q11EdgeS005G032082P01LogY ^ 2)) = q11EdgeS005G032082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G032082P01LogY ^ 2) 0 q11EdgeS005G032082P01LogP0 q11EdgeS005G032082P01LogP1 q11EdgeS005G032082P01LogP0_exact hBridge19
theorem q11EdgeS005G032082P01LogP2_exact : (q11EdgeS005G032082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G032082P01LogP2 := by
  have hBridge1 : q11EdgeS005G032082P01LogP2 = N3.frac (32169438743666556664047036540470133454222561) (50668874237248097660421522983084873366639686881) := by simp only [q11EdgeS005G032082P01LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G032082P01LogP1 = N3.frac (5671810887509081668081) (225097477189879002118641) := by simp only [q11EdgeS005G032082P01LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G032082P01LogY = N3.frac (-75311426009) (474444387879) := by simp only [q11EdgeS005G032082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (474444387879 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (474444387879 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (225097477189879002118641 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-75311426009 : Int) * (-75311426009 : Int) * (225097477189879002118641 : Int) = (5671810887509081668081 : Int) * 474444387879 * 474444387879 := by decide +kernel
  have hBridge8 : (q11EdgeS005G032082P01LogY * q11EdgeS005G032082P01LogY) = N3.frac (5671810887509081668081) (225097477189879002118641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G032082P01LogY ^ 2) = (q11EdgeS005G032082P01LogY * q11EdgeS005G032082P01LogY) := pow_two q11EdgeS005G032082P01LogY
  have hBridge10 : (q11EdgeS005G032082P01LogY ^ 2) = N3.frac (5671810887509081668081) (225097477189879002118641) := hBridge9.trans hBridge8
  have hInt11 : (225097477189879002118641 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (225097477189879002118641 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (50668874237248097660421522983084873366639686881 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5671810887509081668081 : Int) * (5671810887509081668081 : Int) * (50668874237248097660421522983084873366639686881 : Int) = (32169438743666556664047036540470133454222561 : Int) * 225097477189879002118641 * 225097477189879002118641 := by decide +kernel
  have hBridge15 : (q11EdgeS005G032082P01LogP1 * (q11EdgeS005G032082P01LogY ^ 2)) = N3.frac (32169438743666556664047036540470133454222561) (50668874237248097660421522983084873366639686881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (50668874237248097660421522983084873366639686881 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (50668874237248097660421522983084873366639686881 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (32169438743666556664047036540470133454222561 : Int) * 50668874237248097660421522983084873366639686881 = (32169438743666556664047036540470133454222561 : Int) * 50668874237248097660421522983084873366639686881 := by decide +kernel
  have hBridge19 : (q11EdgeS005G032082P01LogP1 * (q11EdgeS005G032082P01LogY ^ 2)) = q11EdgeS005G032082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G032082P01LogY ^ 2) 1 q11EdgeS005G032082P01LogP1 q11EdgeS005G032082P01LogP2 q11EdgeS005G032082P01LogP1_exact hBridge19
theorem q11EdgeS005G032082P01LogP3_exact : (q11EdgeS005G032082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G032082P01LogP3 := by
  have hBridge1 : q11EdgeS005G032082P01LogP3 = N3.frac (182458972911384449921799702970911891106269732603657910806903775441) (11405435762855801485054073498530643909573378029373195536648271853248721) := by simp only [q11EdgeS005G032082P01LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G032082P01LogP2 = N3.frac (32169438743666556664047036540470133454222561) (50668874237248097660421522983084873366639686881) := by simp only [q11EdgeS005G032082P01LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G032082P01LogY = N3.frac (-75311426009) (474444387879) := by simp only [q11EdgeS005G032082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (474444387879 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (474444387879 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (225097477189879002118641 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-75311426009 : Int) * (-75311426009 : Int) * (225097477189879002118641 : Int) = (5671810887509081668081 : Int) * 474444387879 * 474444387879 := by decide +kernel
  have hBridge8 : (q11EdgeS005G032082P01LogY * q11EdgeS005G032082P01LogY) = N3.frac (5671810887509081668081) (225097477189879002118641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G032082P01LogY ^ 2) = (q11EdgeS005G032082P01LogY * q11EdgeS005G032082P01LogY) := pow_two q11EdgeS005G032082P01LogY
  have hBridge10 : (q11EdgeS005G032082P01LogY ^ 2) = N3.frac (5671810887509081668081) (225097477189879002118641) := hBridge9.trans hBridge8
  have hInt11 : (50668874237248097660421522983084873366639686881 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (225097477189879002118641 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (11405435762855801485054073498530643909573378029373195536648271853248721 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (32169438743666556664047036540470133454222561 : Int) * (5671810887509081668081 : Int) * (11405435762855801485054073498530643909573378029373195536648271853248721 : Int) = (182458972911384449921799702970911891106269732603657910806903775441 : Int) * 50668874237248097660421522983084873366639686881 * 225097477189879002118641 := by decide +kernel
  have hBridge15 : (q11EdgeS005G032082P01LogP2 * (q11EdgeS005G032082P01LogY ^ 2)) = N3.frac (182458972911384449921799702970911891106269732603657910806903775441) (11405435762855801485054073498530643909573378029373195536648271853248721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11405435762855801485054073498530643909573378029373195536648271853248721 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (11405435762855801485054073498530643909573378029373195536648271853248721 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (182458972911384449921799702970911891106269732603657910806903775441 : Int) * 11405435762855801485054073498530643909573378029373195536648271853248721 = (182458972911384449921799702970911891106269732603657910806903775441 : Int) * 11405435762855801485054073498530643909573378029373195536648271853248721 := by decide +kernel
  have hBridge19 : (q11EdgeS005G032082P01LogP2 * (q11EdgeS005G032082P01LogY ^ 2)) = q11EdgeS005G032082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G032082P01LogY ^ 2) 2 q11EdgeS005G032082P01LogP2 q11EdgeS005G032082P01LogP3 q11EdgeS005G032082P01LogP2_exact hBridge19
theorem q11EdgeS005G032082P01LogP4_exact : (q11EdgeS005G032082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G032082P01LogP4 := by
  have hBridge1 : q11EdgeS005G032082P01LogP4 = N3.frac (1034872789082514927595043442705058711088301300286063818449663788783537116859360921398721) (2567334816470063990477845713324971687154331006685483596788991227408894926759962222197723508161) := by simp only [q11EdgeS005G032082P01LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G032082P01LogP3 = N3.frac (182458972911384449921799702970911891106269732603657910806903775441) (11405435762855801485054073498530643909573378029373195536648271853248721) := by simp only [q11EdgeS005G032082P01LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G032082P01LogY = N3.frac (-75311426009) (474444387879) := by simp only [q11EdgeS005G032082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (474444387879 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (474444387879 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (225097477189879002118641 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-75311426009 : Int) * (-75311426009 : Int) * (225097477189879002118641 : Int) = (5671810887509081668081 : Int) * 474444387879 * 474444387879 := by decide +kernel
  have hBridge8 : (q11EdgeS005G032082P01LogY * q11EdgeS005G032082P01LogY) = N3.frac (5671810887509081668081) (225097477189879002118641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G032082P01LogY ^ 2) = (q11EdgeS005G032082P01LogY * q11EdgeS005G032082P01LogY) := pow_two q11EdgeS005G032082P01LogY
  have hBridge10 : (q11EdgeS005G032082P01LogY ^ 2) = N3.frac (5671810887509081668081) (225097477189879002118641) := hBridge9.trans hBridge8
  have hInt11 : (11405435762855801485054073498530643909573378029373195536648271853248721 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (225097477189879002118641 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2567334816470063990477845713324971687154331006685483596788991227408894926759962222197723508161 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (182458972911384449921799702970911891106269732603657910806903775441 : Int) * (5671810887509081668081 : Int) * (2567334816470063990477845713324971687154331006685483596788991227408894926759962222197723508161 : Int) = (1034872789082514927595043442705058711088301300286063818449663788783537116859360921398721 : Int) * 11405435762855801485054073498530643909573378029373195536648271853248721 * 225097477189879002118641 := by decide +kernel
  have hBridge15 : (q11EdgeS005G032082P01LogP3 * (q11EdgeS005G032082P01LogY ^ 2)) = N3.frac (1034872789082514927595043442705058711088301300286063818449663788783537116859360921398721) (2567334816470063990477845713324971687154331006685483596788991227408894926759962222197723508161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2567334816470063990477845713324971687154331006685483596788991227408894926759962222197723508161 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2567334816470063990477845713324971687154331006685483596788991227408894926759962222197723508161 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1034872789082514927595043442705058711088301300286063818449663788783537116859360921398721 : Int) * 2567334816470063990477845713324971687154331006685483596788991227408894926759962222197723508161 = (1034872789082514927595043442705058711088301300286063818449663788783537116859360921398721 : Int) * 2567334816470063990477845713324971687154331006685483596788991227408894926759962222197723508161 := by decide +kernel
  have hBridge19 : (q11EdgeS005G032082P01LogP3 * (q11EdgeS005G032082P01LogY ^ 2)) = q11EdgeS005G032082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G032082P01LogY ^ 2) 3 q11EdgeS005G032082P01LogP3 q11EdgeS005G032082P01LogP4 q11EdgeS005G032082P01LogP3_exact hBridge19
theorem q11EdgeS005G032082P01LogP5_exact : (q11EdgeS005G032082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G032082P01LogP5 := by
  have hBridge1 : q11EdgeS005G032082P01LogP5 = N3.frac (5869602752305097673391347710463180381004767172836625256693945189886109490699060055133757921420813014379924401) (577900590289152423340895177813612116925279038137481047624859164874712013625566003659084380144964674202309650053729201) := by simp only [q11EdgeS005G032082P01LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G032082P01LogP4 = N3.frac (1034872789082514927595043442705058711088301300286063818449663788783537116859360921398721) (2567334816470063990477845713324971687154331006685483596788991227408894926759962222197723508161) := by simp only [q11EdgeS005G032082P01LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G032082P01LogY = N3.frac (-75311426009) (474444387879) := by simp only [q11EdgeS005G032082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (474444387879 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (474444387879 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (225097477189879002118641 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-75311426009 : Int) * (-75311426009 : Int) * (225097477189879002118641 : Int) = (5671810887509081668081 : Int) * 474444387879 * 474444387879 := by decide +kernel
  have hBridge8 : (q11EdgeS005G032082P01LogY * q11EdgeS005G032082P01LogY) = N3.frac (5671810887509081668081) (225097477189879002118641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G032082P01LogY ^ 2) = (q11EdgeS005G032082P01LogY * q11EdgeS005G032082P01LogY) := pow_two q11EdgeS005G032082P01LogY
  have hBridge10 : (q11EdgeS005G032082P01LogY ^ 2) = N3.frac (5671810887509081668081) (225097477189879002118641) := hBridge9.trans hBridge8
  have hInt11 : (2567334816470063990477845713324971687154331006685483596788991227408894926759962222197723508161 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (225097477189879002118641 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (577900590289152423340895177813612116925279038137481047624859164874712013625566003659084380144964674202309650053729201 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1034872789082514927595043442705058711088301300286063818449663788783537116859360921398721 : Int) * (5671810887509081668081 : Int) * (577900590289152423340895177813612116925279038137481047624859164874712013625566003659084380144964674202309650053729201 : Int) = (5869602752305097673391347710463180381004767172836625256693945189886109490699060055133757921420813014379924401 : Int) * 2567334816470063990477845713324971687154331006685483596788991227408894926759962222197723508161 * 225097477189879002118641 := by decide +kernel
  have hBridge15 : (q11EdgeS005G032082P01LogP4 * (q11EdgeS005G032082P01LogY ^ 2)) = N3.frac (5869602752305097673391347710463180381004767172836625256693945189886109490699060055133757921420813014379924401) (577900590289152423340895177813612116925279038137481047624859164874712013625566003659084380144964674202309650053729201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (577900590289152423340895177813612116925279038137481047624859164874712013625566003659084380144964674202309650053729201 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (577900590289152423340895177813612116925279038137481047624859164874712013625566003659084380144964674202309650053729201 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (5869602752305097673391347710463180381004767172836625256693945189886109490699060055133757921420813014379924401 : Int) * 577900590289152423340895177813612116925279038137481047624859164874712013625566003659084380144964674202309650053729201 = (5869602752305097673391347710463180381004767172836625256693945189886109490699060055133757921420813014379924401 : Int) * 577900590289152423340895177813612116925279038137481047624859164874712013625566003659084380144964674202309650053729201 := by decide +kernel
  have hBridge19 : (q11EdgeS005G032082P01LogP4 * (q11EdgeS005G032082P01LogY ^ 2)) = q11EdgeS005G032082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G032082P01LogY ^ 2) 4 q11EdgeS005G032082P01LogP4 q11EdgeS005G032082P01LogP5 q11EdgeS005G032082P01LogP4_exact hBridge19
theorem q11EdgeS005G032082P01LogP6_exact : (q11EdgeS005G032082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G032082P01LogP6 := by
  have hBridge1 : q11EdgeS005G032082P01LogP6 = N3.frac (33291276795877324489655723947217289718382922535289281802416587573145766527980960971310951267583347073562297582740479440939754744481) (130083964940630098370349272949656478583957664573597810452869510974216312956929218485166244569206508992898827407415813945533443256161888135841) := by simp only [q11EdgeS005G032082P01LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G032082P01LogP5 = N3.frac (5869602752305097673391347710463180381004767172836625256693945189886109490699060055133757921420813014379924401) (577900590289152423340895177813612116925279038137481047624859164874712013625566003659084380144964674202309650053729201) := by simp only [q11EdgeS005G032082P01LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G032082P01LogY = N3.frac (-75311426009) (474444387879) := by simp only [q11EdgeS005G032082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (474444387879 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (474444387879 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (225097477189879002118641 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-75311426009 : Int) * (-75311426009 : Int) * (225097477189879002118641 : Int) = (5671810887509081668081 : Int) * 474444387879 * 474444387879 := by decide +kernel
  have hBridge8 : (q11EdgeS005G032082P01LogY * q11EdgeS005G032082P01LogY) = N3.frac (5671810887509081668081) (225097477189879002118641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G032082P01LogY ^ 2) = (q11EdgeS005G032082P01LogY * q11EdgeS005G032082P01LogY) := pow_two q11EdgeS005G032082P01LogY
  have hBridge10 : (q11EdgeS005G032082P01LogY ^ 2) = N3.frac (5671810887509081668081) (225097477189879002118641) := hBridge9.trans hBridge8
  have hInt11 : (577900590289152423340895177813612116925279038137481047624859164874712013625566003659084380144964674202309650053729201 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (225097477189879002118641 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (130083964940630098370349272949656478583957664573597810452869510974216312956929218485166244569206508992898827407415813945533443256161888135841 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5869602752305097673391347710463180381004767172836625256693945189886109490699060055133757921420813014379924401 : Int) * (5671810887509081668081 : Int) * (130083964940630098370349272949656478583957664573597810452869510974216312956929218485166244569206508992898827407415813945533443256161888135841 : Int) = (33291276795877324489655723947217289718382922535289281802416587573145766527980960971310951267583347073562297582740479440939754744481 : Int) * 577900590289152423340895177813612116925279038137481047624859164874712013625566003659084380144964674202309650053729201 * 225097477189879002118641 := by decide +kernel
  have hBridge15 : (q11EdgeS005G032082P01LogP5 * (q11EdgeS005G032082P01LogY ^ 2)) = N3.frac (33291276795877324489655723947217289718382922535289281802416587573145766527980960971310951267583347073562297582740479440939754744481) (130083964940630098370349272949656478583957664573597810452869510974216312956929218485166244569206508992898827407415813945533443256161888135841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (130083964940630098370349272949656478583957664573597810452869510974216312956929218485166244569206508992898827407415813945533443256161888135841 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (130083964940630098370349272949656478583957664573597810452869510974216312956929218485166244569206508992898827407415813945533443256161888135841 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (33291276795877324489655723947217289718382922535289281802416587573145766527980960971310951267583347073562297582740479440939754744481 : Int) * 130083964940630098370349272949656478583957664573597810452869510974216312956929218485166244569206508992898827407415813945533443256161888135841 = (33291276795877324489655723947217289718382922535289281802416587573145766527980960971310951267583347073562297582740479440939754744481 : Int) * 130083964940630098370349272949656478583957664573597810452869510974216312956929218485166244569206508992898827407415813945533443256161888135841 := by decide +kernel
  have hBridge19 : (q11EdgeS005G032082P01LogP5 * (q11EdgeS005G032082P01LogY ^ 2)) = q11EdgeS005G032082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G032082P01LogY ^ 2) 5 q11EdgeS005G032082P01LogP5 q11EdgeS005G032082P01LogP6 q11EdgeS005G032082P01LogP5_exact hBridge19
def q11EdgeS005G032082P01LogPositive : QI := ⟨((-1114164584363 : Rat) / 1099511627776), ((-1114164584177 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G032082P01LogPositive_exact : logPos q11EdgeS005G032082P01LogArgument q11EdgeS005G032082P01LogK = q11EdgeS005G032082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G032082P01LogArgument q11EdgeS005G032082P01LogK q11EdgeS005G032082P01LogDown q11EdgeS005G032082P01LogUp q11EdgeS005G032082P01LogY q11EdgeS005G032082P01LogH0 q11EdgeS005G032082P01LogP6 q11EdgeS005G032082P01LogPositive
    q11EdgeS005G032082P01LogDown_exact q11EdgeS005G032082P01LogUp_exact q11EdgeS005G032082P01LogY_exact q11EdgeS005G032082P01LogH0_exact q11EdgeS005G032082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G032082P01LogDown = N3.frac (199566480935) (274877906944) := by simp only [q11EdgeS005G032082P01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G032082P01LogUp = N3.frac (798265923741) (1099511627776) := by simp only [q11EdgeS005G032082P01LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G032082P01LogY = N3.frac (-75311426009) (474444387879) := by simp only [q11EdgeS005G032082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G032082P01LogH0 = N3.frac (10685200739280486340440520409697995961997330476260567709051038727612048511883797631370611215537449672488680119318568732) (10594844155301127761249744926582888810296782365853819206455751356036386916468710067083213635991019027042343584318368685) := by simp only [q11EdgeS005G032082P01LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G032082P01LogP6 = N3.frac (33291276795877324489655723947217289718382922535289281802416587573145766527980960971310951267583347073562297582740479440939754744481) (130083964940630098370349272949656478583957664573597810452869510974216312956929218485166244569206508992898827407415813945533443256161888135841) := by simp only [q11EdgeS005G032082P01LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (274877906944 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 274877906944 < (199566480935 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G032082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (474444387879 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-75311426009 : Int) * 1 < (0 : Int) * 474444387879 := by decide +kernel
  have hBridge16 : q11EdgeS005G032082P01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G032082P01LogY) = N3.frac (75311426009) (474444387879) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-75311426009) (474444387879))
  have hInt18 : (474444387879 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (10594844155301127761249744926582888810296782365853819206455751356036386916468710067083213635991019027042343584318368685 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (5026664349935244373604508887737504476756775461890796684601232477213707782234801452034020320483944945826546849675531254210667169115 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-75311426009 : Int) * (10685200739280486340440520409697995961997330476260567709051038727612048511883797631370611215537449672488680119318568732 : Int) * (5026664349935244373604508887737504476756775461890796684601232477213707782234801452034020320483944945826546849675531254210667169115 : Int) = (-804717704867634446925621437300424988927542730018418476024531942739148296759655182520897243816054192178192515696129680559798950588 : Int) * 474444387879 * 10594844155301127761249744926582888810296782365853819206455751356036386916468710067083213635991019027042343584318368685 := by decide +kernel
  have hBridge22 : (q11EdgeS005G032082P01LogY * q11EdgeS005G032082P01LogH0) = N3.frac (-804717704867634446925621437300424988927542730018418476024531942739148296759655182520897243816054192178192515696129680559798950588) (5026664349935244373604508887737504476756775461890796684601232477213707782234801452034020320483944945826546849675531254210667169115) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (5026664349935244373604508887737504476756775461890796684601232477213707782234801452034020320483944945826546849675531254210667169115 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (5026664349935244373604508887737504476756775461890796684601232477213707782234801452034020320483944945826546849675531254210667169115 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-804717704867634446925621437300424988927542730018418476024531942739148296759655182520897243816054192178192515696129680559798950588 : Int) * (5026664349935244373604508887737504476756775461890796684601232477213707782234801452034020320483944945826546849675531254210667169115 : Int) = (-1609435409735268893851242874600849977855085460036836952049063885478296593519310365041794487632108384356385031392259361119597901176 : Int) * 1 * 5026664349935244373604508887737504476756775461890796684601232477213707782234801452034020320483944945826546849675531254210667169115 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G032082P01LogY * q11EdgeS005G032082P01LogH0)) = N3.frac (-1609435409735268893851242874600849977855085460036836952049063885478296593519310365041794487632108384356385031392259361119597901176) (5026664349935244373604508887737504476756775461890796684601232477213707782234801452034020320483944945826546849675531254210667169115) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (474444387879 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (130083964940630098370349272949656478583957664573597810452869510974216312956929218485166244569206508992898827407415813945533443256161888135841 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (61717607119130543597883916248032460765092466877871016725046342913224131552586579555724550546190390211878392927088264392613166331792907611537955645871239 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (75311426009 : Int) * (33291276795877324489655723947217289718382922535289281802416587573145766527980960971310951267583347073562297582740479440939754744481 : Int) * (61717607119130543597883916248032460765092466877871016725046342913224131552586579555724550546190390211878392927088264392613166331792907611537955645871239 : Int) = (2507213529157853719543590739934184336071511917645617437873446992409236271243626970351601478120008003371153654454599172865520024865587532606329 : Int) * 474444387879 * 130083964940630098370349272949656478583957664573597810452869510974216312956929218485166244569206508992898827407415813945533443256161888135841 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G032082P01LogY) * q11EdgeS005G032082P01LogP6) = N3.frac (2507213529157853719543590739934184336071511917645617437873446992409236271243626970351601478120008003371153654454599172865520024865587532606329) (61717607119130543597883916248032460765092466877871016725046342913224131552586579555724550546190390211878392927088264392613166331792907611537955645871239) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (474444387879 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (474444387879 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (225097477189879002118641 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-75311426009 : Int) * (-75311426009 : Int) * (225097477189879002118641 : Int) = (5671810887509081668081 : Int) * 474444387879 * 474444387879 := by decide +kernel
  have hBridge37 : (q11EdgeS005G032082P01LogY * q11EdgeS005G032082P01LogY) = N3.frac (5671810887509081668081) (225097477189879002118641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G032082P01LogY ^ 2) = (q11EdgeS005G032082P01LogY * q11EdgeS005G032082P01LogY) := pow_two q11EdgeS005G032082P01LogY
  have hBridge39 : (q11EdgeS005G032082P01LogY ^ 2) = N3.frac (5671810887509081668081) (225097477189879002118641) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (225097477189879002118641 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (225097477189879002118641 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 225097477189879002118641 - (5671810887509081668081 : Int) * 1) * (225097477189879002118641 : Int) = (219425666302369920450560 : Int) * 1 * 225097477189879002118641 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G032082P01LogY ^ 2)) = N3.frac (219425666302369920450560) (225097477189879002118641) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (61717607119130543597883916248032460765092466877871016725046342913224131552586579555724550546190390211878392927088264392613166331792907611537955645871239 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (225097477189879002118641 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (60162500414340553809409522867024926653785238718187841165816365914660267528910703287715698806046132683102379261171574670722307696566179775950212028170240 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (219425666302369920450560 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (2507213529157853719543590739934184336071511917645617437873446992409236271243626970351601478120008003371153654454599172865520024865587532606329 : Int) * 225097477189879002118641 * (60162500414340553809409522867024926653785238718187841165816365914660267528910703287715698806046132683102379261171574670722307696566179775950212028170240 : Int) = (2507213529157853719543590739934184336071511917645617437873446992409236271243626970351601478120008003371153654454599172865520024865587532606329 : Int) * 61717607119130543597883916248032460765092466877871016725046342913224131552586579555724550546190390211878392927088264392613166331792907611537955645871239 * (219425666302369920450560 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G032082P01LogY) * q11EdgeS005G032082P01LogP6) / ((1 : Rat) - (q11EdgeS005G032082P01LogY ^ 2))) = N3.frac (2507213529157853719543590739934184336071511917645617437873446992409236271243626970351601478120008003371153654454599172865520024865587532606329) (60162500414340553809409522867024926653785238718187841165816365914660267528910703287715698806046132683102379261171574670722307696566179775950212028170240) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (60162500414340553809409522867024926653785238718187841165816365914660267528910703287715698806046132683102379261171574670722307696566179775950212028170240 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (30081250207170276904704761433512463326892619359093920582908182957330133764455351643857849403023066341551189630585787335361153848283089887975106014085120 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (2507213529157853719543590739934184336071511917645617437873446992409236271243626970351601478120008003371153654454599172865520024865587532606329 : Int) * (30081250207170276904704761433512463326892619359093920582908182957330133764455351643857849403023066341551189630585787335361153848283089887975106014085120 : Int) = (2507213529157853719543590739934184336071511917645617437873446992409236271243626970351601478120008003371153654454599172865520024865587532606329 : Int) * 1 * 60162500414340553809409522867024926653785238718187841165816365914660267528910703287715698806046132683102379261171574670722307696566179775950212028170240 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G032082P01LogY) * q11EdgeS005G032082P01LogP6) / ((1 : Rat) - (q11EdgeS005G032082P01LogY ^ 2)))) = N3.frac (2507213529157853719543590739934184336071511917645617437873446992409236271243626970351601478120008003371153654454599172865520024865587532606329) (30081250207170276904704761433512463326892619359093920582908182957330133764455351643857849403023066341551189630585787335361153848283089887975106014085120) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (-1 : Rat) = N3.frac (-1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-1 : Int)
  have hBridge61 : (q11EdgeS005G032082P01LogK : Rat) = (-1 : Rat) := by simp only [q11EdgeS005G032082P01LogK, Int.cast_ofNat, Int.cast_neg, Int.cast_one]
  have hBridge62 : (q11EdgeS005G032082P01LogK : Rat) = N3.frac (-1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (-1 : Int) * 1 < (0 : Int) * 1 := by decide +kernel
  have hBridge66 : (q11EdgeS005G032082P01LogK : Rat) < (0 : Rat) := by simpa only [hBridge62, hBridge1] using N3.lt hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((798265923741 : Int) * 274877906944 - (199566480935 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := by decide +kernel
  have hBridge71 : (q11EdgeS005G032082P01LogUp - q11EdgeS005G032082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (798265923740 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (199566480935 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 274877906944 * (798265923740 : Int) = (1 : Int) * 1099511627776 * (199566480935 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G032082P01LogUp - q11EdgeS005G032082P01LogDown) / q11EdgeS005G032082P01LogDown) = N3.frac (1) (798265923740) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (5026664349935244373604508887737504476756775461890796684601232477213707782234801452034020320483944945826546849675531254210667169115 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (30081250207170276904704761433512463326892619359093920582908182957330133764455351643857849403023066341551189630585787335361153848283089887975106014085120 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (330893752278873045951752375768637096595818812950033126411990012530631471409008868082436343433253729757063085936443660688972692331113988767726166154936320 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-1609435409735268893851242874600849977855085460036836952049063885478296593519310365041794487632108384356385031392259361119597901176 : Int) * 30081250207170276904704761433512463326892619359093920582908182957330133764455351643857849403023066341551189630585787335361153848283089887975106014085120 - (2507213529157853719543590739934184336071511917645617437873446992409236271243626970351601478120008003371153654454599172865520024865587532606329 : Int) * 5026664349935244373604508887737504476756775461890796684601232477213707782234801452034020320483944945826546849675531254210667169115) * (330893752278873045951752375768637096595818812950033126411990012530631471409008868082436343433253729757063085936443660688972692331113988767726166154936320 : Int) = (-105945431173116084081044381167876761118530750058297309365201231476389766562709765284621870671684462012292975883793559592587610852368606905361779740827187 : Int) * 5026664349935244373604508887737504476756775461890796684601232477213707782234801452034020320483944945826546849675531254210667169115 * 30081250207170276904704761433512463326892619359093920582908182957330133764455351643857849403023066341551189630585787335361153848283089887975106014085120 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G032082P01LogY * q11EdgeS005G032082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS005G032082P01LogY) * q11EdgeS005G032082P01LogP6) / ((1 : Rat) - (q11EdgeS005G032082P01LogY ^ 2))))) = N3.frac (-105945431173116084081044381167876761118530750058297309365201231476389766562709765284621870671684462012292975883793559592587610852368606905361779740827187) (330893752278873045951752375768637096595818812950033126411990012530631471409008868082436343433253729757063085936443660688972692331113988767726166154936320) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (-1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G032082P01LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (330893752278873045951752375768637096595818812950033126411990012530631471409008868082436343433253729757063085936443660688972692331113988767726166154936320 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (31556487300765328021216619088042936000425225539210617676924706700385234013462912376636156409573910690027531236309400624177235825644873501560799232000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-105945431173116084081044381167876761118530750058297309365201231476389766562709765284621870671684462012292975883793559592587610852368606905361779740827187 : Int) * 500000000000000000000 + (-346573590279972654709 : Int) * 330893752278873045951752375768637096595818812950033126411990012530631471409008868082436343433253729757063085936443660688972692331113988767726166154936320) * (31556487300765328021216619088042936000425225539210617676924706700385234013462912376636156409573910690027531236309400624177235825644873501560799232000000000000000000000 : Int) = (-31977033865939895054320198710441781369819284885316769747412432784297303228445532345962593147571713034906874763685072503438354445047312903038118836641821377515630438851 : Int) * 330893752278873045951752375768637096595818812950033126411990012530631471409008868082436343433253729757063085936443660688972692331113988767726166154936320 * 500000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G032082P01LogY * q11EdgeS005G032082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS005G032082P01LogY) * q11EdgeS005G032082P01LogP6) / ((1 : Rat) - (q11EdgeS005G032082P01LogY ^ 2))))) + ((q11EdgeS005G032082P01LogK : Rat) * L2.hi)) = N3.frac (-31977033865939895054320198710441781369819284885316769747412432784297303228445532345962593147571713034906874763685072503438354445047312903038118836641821377515630438851) (31556487300765328021216619088042936000425225539210617676924706700385234013462912376636156409573910690027531236309400624177235825644873501560799232000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (5026664349935244373604508887737504476756775461890796684601232477213707782234801452034020320483944945826546849675531254210667169115 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (30081250207170276904704761433512463326892619359093920582908182957330133764455351643857849403023066341551189630585787335361153848283089887975106014085120 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (330893752278873045951752375768637096595818812950033126411990012530631471409008868082436343433253729757063085936443660688972692331113988767726166154936320 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-1609435409735268893851242874600849977855085460036836952049063885478296593519310365041794487632108384356385031392259361119597901176 : Int) * 30081250207170276904704761433512463326892619359093920582908182957330133764455351643857849403023066341551189630585787335361153848283089887975106014085120 + (2507213529157853719543590739934184336071511917645617437873446992409236271243626970351601478120008003371153654454599172865520024865587532606329 : Int) * 5026664349935244373604508887737504476756775461890796684601232477213707782234801452034020320483944945826546849675531254210667169115) * (330893752278873045951752375768637096595818812950033126411990012530631471409008868082436343433253729757063085936443660688972692331113988767726166154936320 : Int) = (-105945431117957386439571599337917764839978694664724047176997647843173932729706567317262077323949229493652799809628179194586429049327166358318854023487949 : Int) * 5026664349935244373604508887737504476756775461890796684601232477213707782234801452034020320483944945826546849675531254210667169115 * 30081250207170276904704761433512463326892619359093920582908182957330133764455351643857849403023066341551189630585787335361153848283089887975106014085120 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G032082P01LogY * q11EdgeS005G032082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS005G032082P01LogY) * q11EdgeS005G032082P01LogP6) / ((1 : Rat) - (q11EdgeS005G032082P01LogY ^ 2))))) = N3.frac (-105945431117957386439571599337917764839978694664724047176997647843173932729706567317262077323949229493652799809628179194586429049327166358318854023487949) (330893752278873045951752375768637096595818812950033126411990012530631471409008868082436343433253729757063085936443660688972692331113988767726166154936320) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (330893752278873045951752375768637096595818812950033126411990012530631471409008868082436343433253729757063085936443660688972692331113988767726166154936320 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (798265923740 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (330893752278873045951752375768637096595818812950033126411990012530631471409008868082436343433253729757063085936443660688972692331113988767726166154936320 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-105945431117957386439571599337917764839978694664724047176997647843173932729706567317262077323949229493652799809628179194586429049327166358318854023487949 : Int) * 798265923740 + (1 : Int) * 330893752278873045951752375768637096595818812950033126411990012530631471409008868082436343433253729757063085936443660688972692331113988767726166154936320) * (330893752278873045951752375768637096595818812950033126411990012530631471409008868082436343433253729757063085936443660688972692331113988767726166154936320 : Int) = (-105945431117542870746945532631311696910807995455245827476097111534365980340120789266812173412982072438499942546868700594753438938320561344833609359237581 : Int) * 330893752278873045951752375768637096595818812950033126411990012530631471409008868082436343433253729757063085936443660688972692331113988767726166154936320 * 798265923740 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G032082P01LogY * q11EdgeS005G032082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS005G032082P01LogY) * q11EdgeS005G032082P01LogP6) / ((1 : Rat) - (q11EdgeS005G032082P01LogY ^ 2))))) + ((q11EdgeS005G032082P01LogUp - q11EdgeS005G032082P01LogDown) / q11EdgeS005G032082P01LogDown)) = N3.frac (-105945431117542870746945532631311696910807995455245827476097111534365980340120789266812173412982072438499942546868700594753438938320561344833609359237581) (330893752278873045951752375768637096595818812950033126411990012530631471409008868082436343433253729757063085936443660688972692331113988767726166154936320) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (-1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G032082P01LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (330893752278873045951752375768637096595818812950033126411990012530631471409008868082436343433253729757063085936443660688972692331113988767726166154936320 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (31556487300765328021216619088042936000425225539210617676924706700385234013462912376636156409573910690027531236309400624177235825644873501560799232000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-105945431117542870746945532631311696910807995455245827476097111534365980340120789266812173412982072438499942546868700594753438938320561344833609359237581 : Int) * 1000000000000000000000 + (-693147180559945309417 : Int) * 330893752278873045951752375768637096595818812950033126411990012530631471409008868082436343433253729757063085936443660688972692331113988767726166154936320) * (31556487300765328021216619088042936000425225539210617676924706700385234013462912376636156409573910690027531236309400624177235825644873501560799232000000000000000000000 : Int) = (-31977033860640020430599100545993621460220504541419892555325265163164088339968114778677024077698723528960193771524455368620159578868372204298385801180326932786042295869 : Int) * 330893752278873045951752375768637096595818812950033126411990012530631471409008868082436343433253729757063085936443660688972692331113988767726166154936320 * 1000000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G032082P01LogY * q11EdgeS005G032082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS005G032082P01LogY) * q11EdgeS005G032082P01LogP6) / ((1 : Rat) - (q11EdgeS005G032082P01LogY ^ 2))))) + ((q11EdgeS005G032082P01LogUp - q11EdgeS005G032082P01LogDown) / q11EdgeS005G032082P01LogDown)) + ((q11EdgeS005G032082P01LogK : Rat) * L2.lo)) = N3.frac (-31977033860640020430599100545993621460220504541419892555325265163164088339968114778677024077698723528960193771524455368620159578868372204298385801180326932786042295869) (31556487300765328021216619088042936000425225539210617676924706700385234013462912376636156409573910690027531236309400624177235825644873501560799232000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (31556487300765328021216619088042936000425225539210617676924706700385234013462912376636156409573910690027531236309400624177235825644873501560799232000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (-1114164584363 : Int) * 31556487300765328021216619088042936000425225539210617676924706700385234013462912376636156409573910690027531236309400624177235825644873501560799232000000000000000000000 ≤ (-31977033865939895054320198710441781369819284885316769747412432784297303228445532345962593147571713034906874763685072503438354445047312903038118836641821377515630438851 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (-31977033865939895054320198710441781369819284885316769747412432784297303228445532345962593147571713034906874763685072503438354445047312903038118836641821377515630438851 : Int) * 1099511627776 < ((-1114164584363 : Int)+1) * 31556487300765328021216619088042936000425225539210617676924706700385234013462912376636156409573910690027531236309400624177235825644873501560799232000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G032082P01LogY * q11EdgeS005G032082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS005G032082P01LogY) * q11EdgeS005G032082P01LogP6) / ((1 : Rat) - (q11EdgeS005G032082P01LogY ^ 2))))) + ((q11EdgeS005G032082P01LogK : Rat) * L2.hi))) = N3.frac (-1114164584363) 1099511627776 := root129_rdn_cert (-1114164584363 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (31556487300765328021216619088042936000425225539210617676924706700385234013462912376636156409573910690027531236309400624177235825644873501560799232000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((-1114164584177 : Int)-1) * 31556487300765328021216619088042936000425225539210617676924706700385234013462912376636156409573910690027531236309400624177235825644873501560799232000000000000000000000 < (-31977033860640020430599100545993621460220504541419892555325265163164088339968114778677024077698723528960193771524455368620159578868372204298385801180326932786042295869 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (-31977033860640020430599100545993621460220504541419892555325265163164088339968114778677024077698723528960193771524455368620159578868372204298385801180326932786042295869 : Int) * 1099511627776 ≤ (-1114164584177 : Int) * 31556487300765328021216619088042936000425225539210617676924706700385234013462912376636156409573910690027531236309400624177235825644873501560799232000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G032082P01LogY * q11EdgeS005G032082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS005G032082P01LogY) * q11EdgeS005G032082P01LogP6) / ((1 : Rat) - (q11EdgeS005G032082P01LogY ^ 2))))) + ((q11EdgeS005G032082P01LogUp - q11EdgeS005G032082P01LogDown) / q11EdgeS005G032082P01LogDown)) + ((q11EdgeS005G032082P01LogK : Rat) * L2.lo))) = N3.frac (-1114164584177) 1099511627776 := root129_rup_cert (-1114164584177 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G032082P01LogPositive.lo = N3.frac (-1114164584363) (1099511627776) := by simp only [q11EdgeS005G032082P01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G032082P01LogPositive.hi = N3.frac (-1114164584177) (1099511627776) := by simp only [q11EdgeS005G032082P01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (-1114164584363 : Int) * 1099511627776 = (-1114164584363 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G032082P01LogY * q11EdgeS005G032082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS005G032082P01LogY) * q11EdgeS005G032082P01LogP6) / ((1 : Rat) - (q11EdgeS005G032082P01LogY ^ 2))))) + ((q11EdgeS005G032082P01LogK : Rat) * L2.hi))) = q11EdgeS005G032082P01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (-1114164584177 : Int) * 1099511627776 = (-1114164584177 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G032082P01LogY * q11EdgeS005G032082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS005G032082P01LogY) * q11EdgeS005G032082P01LogP6) / ((1 : Rat) - (q11EdgeS005G032082P01LogY ^ 2))))) + ((q11EdgeS005G032082P01LogUp - q11EdgeS005G032082P01LogDown) / q11EdgeS005G032082P01LogDown)) + ((q11EdgeS005G032082P01LogK : Rat) * L2.lo))) = q11EdgeS005G032082P01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge66), abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G032082P01LogValue : QI := ⟨((-1114164584363 : Rat) / 1099511627776), ((-1114164584177 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G032082P01LogValue_exact : logI q11EdgeS005G032082P01LogArgument = q11EdgeS005G032082P01LogValue := by
  refine q11LogI082_exact q11EdgeS005G032082P01LogArgument q11EdgeS005G032082P01LogK q11EdgeS005G032082P01LogPositive q11EdgeS005G032082P01LogValue q11EdgeS005G032082P01LogK_exact q11EdgeS005G032082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G032082P01LogArgument = N3.frac (3233961186568091542348775912134966766325409) (8908755397560298806984888330847911006250000) := by simp only [q11EdgeS005G032082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (8908755397560298806984888330847911006250000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 8908755397560298806984888330847911006250000 < (3233961186568091542348775912134966766325409 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G032082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G032082P01LogPositive.lo = N3.frac (-1114164584363) (1099511627776) := by simp only [q11EdgeS005G032082P01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G032082P01LogPositive.hi = N3.frac (-1114164584177) (1099511627776) := by simp only [q11EdgeS005G032082P01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G032082P01LogValue.lo = N3.frac (-1114164584363) (1099511627776) := by simp only [q11EdgeS005G032082P01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G032082P01LogValue.hi = N3.frac (-1114164584177) (1099511627776) := by simp only [q11EdgeS005G032082P01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (-1114164584363 : Int) * 1099511627776 = (-1114164584363 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G032082P01LogPositive.lo = q11EdgeS005G032082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (-1114164584177 : Int) * 1099511627776 = (-1114164584177 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G032082P01LogPositive.hi = q11EdgeS005G032082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G032082P01AtanMagnitude : Rat := ((1311932709040285414097 : Rat) / 1229956809615000000000)
def q11EdgeS005G032082P01AtanReduced : Rat := ((1229956809615000000000 : Rat) / 1311932709040285414097)
def q11EdgeS005G032082P01AtanRatio : Rat := ((984029111339143757709 : Rat) / 8937601265006141656388)
def q11EdgeS005G032082P01AtanDown : Rat := ((121056133285 : Rat) / 1099511627776)
def q11EdgeS005G032082P01AtanUp : Rat := ((60528066643 : Rat) / 549755813888)
def q11EdgeS005G032082P01AtanIndex : Nat := 3
theorem q11EdgeS005G032082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G032082P01AtanArgument = q11EdgeS005G032082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS005G032082P01AtanArgument = N3.frac (-1311932709040285414097) (1229956809615000000000) := by simp only [q11EdgeS005G032082P01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1229956809615000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-1311932709040285414097 : Int) * 1 < (0 : Int) * 1229956809615000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G032082P01AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G032082P01AtanArgument) = N3.frac (1311932709040285414097) (1229956809615000000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-1311932709040285414097) (1229956809615000000000))
  have hBridge8 : q11EdgeS005G032082P01AtanMagnitude = N3.frac (1311932709040285414097) (1229956809615000000000) := by simp only [q11EdgeS005G032082P01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (1229956809615000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1229956809615000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1311932709040285414097 : Int) * 1229956809615000000000 = (1311932709040285414097 : Int) * 1229956809615000000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G032082P01AtanArgument) = q11EdgeS005G032082P01AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G032082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS005G032082P01AtanMagnitude = q11EdgeS005G032082P01AtanReduced := by
  have hBridge1 : q11EdgeS005G032082P01AtanMagnitude = N3.frac (1311932709040285414097) (1229956809615000000000) := by simp only [q11EdgeS005G032082P01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (1229956809615000000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 1229956809615000000000 < (1311932709040285414097 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G032082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1229956809615000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1311932709040285414097 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1311932709040285414097 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 1229956809615000000000 * (1311932709040285414097 : Int) = (1229956809615000000000 : Int) * 1 * (1311932709040285414097 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G032082P01AtanMagnitude) = N3.frac (1229956809615000000000) (1311932709040285414097) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G032082P01AtanReduced = N3.frac (1229956809615000000000) (1311932709040285414097) := by simp only [q11EdgeS005G032082P01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (1311932709040285414097 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1311932709040285414097 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1229956809615000000000 : Int) * 1311932709040285414097 = (1229956809615000000000 : Int) * 1311932709040285414097 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G032082P01AtanMagnitude) = q11EdgeS005G032082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G032082P01AtanIndex_exact : atIdx q11EdgeS005G032082P01AtanReduced = q11EdgeS005G032082P01AtanIndex := by
  have hBridge1 : q11EdgeS005G032082P01AtanReduced = N3.frac (1229956809615000000000) (1311932709040285414097) := by simp only [q11EdgeS005G032082P01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (1311932709040285414097 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 1311932709040285414097 ≤ (1229956809615000000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G032082P01AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (1311932709040285414097 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 1311932709040285414097 ≤ (1229956809615000000000 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G032082P01AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := by decide +kernel
  have hInt35 : 0 < (1311932709040285414097 : Int) := by decide +kernel
  have hInt36 : (5 : Int) * 1311932709040285414097 ≤ (1229956809615000000000 : Int) * 8 := by decide +kernel
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS005G032082P01AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS005G032082P01AtanIndex]
theorem q11EdgeS005G032082P01AtanRatio_exact : (q11EdgeS005G032082P01AtanReduced - (q11EdgeS005G032082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS005G032082P01AtanReduced * ((q11EdgeS005G032082P01AtanIndex : Rat) / 4)) = q11EdgeS005G032082P01AtanRatio := by
  have hBridge1 : q11EdgeS005G032082P01AtanReduced = N3.frac (1229956809615000000000) (1311932709040285414097) := by simp only [q11EdgeS005G032082P01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS005G032082P01AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS005G032082P01AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G032082P01AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G032082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1311932709040285414097 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5247730836161141656388 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((1229956809615000000000 : Int) * 4 - (3 : Int) * 1311932709040285414097) * (5247730836161141656388 : Int) = (984029111339143757709 : Int) * 1311932709040285414097 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G032082P01AtanReduced - ((q11EdgeS005G032082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (984029111339143757709) (5247730836161141656388) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1311932709040285414097 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1311932709040285414097 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1229956809615000000000 : Int) * (3 : Int) * (1311932709040285414097 : Int) = (922467607211250000000 : Int) * 1311932709040285414097 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G032082P01AtanReduced * ((q11EdgeS005G032082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (922467607211250000000) (1311932709040285414097) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1311932709040285414097 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1311932709040285414097 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 1311932709040285414097 + (922467607211250000000 : Int) * 1) * (1311932709040285414097 : Int) = (2234400316251535414097 : Int) * 1 * 1311932709040285414097 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G032082P01AtanReduced * ((q11EdgeS005G032082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (2234400316251535414097) (1311932709040285414097) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (5247730836161141656388 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1311932709040285414097 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8937601265006141656388 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2234400316251535414097 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (984029111339143757709 : Int) * 1311932709040285414097 * (8937601265006141656388 : Int) = (984029111339143757709 : Int) * 5247730836161141656388 * (2234400316251535414097 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G032082P01AtanReduced - ((q11EdgeS005G032082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G032082P01AtanReduced * ((q11EdgeS005G032082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (984029111339143757709) (8937601265006141656388) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G032082P01AtanRatio = N3.frac (984029111339143757709) (8937601265006141656388) := by simp only [q11EdgeS005G032082P01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (8937601265006141656388 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (8937601265006141656388 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (984029111339143757709 : Int) * 8937601265006141656388 = (984029111339143757709 : Int) * 8937601265006141656388 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G032082P01AtanReduced - ((q11EdgeS005G032082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G032082P01AtanReduced * ((q11EdgeS005G032082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G032082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G032082P01AtanDown_exact : rdn q11EdgeS005G032082P01AtanRatio = q11EdgeS005G032082P01AtanDown := by
  have hBridge1 : q11EdgeS005G032082P01AtanRatio = N3.frac (984029111339143757709) (8937601265006141656388) := by simp only [q11EdgeS005G032082P01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (8937601265006141656388 : Nat) := by decide +kernel
  have hInt3 : (121056133285 : Int) * 8937601265006141656388 ≤ (984029111339143757709 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (984029111339143757709 : Int) * 1099511627776 < ((121056133285 : Int)+1) * 8937601265006141656388 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G032082P01AtanRatio) = N3.frac (121056133285) 1099511627776 := root129_rdn_cert (121056133285 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G032082P01AtanDown = N3.frac (121056133285) (1099511627776) := by simp only [q11EdgeS005G032082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (121056133285 : Int) * 1099511627776 = (121056133285 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G032082P01AtanRatio) = q11EdgeS005G032082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G032082P01AtanUp_exact : rup q11EdgeS005G032082P01AtanRatio = q11EdgeS005G032082P01AtanUp := by
  have hBridge1 : q11EdgeS005G032082P01AtanRatio = N3.frac (984029111339143757709) (8937601265006141656388) := by simp only [q11EdgeS005G032082P01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (8937601265006141656388 : Nat) := by decide +kernel
  have hInt3 : ((121056133286 : Int)-1) * 8937601265006141656388 < (984029111339143757709 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (984029111339143757709 : Int) * 1099511627776 ≤ (121056133286 : Int) * 8937601265006141656388 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G032082P01AtanRatio) = N3.frac (121056133286) 1099511627776 := root129_rup_cert (121056133286 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G032082P01AtanUp = N3.frac (60528066643) (549755813888) := by simp only [q11EdgeS005G032082P01AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (121056133286 : Int) * 549755813888 = (60528066643 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G032082P01AtanRatio) = q11EdgeS005G032082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G032082P01AtanH0 : Rat := ((1782320541143087869689027183267650584202754006954826757092772604304020248474294959775915626769492285243220351220386480537593 : Rat) / (693 * 2 ^ 400))
def q11EdgeS005G032082P01AtanH1 : Rat := ((489855099451108021766096493135627226348537152820238585363042393183764168380450512483677642079826271 : Rat) / (693 * 2 ^ 320))
def q11EdgeS005G032082P01AtanH2 : Rat := ((1213922217006932246860620594057526685244291803831277385641120262213165310893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS005G032082P01AtanH3 : Rat := ((143338035982485324310219812788172234959086518462799 : Rat) / (693 * 2 ^ 160))
def q11EdgeS005G032082P01AtanH4 : Rat := ((13166292729107679757746911 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G032082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G032082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G032082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G032082P01AtanP1 : Rat := ((14654587405915684891225 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G032082P01AtanP2 : Rat := ((214756932037622602573627838862267740082000625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G032082P01AtanP3 : Rat := ((3147174231571634855771492282993592166225727489660941439883507015625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G032082P01AtanP4 : Rat := ((46120539858212053406550697792115128929487126817049917540526078052918087201399102500390625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G032082P01AtanP5 : Rat := ((675877482560186725194130381404852943130233971259251731260190174726832165509477144353376662545960939973134765625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G032082P01AtanP6 : Rat := ((9904705643868510336577650683238480391578678559836291815631355410270464140541612223339737283800819756757113549578150615408593994140625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G032082P01AtanH6_exact : hsum (-q11EdgeS005G032082P01AtanDown ^ 2) 6 0 = q11EdgeS005G032082P01AtanH6 := by
  have hBridge1 : q11EdgeS005G032082P01AtanDown = N3.frac (121056133285) (1099511627776) := by simp only [q11EdgeS005G032082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (121056133285 : Int) * (121056133285 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14654587405915684891225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G032082P01AtanDown * q11EdgeS005G032082P01AtanDown) = N3.frac (14654587405915684891225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082P01AtanDown ^ 2) = (q11EdgeS005G032082P01AtanDown * q11EdgeS005G032082P01AtanDown) := pow_two q11EdgeS005G032082P01AtanDown
  have hBridge8 : (q11EdgeS005G032082P01AtanDown ^ 2) = N3.frac (14654587405915684891225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G032082P01AtanDown ^ 2)) = N3.frac (-14654587405915684891225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14654587405915684891225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G032082P01AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G032082P01AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G032082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G032082P01AtanH5_exact : hsum (-q11EdgeS005G032082P01AtanDown ^ 2) 5 1 = q11EdgeS005G032082P01AtanH5 := by
  have hBridge1 : q11EdgeS005G032082P01AtanDown = N3.frac (121056133285) (1099511627776) := by simp only [q11EdgeS005G032082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (121056133285 : Int) * (121056133285 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14654587405915684891225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G032082P01AtanDown * q11EdgeS005G032082P01AtanDown) = N3.frac (14654587405915684891225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082P01AtanDown ^ 2) = (q11EdgeS005G032082P01AtanDown * q11EdgeS005G032082P01AtanDown) := pow_two q11EdgeS005G032082P01AtanDown
  have hBridge8 : (q11EdgeS005G032082P01AtanDown ^ 2) = N3.frac (14654587405915684891225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G032082P01AtanDown ^ 2)) = N3.frac (-14654587405915684891225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14654587405915684891225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G032082P01AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G032082P01AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G032082P01AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G032082P01AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-14654587405915684891225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G032082P01AtanDown ^ 2)) * q11EdgeS005G032082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G032082P01AtanDown ^ 2)) * q11EdgeS005G032082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G032082P01AtanDown ^ 2)) * q11EdgeS005G032082P01AtanH6)) = q11EdgeS005G032082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G032082P01AtanDown ^ 2) 5 0 q11EdgeS005G032082P01AtanH6 q11EdgeS005G032082P01AtanH5 q11EdgeS005G032082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_5e6855a7266a6fa8 : q11EdgeS005G032082P01AtanH4 = N3.frac (13166292729107679757746911) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G032082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082P01AtanH4_exact : hsum (-q11EdgeS005G032082P01AtanDown ^ 2) 4 2 = q11EdgeS005G032082P01AtanH4 := by
  have hBridge1 : q11EdgeS005G032082P01AtanDown = N3.frac (121056133285) (1099511627776) := by simp only [q11EdgeS005G032082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (121056133285 : Int) * (121056133285 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14654587405915684891225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G032082P01AtanDown * q11EdgeS005G032082P01AtanDown) = N3.frac (14654587405915684891225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082P01AtanDown ^ 2) = (q11EdgeS005G032082P01AtanDown * q11EdgeS005G032082P01AtanDown) := pow_two q11EdgeS005G032082P01AtanDown
  have hBridge8 : (q11EdgeS005G032082P01AtanDown ^ 2) = N3.frac (14654587405915684891225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G032082P01AtanDown ^ 2)) = N3.frac (-14654587405915684891225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14654587405915684891225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G032082P01AtanH4 = N3.frac (13166292729107679757746911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5e6855a7266a6fa8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G032082P01AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G032082P01AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-14654587405915684891225 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-14654587405915684891225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G032082P01AtanDown ^ 2)) * q11EdgeS005G032082P01AtanH5) = N3.frac (-14654587405915684891225) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-14654587405915684891225 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13166292729107679757746911 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G032082P01AtanDown ^ 2)) * q11EdgeS005G032082P01AtanH5)) = N3.frac (13166292729107679757746911) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13166292729107679757746911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13166292729107679757746911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G032082P01AtanDown ^ 2)) * q11EdgeS005G032082P01AtanH5)) = q11EdgeS005G032082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G032082P01AtanDown ^ 2) 4 1 q11EdgeS005G032082P01AtanH5 q11EdgeS005G032082P01AtanH4 q11EdgeS005G032082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_203f613529726fea : q11EdgeS005G032082P01AtanH3 = N3.frac (143338035982485324310219812788172234959086518462799) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G032082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082P01AtanH3_exact : hsum (-q11EdgeS005G032082P01AtanDown ^ 2) 3 3 = q11EdgeS005G032082P01AtanH3 := by
  have hBridge1 : q11EdgeS005G032082P01AtanDown = N3.frac (121056133285) (1099511627776) := by simp only [q11EdgeS005G032082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (121056133285 : Int) * (121056133285 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14654587405915684891225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G032082P01AtanDown * q11EdgeS005G032082P01AtanDown) = N3.frac (14654587405915684891225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082P01AtanDown ^ 2) = (q11EdgeS005G032082P01AtanDown * q11EdgeS005G032082P01AtanDown) := pow_two q11EdgeS005G032082P01AtanDown
  have hBridge8 : (q11EdgeS005G032082P01AtanDown ^ 2) = N3.frac (14654587405915684891225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G032082P01AtanDown ^ 2)) = N3.frac (-14654587405915684891225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14654587405915684891225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G032082P01AtanH3 = N3.frac (143338035982485324310219812788172234959086518462799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_203f613529726fea
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G032082P01AtanH4 = N3.frac (13166292729107679757746911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5e6855a7266a6fa8
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-14654587405915684891225 : Int) * (13166292729107679757746911 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-192946587610580655992140807248540569550114755975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G032082P01AtanDown ^ 2)) * q11EdgeS005G032082P01AtanH4) = N3.frac (-192946587610580655992140807248540569550114755975) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-192946587610580655992140807248540569550114755975 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143338035982485324310219812788172234959086518462799 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G032082P01AtanDown ^ 2)) * q11EdgeS005G032082P01AtanH4)) = N3.frac (143338035982485324310219812788172234959086518462799) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143338035982485324310219812788172234959086518462799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143338035982485324310219812788172234959086518462799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G032082P01AtanDown ^ 2)) * q11EdgeS005G032082P01AtanH4)) = q11EdgeS005G032082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G032082P01AtanDown ^ 2) 3 2 q11EdgeS005G032082P01AtanH4 q11EdgeS005G032082P01AtanH3 q11EdgeS005G032082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_e3cfc432559866c4 : q11EdgeS005G032082P01AtanH2 = N3.frac (1213922217006932246860620594057526685244291803831277385641120262213165310893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G032082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082P01AtanH2_exact : hsum (-q11EdgeS005G032082P01AtanDown ^ 2) 2 4 = q11EdgeS005G032082P01AtanH2 := by
  have hBridge1 : q11EdgeS005G032082P01AtanDown = N3.frac (121056133285) (1099511627776) := by simp only [q11EdgeS005G032082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (121056133285 : Int) * (121056133285 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14654587405915684891225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G032082P01AtanDown * q11EdgeS005G032082P01AtanDown) = N3.frac (14654587405915684891225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082P01AtanDown ^ 2) = (q11EdgeS005G032082P01AtanDown * q11EdgeS005G032082P01AtanDown) := pow_two q11EdgeS005G032082P01AtanDown
  have hBridge8 : (q11EdgeS005G032082P01AtanDown ^ 2) = N3.frac (14654587405915684891225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G032082P01AtanDown ^ 2)) = N3.frac (-14654587405915684891225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14654587405915684891225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G032082P01AtanH2 = N3.frac (1213922217006932246860620594057526685244291803831277385641120262213165310893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e3cfc432559866c4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G032082P01AtanH3 = N3.frac (143338035982485324310219812788172234959086518462799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_203f613529726fea
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-14654587405915684891225 : Int) * (143338035982485324310219812788172234959086518462799 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-2100559776897618708120914791463169244830907340705310467430567056524038775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G032082P01AtanDown ^ 2)) * q11EdgeS005G032082P01AtanH3) = N3.frac (-2100559776897618708120914791463169244830907340705310467430567056524038775) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-2100559776897618708120914791463169244830907340705310467430567056524038775 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1213922217006932246860620594057526685244291803831277385641120262213165310893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G032082P01AtanDown ^ 2)) * q11EdgeS005G032082P01AtanH3)) = N3.frac (1213922217006932246860620594057526685244291803831277385641120262213165310893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1213922217006932246860620594057526685244291803831277385641120262213165310893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1213922217006932246860620594057526685244291803831277385641120262213165310893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G032082P01AtanDown ^ 2)) * q11EdgeS005G032082P01AtanH3)) = q11EdgeS005G032082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G032082P01AtanDown ^ 2) 2 3 q11EdgeS005G032082P01AtanH3 q11EdgeS005G032082P01AtanH2 q11EdgeS005G032082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_0551d64393bbd8b2 : q11EdgeS005G032082P01AtanH1 = N3.frac (489855099451108021766096493135627226348537152820238585363042393183764168380450512483677642079826271) (((693 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G032082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082P01AtanH1_exact : hsum (-q11EdgeS005G032082P01AtanDown ^ 2) 1 5 = q11EdgeS005G032082P01AtanH1 := by
  have hBridge1 : q11EdgeS005G032082P01AtanDown = N3.frac (121056133285) (1099511627776) := by simp only [q11EdgeS005G032082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (121056133285 : Int) * (121056133285 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14654587405915684891225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G032082P01AtanDown * q11EdgeS005G032082P01AtanDown) = N3.frac (14654587405915684891225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082P01AtanDown ^ 2) = (q11EdgeS005G032082P01AtanDown * q11EdgeS005G032082P01AtanDown) := pow_two q11EdgeS005G032082P01AtanDown
  have hBridge8 : (q11EdgeS005G032082P01AtanDown ^ 2) = N3.frac (14654587405915684891225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G032082P01AtanDown ^ 2)) = N3.frac (-14654587405915684891225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14654587405915684891225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G032082P01AtanH1 = N3.frac (489855099451108021766096493135627226348537152820238585363042393183764168380450512483677642079826271) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0551d64393bbd8b2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G032082P01AtanH2 = N3.frac (1213922217006932246860620594057526685244291803831277385641120262213165310893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e3cfc432559866c4
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-14654587405915684891225 : Int) * (1213922217006932246860620594057526685244291803831277385641120262213165310893 : Int) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (-3557905846622207267153520989539312124687591844148204494724218223168588274877454571626600002522785 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G032082P01AtanDown ^ 2)) * q11EdgeS005G032082P01AtanH2) = N3.frac (-3557905846622207267153520989539312124687591844148204494724218223168588274877454571626600002522785) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 320 : Nat) : Int) + (-3557905846622207267153520989539312124687591844148204494724218223168588274877454571626600002522785 : Int) * 3) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (489855099451108021766096493135627226348537152820238585363042393183764168380450512483677642079826271 : Int) * 3 * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G032082P01AtanDown ^ 2)) * q11EdgeS005G032082P01AtanH2)) = N3.frac (489855099451108021766096493135627226348537152820238585363042393183764168380450512483677642079826271) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (489855099451108021766096493135627226348537152820238585363042393183764168380450512483677642079826271 : Int) * ((693 * 2 ^ 320 : Nat) : Int) = (489855099451108021766096493135627226348537152820238585363042393183764168380450512483677642079826271 : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G032082P01AtanDown ^ 2)) * q11EdgeS005G032082P01AtanH2)) = q11EdgeS005G032082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G032082P01AtanDown ^ 2) 1 4 q11EdgeS005G032082P01AtanH2 q11EdgeS005G032082P01AtanH1 q11EdgeS005G032082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_5e9da7aa18d31fdb : q11EdgeS005G032082P01AtanH0 = N3.frac (1782320541143087869689027183267650584202754006954826757092772604304020248474294959775915626769492285243220351220386480537593) (((693 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G032082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082P01AtanH0_exact : hsum (-q11EdgeS005G032082P01AtanDown ^ 2) 0 6 = q11EdgeS005G032082P01AtanH0 := by
  have hBridge1 : q11EdgeS005G032082P01AtanDown = N3.frac (121056133285) (1099511627776) := by simp only [q11EdgeS005G032082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (121056133285 : Int) * (121056133285 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14654587405915684891225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G032082P01AtanDown * q11EdgeS005G032082P01AtanDown) = N3.frac (14654587405915684891225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082P01AtanDown ^ 2) = (q11EdgeS005G032082P01AtanDown * q11EdgeS005G032082P01AtanDown) := pow_two q11EdgeS005G032082P01AtanDown
  have hBridge8 : (q11EdgeS005G032082P01AtanDown ^ 2) = N3.frac (14654587405915684891225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G032082P01AtanDown ^ 2)) = N3.frac (-14654587405915684891225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14654587405915684891225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G032082P01AtanH0 = N3.frac (1782320541143087869689027183267650584202754006954826757092772604304020248474294959775915626769492285243220351220386480537593) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5e9da7aa18d31fdb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G032082P01AtanH1 = N3.frac (489855099451108021766096493135627226348537152820238585363042393183764168380450512483677642079826271) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0551d64393bbd8b2
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-14654587405915684891225 : Int) * (489855099451108021766096493135627226348537152820238585363042393183764168380450512483677642079826271 : Int) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (-7178624371139782942524802930436644707732107475825137298874329778648553583375988102428603053643231941860546956727532371975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G032082P01AtanDown ^ 2)) * q11EdgeS005G032082P01AtanH1) = N3.frac (-7178624371139782942524802930436644707732107475825137298874329778648553583375988102428603053643231941860546956727532371975) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 400 : Nat) : Int) + (-7178624371139782942524802930436644707732107475825137298874329778648553583375988102428603053643231941860546956727532371975 : Int) * 1) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (1782320541143087869689027183267650584202754006954826757092772604304020248474294959775915626769492285243220351220386480537593 : Int) * 1 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G032082P01AtanDown ^ 2)) * q11EdgeS005G032082P01AtanH1)) = N3.frac (1782320541143087869689027183267650584202754006954826757092772604304020248474294959775915626769492285243220351220386480537593) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1782320541143087869689027183267650584202754006954826757092772604304020248474294959775915626769492285243220351220386480537593 : Int) * ((693 * 2 ^ 400 : Nat) : Int) = (1782320541143087869689027183267650584202754006954826757092772604304020248474294959775915626769492285243220351220386480537593 : Int) * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G032082P01AtanDown ^ 2)) * q11EdgeS005G032082P01AtanH1)) = q11EdgeS005G032082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G032082P01AtanDown ^ 2) 0 5 q11EdgeS005G032082P01AtanH1 q11EdgeS005G032082P01AtanH0 q11EdgeS005G032082P01AtanH1_exact hBridge33
theorem q11EdgeS005G032082P01AtanP0_exact : (q11EdgeS005G032082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G032082P01AtanP0 := by
  have hBridge1 : q11EdgeS005G032082P01AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G032082P01AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G032082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_37253f63937cb3cc : q11EdgeS005G032082P01AtanP1 = N3.frac (14654587405915684891225) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G032082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082P01AtanP1_exact : (q11EdgeS005G032082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G032082P01AtanP1 := by
  have hBridge1 : q11EdgeS005G032082P01AtanP1 = N3.frac (14654587405915684891225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_37253f63937cb3cc
  have hBridge2 : q11EdgeS005G032082P01AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G032082P01AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G032082P01AtanDown = N3.frac (121056133285) (1099511627776) := by simp only [q11EdgeS005G032082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (121056133285 : Int) * (121056133285 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14654587405915684891225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G032082P01AtanDown * q11EdgeS005G032082P01AtanDown) = N3.frac (14654587405915684891225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G032082P01AtanDown ^ 2) = (q11EdgeS005G032082P01AtanDown * q11EdgeS005G032082P01AtanDown) := pow_two q11EdgeS005G032082P01AtanDown
  have hBridge10 : (q11EdgeS005G032082P01AtanDown ^ 2) = N3.frac (14654587405915684891225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (14654587405915684891225 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14654587405915684891225 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G032082P01AtanP0 * (q11EdgeS005G032082P01AtanDown ^ 2)) = N3.frac (14654587405915684891225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14654587405915684891225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (14654587405915684891225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G032082P01AtanP0 * (q11EdgeS005G032082P01AtanDown ^ 2)) = q11EdgeS005G032082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G032082P01AtanDown ^ 2) 0 q11EdgeS005G032082P01AtanP0 q11EdgeS005G032082P01AtanP1 q11EdgeS005G032082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_330a60caeaa515e2 : q11EdgeS005G032082P01AtanP2 = N3.frac (214756932037622602573627838862267740082000625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G032082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082P01AtanP2_exact : (q11EdgeS005G032082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G032082P01AtanP2 := by
  have hBridge1 : q11EdgeS005G032082P01AtanP2 = N3.frac (214756932037622602573627838862267740082000625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_330a60caeaa515e2
  have hBridge2 : q11EdgeS005G032082P01AtanP1 = N3.frac (14654587405915684891225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_37253f63937cb3cc
  have hBridge3 : q11EdgeS005G032082P01AtanDown = N3.frac (121056133285) (1099511627776) := by simp only [q11EdgeS005G032082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (121056133285 : Int) * (121056133285 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14654587405915684891225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G032082P01AtanDown * q11EdgeS005G032082P01AtanDown) = N3.frac (14654587405915684891225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G032082P01AtanDown ^ 2) = (q11EdgeS005G032082P01AtanDown * q11EdgeS005G032082P01AtanDown) := pow_two q11EdgeS005G032082P01AtanDown
  have hBridge10 : (q11EdgeS005G032082P01AtanDown ^ 2) = N3.frac (14654587405915684891225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (14654587405915684891225 : Int) * (14654587405915684891225 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (214756932037622602573627838862267740082000625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G032082P01AtanP1 * (q11EdgeS005G032082P01AtanDown ^ 2)) = N3.frac (214756932037622602573627838862267740082000625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (214756932037622602573627838862267740082000625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (214756932037622602573627838862267740082000625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G032082P01AtanP1 * (q11EdgeS005G032082P01AtanDown ^ 2)) = q11EdgeS005G032082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G032082P01AtanDown ^ 2) 1 q11EdgeS005G032082P01AtanP1 q11EdgeS005G032082P01AtanP2 q11EdgeS005G032082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_19432ddda521328c : q11EdgeS005G032082P01AtanP3 = N3.frac (3147174231571634855771492282993592166225727489660941439883507015625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G032082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082P01AtanP3_exact : (q11EdgeS005G032082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G032082P01AtanP3 := by
  have hBridge1 : q11EdgeS005G032082P01AtanP3 = N3.frac (3147174231571634855771492282993592166225727489660941439883507015625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_19432ddda521328c
  have hBridge2 : q11EdgeS005G032082P01AtanP2 = N3.frac (214756932037622602573627838862267740082000625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_330a60caeaa515e2
  have hBridge3 : q11EdgeS005G032082P01AtanDown = N3.frac (121056133285) (1099511627776) := by simp only [q11EdgeS005G032082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (121056133285 : Int) * (121056133285 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14654587405915684891225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G032082P01AtanDown * q11EdgeS005G032082P01AtanDown) = N3.frac (14654587405915684891225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G032082P01AtanDown ^ 2) = (q11EdgeS005G032082P01AtanDown * q11EdgeS005G032082P01AtanDown) := pow_two q11EdgeS005G032082P01AtanDown
  have hBridge10 : (q11EdgeS005G032082P01AtanDown ^ 2) = N3.frac (14654587405915684891225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (214756932037622602573627838862267740082000625 : Int) * (14654587405915684891225 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (3147174231571634855771492282993592166225727489660941439883507015625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G032082P01AtanP2 * (q11EdgeS005G032082P01AtanDown ^ 2)) = N3.frac (3147174231571634855771492282993592166225727489660941439883507015625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3147174231571634855771492282993592166225727489660941439883507015625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (3147174231571634855771492282993592166225727489660941439883507015625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G032082P01AtanP2 * (q11EdgeS005G032082P01AtanDown ^ 2)) = q11EdgeS005G032082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G032082P01AtanDown ^ 2) 2 q11EdgeS005G032082P01AtanP2 q11EdgeS005G032082P01AtanP3 q11EdgeS005G032082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_410f4084337095a5 : q11EdgeS005G032082P01AtanP4 = N3.frac (46120539858212053406550697792115128929487126817049917540526078052918087201399102500390625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G032082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082P01AtanP4_exact : (q11EdgeS005G032082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G032082P01AtanP4 := by
  have hBridge1 : q11EdgeS005G032082P01AtanP4 = N3.frac (46120539858212053406550697792115128929487126817049917540526078052918087201399102500390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_410f4084337095a5
  have hBridge2 : q11EdgeS005G032082P01AtanP3 = N3.frac (3147174231571634855771492282993592166225727489660941439883507015625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_19432ddda521328c
  have hBridge3 : q11EdgeS005G032082P01AtanDown = N3.frac (121056133285) (1099511627776) := by simp only [q11EdgeS005G032082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (121056133285 : Int) * (121056133285 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14654587405915684891225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G032082P01AtanDown * q11EdgeS005G032082P01AtanDown) = N3.frac (14654587405915684891225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G032082P01AtanDown ^ 2) = (q11EdgeS005G032082P01AtanDown * q11EdgeS005G032082P01AtanDown) := pow_two q11EdgeS005G032082P01AtanDown
  have hBridge10 : (q11EdgeS005G032082P01AtanDown ^ 2) = N3.frac (14654587405915684891225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3147174231571634855771492282993592166225727489660941439883507015625 : Int) * (14654587405915684891225 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (46120539858212053406550697792115128929487126817049917540526078052918087201399102500390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G032082P01AtanP3 * (q11EdgeS005G032082P01AtanDown ^ 2)) = N3.frac (46120539858212053406550697792115128929487126817049917540526078052918087201399102500390625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (46120539858212053406550697792115128929487126817049917540526078052918087201399102500390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (46120539858212053406550697792115128929487126817049917540526078052918087201399102500390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G032082P01AtanP3 * (q11EdgeS005G032082P01AtanDown ^ 2)) = q11EdgeS005G032082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G032082P01AtanDown ^ 2) 3 q11EdgeS005G032082P01AtanP3 q11EdgeS005G032082P01AtanP4 q11EdgeS005G032082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_bb62e709e2a46ee0 : q11EdgeS005G032082P01AtanP5 = N3.frac (675877482560186725194130381404852943130233971259251731260190174726832165509477144353376662545960939973134765625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G032082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082P01AtanP5_exact : (q11EdgeS005G032082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G032082P01AtanP5 := by
  have hBridge1 : q11EdgeS005G032082P01AtanP5 = N3.frac (675877482560186725194130381404852943130233971259251731260190174726832165509477144353376662545960939973134765625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_bb62e709e2a46ee0
  have hBridge2 : q11EdgeS005G032082P01AtanP4 = N3.frac (46120539858212053406550697792115128929487126817049917540526078052918087201399102500390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_410f4084337095a5
  have hBridge3 : q11EdgeS005G032082P01AtanDown = N3.frac (121056133285) (1099511627776) := by simp only [q11EdgeS005G032082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (121056133285 : Int) * (121056133285 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14654587405915684891225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G032082P01AtanDown * q11EdgeS005G032082P01AtanDown) = N3.frac (14654587405915684891225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G032082P01AtanDown ^ 2) = (q11EdgeS005G032082P01AtanDown * q11EdgeS005G032082P01AtanDown) := pow_two q11EdgeS005G032082P01AtanDown
  have hBridge10 : (q11EdgeS005G032082P01AtanDown ^ 2) = N3.frac (14654587405915684891225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (46120539858212053406550697792115128929487126817049917540526078052918087201399102500390625 : Int) * (14654587405915684891225 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (675877482560186725194130381404852943130233971259251731260190174726832165509477144353376662545960939973134765625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G032082P01AtanP4 * (q11EdgeS005G032082P01AtanDown ^ 2)) = N3.frac (675877482560186725194130381404852943130233971259251731260190174726832165509477144353376662545960939973134765625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (675877482560186725194130381404852943130233971259251731260190174726832165509477144353376662545960939973134765625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (675877482560186725194130381404852943130233971259251731260190174726832165509477144353376662545960939973134765625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G032082P01AtanP4 * (q11EdgeS005G032082P01AtanDown ^ 2)) = q11EdgeS005G032082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G032082P01AtanDown ^ 2) 4 q11EdgeS005G032082P01AtanP4 q11EdgeS005G032082P01AtanP5 q11EdgeS005G032082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_96216ed0f4321d81 : q11EdgeS005G032082P01AtanP6 = N3.frac (9904705643868510336577650683238480391578678559836291815631355410270464140541612223339737283800819756757113549578150615408593994140625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G032082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082P01AtanP6_exact : (q11EdgeS005G032082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G032082P01AtanP6 := by
  have hBridge1 : q11EdgeS005G032082P01AtanP6 = N3.frac (9904705643868510336577650683238480391578678559836291815631355410270464140541612223339737283800819756757113549578150615408593994140625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_96216ed0f4321d81
  have hBridge2 : q11EdgeS005G032082P01AtanP5 = N3.frac (675877482560186725194130381404852943130233971259251731260190174726832165509477144353376662545960939973134765625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_bb62e709e2a46ee0
  have hBridge3 : q11EdgeS005G032082P01AtanDown = N3.frac (121056133285) (1099511627776) := by simp only [q11EdgeS005G032082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (121056133285 : Int) * (121056133285 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14654587405915684891225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G032082P01AtanDown * q11EdgeS005G032082P01AtanDown) = N3.frac (14654587405915684891225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G032082P01AtanDown ^ 2) = (q11EdgeS005G032082P01AtanDown * q11EdgeS005G032082P01AtanDown) := pow_two q11EdgeS005G032082P01AtanDown
  have hBridge10 : (q11EdgeS005G032082P01AtanDown ^ 2) = N3.frac (14654587405915684891225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (675877482560186725194130381404852943130233971259251731260190174726832165509477144353376662545960939973134765625 : Int) * (14654587405915684891225 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (9904705643868510336577650683238480391578678559836291815631355410270464140541612223339737283800819756757113549578150615408593994140625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G032082P01AtanP5 * (q11EdgeS005G032082P01AtanDown ^ 2)) = N3.frac (9904705643868510336577650683238480391578678559836291815631355410270464140541612223339737283800819756757113549578150615408593994140625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9904705643868510336577650683238480391578678559836291815631355410270464140541612223339737283800819756757113549578150615408593994140625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (9904705643868510336577650683238480391578678559836291815631355410270464140541612223339737283800819756757113549578150615408593994140625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G032082P01AtanP5 * (q11EdgeS005G032082P01AtanDown ^ 2)) = q11EdgeS005G032082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G032082P01AtanDown ^ 2) 5 q11EdgeS005G032082P01AtanP5 q11EdgeS005G032082P01AtanP6 q11EdgeS005G032082P01AtanP5_exact hBridge19
def q11EdgeS005G032082P01AtanSeries : QI := ⟨((3390904944145125861159843270193635075949224786805901885614592057877511800683808316117695602514187987289140727430973642245497921310834196683067371544122678039815 : Rat) / (9009 * 2 ^ 520)), ((3390904944174911543007709997854774219380952554328036203481439730565483074206734967443269029662468621959947767407455146146250915886701160131556824986967065766649 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS005G032082P01AtanShifted : QI := ⟨((11105325600114821494654146525634849259492267685653266222132512078825234256129033386961939493554213398026534378430709874554735606959575879824712524967387950829903670324121575859 : Rat) / (4295825958251953125 * 2 ^ 520)), ((11105325600129024414556370689034162935798450422847135075517501742901785117840318030124416370012331539371364466987877416985445553501614744424664111422632545093403759831433076301 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G032082P01AtanPositive : QI := ⟨((12056047378331472515416597938831235521130982391084791482370280583770832036344383622484189577687555812115312359009975677424783661958117350982439660555982399050081159900712935859 : Rat) / (4295825958251953125 * 2 ^ 520)), ((12056047378345675435392547042196890052704537193225459937661069568329387824776805695484611627575198236122500898221553396234924453843419187281696342671781697078624841170656157261 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G032082P01AtanValue : QI := ⟨((-899001361247 : Rat) / 1099511627776), ((-899001361245 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_2a4599ca81572278 : q11EdgeS005G032082P01AtanSeries.lo = N3.frac (3390904944145125861159843270193635075949224786805901885614592057877511800683808316117695602514187987289140727430973642245497921310834196683067371544122678039815) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G032082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_723e59c5917de484 : q11EdgeS005G032082P01AtanSeries.hi = N3.frac (3390904944174911543007709997854774219380952554328036203481439730565483074206734967443269029662468621959947767407455146146250915886701160131556824986967065766649) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G032082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082P01AtanSeries_exact : atser q11EdgeS005G032082P01AtanRatio = q11EdgeS005G032082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G032082P01AtanRatio q11EdgeS005G032082P01AtanDown q11EdgeS005G032082P01AtanUp q11EdgeS005G032082P01AtanH0 q11EdgeS005G032082P01AtanP6 q11EdgeS005G032082P01AtanSeries
    q11EdgeS005G032082P01AtanDown_exact q11EdgeS005G032082P01AtanUp_exact q11EdgeS005G032082P01AtanH0_exact q11EdgeS005G032082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G032082P01AtanDown = N3.frac (121056133285) (1099511627776) := by simp only [q11EdgeS005G032082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G032082P01AtanUp = N3.frac (60528066643) (549755813888) := by simp only [q11EdgeS005G032082P01AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G032082P01AtanH0 = N3.frac (1782320541143087869689027183267650584202754006954826757092772604304020248474294959775915626769492285243220351220386480537593) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5e9da7aa18d31fdb
  have hBridge7 : q11EdgeS005G032082P01AtanP6 = N3.frac (9904705643868510336577650683238480391578678559836291815631355410270464140541612223339737283800819756757113549578150615408593994140625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_96216ed0f4321d81
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1099511627776 ≤ (121056133285 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G032082P01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (121056133285 : Int) * (1782320541143087869689027183267650584202754006954826757092772604304020248474294959775915626769492285243220351220386480537593 : Int) * (((693 * 2 ^ 440 : Nat) : Int) : Int) = (215760832985210971409541586199636830950056704529991324880706999496824039860643068547036955847121972054182521479959618197170916661083005 : Int) * 1099511627776 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G032082P01AtanDown * q11EdgeS005G032082P01AtanH0) = N3.frac (215760832985210971409541586199636830950056704529991324880706999496824039860643068547036955847121972054182521479959618197170916661083005) (((693 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (121056133285 : Int) * (9904705643868510336577650683238480391578678559836291815631355410270464140541612223339737283800819756757113549578150615408593994140625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1199025366572838130319144291862288797723807503303713989813224006970907164896218381397400424464675907866250417229612056422707529289138009033203125 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G032082P01AtanDown * q11EdgeS005G032082P01AtanP6) = N3.frac (1199025366572838130319144291862288797723807503303713989813224006970907164896218381397400424464675907866250417229612056422707529289138009033203125) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1199025366572838130319144291862288797723807503303713989813224006970907164896218381397400424464675907866250417229612056422707529289138009033203125 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1199025366572838130319144291862288797723807503303713989813224006970907164896218381397400424464675907866250417229612056422707529289138009033203125 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G032082P01AtanDown * q11EdgeS005G032082P01AtanP6) / (13 : Rat)) = N3.frac (1199025366572838130319144291862288797723807503303713989813224006970907164896218381397400424464675907866250417229612056422707529289138009033203125) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((215760832985210971409541586199636830950056704529991324880706999496824039860643068547036955847121972054182521479959618197170916661083005 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1199025366572838130319144291862288797723807503303713989813224006970907164896218381397400424464675907866250417229612056422707529289138009033203125 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (3390904944145125861159843270193635075949224786805901885614592057877511800683808316117695602514187987289140727430973642245497921310834196683067371544122678039815 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G032082P01AtanDown * q11EdgeS005G032082P01AtanH0) - ((q11EdgeS005G032082P01AtanDown * q11EdgeS005G032082P01AtanP6) / (13 : Rat))) = N3.frac (3390904944145125861159843270193635075949224786805901885614592057877511800683808316117695602514187987289140727430973642245497921310834196683067371544122678039815) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((215760832985210971409541586199636830950056704529991324880706999496824039860643068547036955847121972054182521479959618197170916661083005 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1199025366572838130319144291862288797723807503303713989813224006970907164896218381397400424464675907866250417229612056422707529289138009033203125 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (3390904944146787710317913223842257409937745919079547082814171005467392929157469993448241761190804784277448768239276265323778163621036069318662116824642697571065 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G032082P01AtanDown * q11EdgeS005G032082P01AtanH0) + ((q11EdgeS005G032082P01AtanDown * q11EdgeS005G032082P01AtanP6) / (13 : Rat))) = N3.frac (3390904944146787710317913223842257409937745919079547082814171005467392929157469993448241761190804784277448768239276265323778163621036069318662116824642697571065) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((60528066643 : Int) * 1099511627776 - (121056133285 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge43 : (q11EdgeS005G032082P01AtanUp - q11EdgeS005G032082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((3390904944146787710317913223842257409937745919079547082814171005467392929157469993448241761190804784277448768239276265323778163621036069318662116824642697571065 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 520 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (3390904944174911543007709997854774219380952554328036203481439730565483074206734967443269029662468621959947767407455146146250915886701160131556824986967065766649 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G032082P01AtanDown * q11EdgeS005G032082P01AtanH0) + ((q11EdgeS005G032082P01AtanDown * q11EdgeS005G032082P01AtanP6) / (13 : Rat))) + (q11EdgeS005G032082P01AtanUp - q11EdgeS005G032082P01AtanDown)) = N3.frac (3390904944174911543007709997854774219380952554328036203481439730565483074206734967443269029662468621959947767407455146146250915886701160131556824986967065766649) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G032082P01AtanSeries.lo = N3.frac (3390904944145125861159843270193635075949224786805901885614592057877511800683808316117695602514187987289140727430973642245497921310834196683067371544122678039815) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2a4599ca81572278
  have hBridge52 : q11EdgeS005G032082P01AtanSeries.hi = N3.frac (3390904944174911543007709997854774219380952554328036203481439730565483074206734967443269029662468621959947767407455146146250915886701160131556824986967065766649) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_723e59c5917de484
  have hInt53 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (3390904944145125861159843270193635075949224786805901885614592057877511800683808316117695602514187987289140727430973642245497921310834196683067371544122678039815 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (3390904944145125861159843270193635075949224786805901885614592057877511800683808316117695602514187987289140727430973642245497921310834196683067371544122678039815 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G032082P01AtanDown * q11EdgeS005G032082P01AtanH0) - ((q11EdgeS005G032082P01AtanDown * q11EdgeS005G032082P01AtanP6) / (13 : Rat))) = q11EdgeS005G032082P01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (3390904944174911543007709997854774219380952554328036203481439730565483074206734967443269029662468621959947767407455146146250915886701160131556824986967065766649 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (3390904944174911543007709997854774219380952554328036203481439730565483074206734967443269029662468621959947767407455146146250915886701160131556824986967065766649 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G032082P01AtanDown * q11EdgeS005G032082P01AtanH0) + ((q11EdgeS005G032082P01AtanDown * q11EdgeS005G032082P01AtanP6) / (13 : Rat))) + (q11EdgeS005G032082P01AtanUp - q11EdgeS005G032082P01AtanDown)) = q11EdgeS005G032082P01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_b42eb762bbcace62 : q11EdgeS005G032082P01AtanShifted.lo = N3.frac (11105325600114821494654146525634849259492267685653266222132512078825234256129033386961939493554213398026534378430709874554735606959575879824712524967387950829903670324121575859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G032082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_63ccbeb98ad89b6a : q11EdgeS005G032082P01AtanShifted.hi = N3.frac (11105325600129024414556370689034162935798450422847135075517501742901785117840318030124416370012331539371364466987877416985445553501614744424664111422632545093403759831433076301) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G032082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082P01AtanShifted_exact : atanS q11EdgeS005G032082P01AtanReduced = q11EdgeS005G032082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G032082P01AtanReduced q11EdgeS005G032082P01AtanRatio q11EdgeS005G032082P01AtanIndex q11EdgeS005G032082P01AtanSeries q11EdgeS005G032082P01AtanShifted
    q11EdgeS005G032082P01AtanIndex_exact q11EdgeS005G032082P01AtanRatio_exact q11EdgeS005G032082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G032082P01AtanSeries.lo = N3.frac (3390904944145125861159843270193635075949224786805901885614592057877511800683808316117695602514187987289140727430973642245497921310834196683067371544122678039815) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2a4599ca81572278
  have hBridge9 : q11EdgeS005G032082P01AtanSeries.hi = N3.frac (3390904944174911543007709997854774219380952554328036203481439730565483074206734967443269029662468621959947767407455146146250915886701160131556824986967065766649) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_723e59c5917de484
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((643501108793284386802 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (3390904944145125861159843270193635075949224786805901885614592057877511800683808316117695602514187987289140727430973642245497921310834196683067371544122678039815 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (11105325600114821494654146525634849259492267685653266222132512078825234256129033386961939493554213398026534378430709874554735606959575879824712524967387950829903670324121575859 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS005G032082P01AtanSeries.lo) = N3.frac (11105325600114821494654146525634849259492267685653266222132512078825234256129033386961939493554213398026534378430709874554735606959575879824712524967387950829903670324121575859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((643501108793284386803 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (3390904944174911543007709997854774219380952554328036203481439730565483074206734967443269029662468621959947767407455146146250915886701160131556824986967065766649 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (11105325600129024414556370689034162935798450422847135075517501742901785117840318030124416370012331539371364466987877416985445553501614744424664111422632545093403759831433076301 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS005G032082P01AtanSeries.hi) = N3.frac (11105325600129024414556370689034162935798450422847135075517501742901785117840318030124416370012331539371364466987877416985445553501614744424664111422632545093403759831433076301) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G032082P01AtanShifted.lo = N3.frac (11105325600114821494654146525634849259492267685653266222132512078825234256129033386961939493554213398026534378430709874554735606959575879824712524967387950829903670324121575859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b42eb762bbcace62
  have hBridge21 : q11EdgeS005G032082P01AtanShifted.hi = N3.frac (11105325600129024414556370689034162935798450422847135075517501742901785117840318030124416370012331539371364466987877416985445553501614744424664111422632545093403759831433076301) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_63ccbeb98ad89b6a
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (11105325600114821494654146525634849259492267685653266222132512078825234256129033386961939493554213398026534378430709874554735606959575879824712524967387950829903670324121575859 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (11105325600114821494654146525634849259492267685653266222132512078825234256129033386961939493554213398026534378430709874554735606959575879824712524967387950829903670324121575859 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS005G032082P01AtanSeries.lo) = q11EdgeS005G032082P01AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (11105325600129024414556370689034162935798450422847135075517501742901785117840318030124416370012331539371364466987877416985445553501614744424664111422632545093403759831433076301 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (11105325600129024414556370689034162935798450422847135075517501742901785117840318030124416370012331539371364466987877416985445553501614744424664111422632545093403759831433076301 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS005G032082P01AtanSeries.hi) = q11EdgeS005G032082P01AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G032082P01AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_e9de02715beee0e3 : q11EdgeS005G032082P01AtanPositive.lo = N3.frac (12056047378331472515416597938831235521130982391084791482370280583770832036344383622484189577687555812115312359009975677424783661958117350982439660555982399050081159900712935859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G032082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e0bd2b62d39d43e0 : q11EdgeS005G032082P01AtanPositive.hi = N3.frac (12056047378345675435392547042196890052704537193225459937661069568329387824776805695484611627575198236122500898221553396234924453843419187281696342671781697078624841170656157261) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G032082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082P01AtanPositive_exact : atanP q11EdgeS005G032082P01AtanMagnitude = q11EdgeS005G032082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G032082P01AtanMagnitude q11EdgeS005G032082P01AtanReduced q11EdgeS005G032082P01AtanShifted q11EdgeS005G032082P01AtanPositive
    q11EdgeS005G032082P01AtanReduced_exact q11EdgeS005G032082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G032082P01AtanMagnitude = N3.frac (1311932709040285414097) (1229956809615000000000) := by simp only [q11EdgeS005G032082P01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (1229956809615000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 1229956809615000000000 < (1311932709040285414097 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G032082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G032082P01AtanShifted.lo = N3.frac (11105325600114821494654146525634849259492267685653266222132512078825234256129033386961939493554213398026534378430709874554735606959575879824712524967387950829903670324121575859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b42eb762bbcace62
  have hBridge24 : q11EdgeS005G032082P01AtanShifted.hi = N3.frac (11105325600129024414556370689034162935798450422847135075517501742901785117840318030124416370012331539371364466987877416985445553501614744424664111422632545093403759831433076301) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_63ccbeb98ad89b6a
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (11105325600129024414556370689034162935798450422847135075517501742901785117840318030124416370012331539371364466987877416985445553501614744424664111422632545093403759831433076301 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (12056047378331472515416597938831235521130982391084791482370280583770832036344383622484189577687555812115312359009975677424783661958117350982439660555982399050081159900712935859 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G032082P01AtanShifted.hi) = N3.frac (12056047378331472515416597938831235521130982391084791482370280583770832036344383622484189577687555812115312359009975677424783661958117350982439660555982399050081159900712935859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (11105325600114821494654146525634849259492267685653266222132512078825234256129033386961939493554213398026534378430709874554735606959575879824712524967387950829903670324121575859 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (12056047378345675435392547042196890052704537193225459937661069568329387824776805695484611627575198236122500898221553396234924453843419187281696342671781697078624841170656157261 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G032082P01AtanShifted.lo) = N3.frac (12056047378345675435392547042196890052704537193225459937661069568329387824776805695484611627575198236122500898221553396234924453843419187281696342671781697078624841170656157261) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G032082P01AtanPositive.lo = N3.frac (12056047378331472515416597938831235521130982391084791482370280583770832036344383622484189577687555812115312359009975677424783661958117350982439660555982399050081159900712935859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e9de02715beee0e3
  have hBridge46 : q11EdgeS005G032082P01AtanPositive.hi = N3.frac (12056047378345675435392547042196890052704537193225459937661069568329387824776805695484611627575198236122500898221553396234924453843419187281696342671781697078624841170656157261) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e0bd2b62d39d43e0
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (12056047378331472515416597938831235521130982391084791482370280583770832036344383622484189577687555812115312359009975677424783661958117350982439660555982399050081159900712935859 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (12056047378331472515416597938831235521130982391084791482370280583770832036344383622484189577687555812115312359009975677424783661958117350982439660555982399050081159900712935859 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G032082P01AtanShifted.hi) = q11EdgeS005G032082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (12056047378345675435392547042196890052704537193225459937661069568329387824776805695484611627575198236122500898221553396234924453843419187281696342671781697078624841170656157261 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (12056047378345675435392547042196890052704537193225459937661069568329387824776805695484611627575198236122500898221553396234924453843419187281696342671781697078624841170656157261 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G032082P01AtanShifted.lo) = q11EdgeS005G032082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G032082P01AtanValue_exact : atanI q11EdgeS005G032082P01AtanArgument = q11EdgeS005G032082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G032082P01AtanArgument q11EdgeS005G032082P01AtanMagnitude q11EdgeS005G032082P01AtanPositive q11EdgeS005G032082P01AtanValue
    q11EdgeS005G032082P01AtanMagnitude_exact q11EdgeS005G032082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G032082P01AtanArgument = N3.frac (-1311932709040285414097) (1229956809615000000000) := by simp only [q11EdgeS005G032082P01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1229956809615000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-1311932709040285414097 : Int) * 1 < (0 : Int) * 1229956809615000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G032082P01AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G032082P01AtanPositive.lo = N3.frac (12056047378331472515416597938831235521130982391084791482370280583770832036344383622484189577687555812115312359009975677424783661958117350982439660555982399050081159900712935859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e9de02715beee0e3
  have hBridge10 : q11EdgeS005G032082P01AtanPositive.hi = N3.frac (12056047378345675435392547042196890052704537193225459937661069568329387824776805695484611627575198236122500898221553396234924453843419187281696342671781697078624841170656157261) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e0bd2b62d39d43e0
  have hBridge11 : (-q11EdgeS005G032082P01AtanPositive.hi) = N3.frac (-12056047378345675435392547042196890052704537193225459937661069568329387824776805695484611627575198236122500898221553396234924453843419187281696342671781697078624841170656157261) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (12056047378345675435392547042196890052704537193225459937661069568329387824776805695484611627575198236122500898221553396234924453843419187281696342671781697078624841170656157261) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)))
  have hInt12 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : (-899001361247 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (-12056047378345675435392547042196890052704537193225459937661069568329387824776805695484611627575198236122500898221553396234924453843419187281696342671781697078624841170656157261 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 9325717412902386414270208952188794881947762188608671236110241141223612488336581359342405354604221795066229491580656614680655542996067398418067379409784452822387123960848318464 rfl
  have hInt14 : (-12056047378345675435392547042196890052704537193225459937661069568329387824776805695484611627575198236122500898221553396234924453843419187281696342671781697078624841170656157261 : Int) * 1099511627776 < ((-899001361247 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 5419270580365784639204204037171125499212101907792314108117244826365422197568275173129284776277813480819939577071937725180363589114873354590650973116559739177612876039151681535 rfl
  have hBridge15 : (rdn (-q11EdgeS005G032082P01AtanPositive.hi)) = N3.frac (-899001361247) 1099511627776 := root129_rdn_cert (-899001361247 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G032082P01AtanPositive.lo) = N3.frac (-12056047378331472515416597938831235521130982391084791482370280583770832036344383622484189577687555812115312359009975677424783661958117350982439660555982399050081159900712935859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (12056047378331472515416597938831235521130982391084791482370280583770832036344383622484189577687555812115312359009975677424783661958117350982439660555982399050081159900712935859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)))
  have hInt17 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((-899001361245 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (-12056047378331472515416597938831235521130982391084791482370280583770832036344383622484189577687555812115312359009975677424783661958117350982439660555982399050081159900712935859 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 10197005081562280772894290104938901677215880697718561723190558900674042661398073233835114750900437993033481696998778256365510329362725057396822929565650964656981350771029180415 rfl
  have hInt19 : (-12056047378331472515416597938831235521130982391084791482370280583770832036344383622484189577687555812115312359009975677424783661958117350982439660555982399050081159900712935859 : Int) * 1099511627776 ≤ (-899001361245 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 4547982911705890280580122884421018703943983398682423621036927066914992024506783298636575379981597282852687371653816083495508802748215695611895422960693227343018649228970819584 rfl
  have hBridge20 : (rup (-q11EdgeS005G032082P01AtanPositive.lo)) = N3.frac (-899001361245) 1099511627776 := root129_rup_cert (-899001361245 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G032082P01AtanValue.lo = N3.frac (-899001361247) (1099511627776) := by simp only [q11EdgeS005G032082P01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G032082P01AtanValue.hi = N3.frac (-899001361245) (1099511627776) := by simp only [q11EdgeS005G032082P01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-899001361247 : Int) * 1099511627776 = (-899001361247 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G032082P01AtanPositive.hi)) = q11EdgeS005G032082P01AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-899001361245 : Int) * 1099511627776 = (-899001361245 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G032082P01AtanPositive.lo)) = q11EdgeS005G032082P01AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G032082P01 : EV := ⟨⟨((89421688139 : Rat) / 274877906944), ((357686752599 : Rat) / 1099511627776)⟩, ⟨((-1114164584363 : Rat) / 2199023255552), ((-1114164584177 : Rat) / 2199023255552)⟩, ⟨((-899001361247 : Rat) / 1099511627776), ((-899001361245 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G032082P01AtU_exact : edge q11EdgeS005G032082P01U q11EdgeS005G032082Y = q11EdgeS005G032082P01 := by
  refine q11Edge082_exact q11EdgeS005G032082P01U q11EdgeS005G032082Y q11EdgeS005G032082P01LogArgument q11EdgeS005G032082P01AtanArgument q11EdgeS005G032082P01LogValue q11EdgeS005G032082P01AtanValue q11EdgeS005G032082P01
    q11EdgeS005G032082P01LogArgument_exact q11EdgeS005G032082P01AtanArgument_exact q11EdgeS005G032082P01LogValue_exact q11EdgeS005G032082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G032082P01U = N3.frac (-1311932709040285414097) (2984753825286148922500) := by simp only [q11EdgeS005G032082P01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (-1311932709040285414097 : Int) * 1 < (0 : Int) * 2984753825286148922500 := by decide +kernel
  have hBridge19 : q11EdgeS005G032082P01U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (5213543799626461 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 5213543799626461 ≤ (2148396174000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G032082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G032082P01LogValue.lo = N3.frac (-1114164584363) (1099511627776) := by simp only [q11EdgeS005G032082P01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G032082P01LogValue.hi = N3.frac (-1114164584177) (1099511627776) := by simp only [q11EdgeS005G032082P01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (-1114164584363 : Int) * (2199023255552 : Int) = (-1114164584363 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082P01LogValue.lo) = N3.frac (-1114164584363) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (-1114164584177 : Int) * (2199023255552 : Int) = (-1114164584177 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082P01LogValue.hi) = N3.frac (-1114164584177) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G032082P01AtanValue.lo = N3.frac (-899001361247) (1099511627776) := by simp only [q11EdgeS005G032082P01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G032082P01AtanValue.hi = N3.frac (-899001361245) (1099511627776) := by simp only [q11EdgeS005G032082P01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((-1114164584177 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-3313187839729 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082P01LogValue.hi) - (1 : Rat)) = N3.frac (-3313187839729) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (2984753825286148922500 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (6563543073902032621528646942720000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-1311932709040285414097 : Int) * (-3313187839729 : Int) * (6563543073902032621528646942720000 : Int) = (4346679498134997939965627633259713 : Int) * 2984753825286148922500 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G032082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082P01LogValue.hi) - (1 : Rat))) = N3.frac (4346679498134997939965627633259713) (6563543073902032621528646942720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (5213543799626461 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (44784000231318454022438912 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (2148396174000000 : Int) * (-899001361247 : Int) * (44784000231318454022438912 : Int) = (-15089149100967552101390625 : Int) * 5213543799626461 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G032082Y * q11EdgeS005G032082P01AtanValue.lo) = N3.frac (-15089149100967552101390625) (44784000231318454022438912) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (6563543073902032621528646942720000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (44784000231318454022438912 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (6563543073902032621528646942720000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((4346679498134997939965627633259713 : Int) * 44784000231318454022438912 + (-15089149100967552101390625 : Int) * 6563543073902032621528646942720000) * (6563543073902032621528646942720000 : Int) = (2135213805897193503985817633259713 : Int) * 6563543073902032621528646942720000 * 44784000231318454022438912 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G032082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G032082Y * q11EdgeS005G032082P01AtanValue.lo)) = N3.frac (2135213805897193503985817633259713) (6563543073902032621528646942720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((-1114164584363 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-3313187839915 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082P01LogValue.lo) - (1 : Rat)) = N3.frac (-3313187839915) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (2984753825286148922500 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (1312708614780406524305729388544000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-1311932709040285414097 : Int) * (-3313187839915 : Int) * (1312708614780406524305729388544000 : Int) = (869335899675803484769424144056351 : Int) * 2984753825286148922500 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G032082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082P01LogValue.lo) - (1 : Rat))) = N3.frac (869335899675803484769424144056351) (1312708614780406524305729388544000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (5213543799626461 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (3444923094716804155572224 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (2148396174000000 : Int) * (-899001361245 : Int) * (3444923094716804155572224 : Int) = (-1160703776994921800859375 : Int) * 5213543799626461 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G032082Y * q11EdgeS005G032082P01AtanValue.hi) = N3.frac (-1160703776994921800859375) (3444923094716804155572224) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1312708614780406524305729388544000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (3444923094716804155572224 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1312708614780406524305729388544000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((869335899675803484769424144056351 : Int) * 3444923094716804155572224 + (-1160703776994921800859375 : Int) * 1312708614780406524305729388544000) * (1312708614780406524305729388544000 : Int) = (427042761229226563021154144056351 : Int) * 1312708614780406524305729388544000 * 3444923094716804155572224 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G032082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G032082Y * q11EdgeS005G032082P01AtanValue.hi)) = N3.frac (427042761229226563021154144056351) (1312708614780406524305729388544000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (6563543073902032621528646942720000 : Nat) := by decide +kernel
  have hInt79 : (357686752556 : Int) * 6563543073902032621528646942720000 ≤ (2135213805897193503985817633259713 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (2135213805897193503985817633259713 : Int) * 1099511627776 < ((357686752556 : Int)+1) * 6563543073902032621528646942720000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G032082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G032082Y * q11EdgeS005G032082P01AtanValue.lo))) = N3.frac (357686752556) 1099511627776 := root129_rdn_cert (357686752556 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1312708614780406524305729388544000 : Nat) := by decide +kernel
  have hInt83 : ((357686752599 : Int)-1) * 1312708614780406524305729388544000 < (427042761229226563021154144056351 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (427042761229226563021154144056351 : Int) * 1099511627776 ≤ (357686752599 : Int) * 1312708614780406524305729388544000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G032082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G032082Y * q11EdgeS005G032082P01AtanValue.hi))) = N3.frac (357686752599) 1099511627776 := root129_rup_cert (357686752599 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G032082P01.g.lo = N3.frac (89421688139) (274877906944) := by simp only [q11EdgeS005G032082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (357686752556 : Int) * 274877906944 = (89421688139 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G032082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G032082Y * q11EdgeS005G032082P01AtanValue.lo))) = q11EdgeS005G032082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G032082P01.g.hi = N3.frac (357686752599) (1099511627776) := by simp only [q11EdgeS005G032082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (357686752599 : Int) * 1099511627776 = (357686752599 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G032082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G032082Y * q11EdgeS005G032082P01AtanValue.hi))) = q11EdgeS005G032082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G032082P01.l.lo = N3.frac (-1114164584363) (2199023255552) := by simp only [q11EdgeS005G032082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (-1114164584363 : Int) * 2199023255552 = (-1114164584363 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082P01LogValue.lo) = q11EdgeS005G032082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G032082P01.l.hi = N3.frac (-1114164584177) (2199023255552) := by simp only [q11EdgeS005G032082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (-1114164584177 : Int) * 2199023255552 = (-1114164584177 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082P01LogValue.hi) = q11EdgeS005G032082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G032082P01.a.lo = N3.frac (-899001361247) (1099511627776) := by simp only [q11EdgeS005G032082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-899001361247 : Int) * 1099511627776 = (-899001361247 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G032082P01AtanValue.lo = q11EdgeS005G032082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G032082P01.a.hi = N3.frac (-899001361245) (1099511627776) := by simp only [q11EdgeS005G032082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-899001361245 : Int) * 1099511627776 = (-899001361245 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G032082P01AtanValue.hi = q11EdgeS005G032082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G032082P01_exact : edge (q11EdgeS005G032082X - pinnedEdge 1) q11EdgeS005G032082Y = q11EdgeS005G032082P01 := by
  rw [q11EdgeS005G032082P01U_exact]
  exact q11EdgeS005G032082P01AtU_exact

end Li2Lean.P0.Q11Data
end
