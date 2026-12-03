/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S005G011.Coordinates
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

def q11EdgeS005G011082P01U : Rat := ((201498357892430626487 : Rat) / 376942863875798502500)
def q11EdgeS005G011082P01LogArgument : Rat := ((221435251897576517081193849309979305961169 : Rat) / 142085922626888759653948331981242506250000)
def q11EdgeS005G011082P01AtanArgument : Rat := ((201498357892430626487 : Rat) / 425245415806250000000)
theorem q11EdgeS005G011082P01U_exact : q11EdgeS005G011082X - pinnedEdge 1 = q11EdgeS005G011082P01U := by
  have hBridge1 : q11EdgeS005G011082X = N3.frac (685703863691710129849) (753885727751597005000) := by simp only [q11EdgeS005G011082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (753885727751597005000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (376942863875798502500 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((685703863691710129849 : Int) * 32 - (12 : Int) * 753885727751597005000) * (376942863875798502500 : Int) = (201498357892430626487 : Int) * 753885727751597005000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G011082X - pinnedEdge 1) = N3.frac (201498357892430626487) (376942863875798502500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G011082P01U = N3.frac (201498357892430626487) (376942863875798502500) := by simp only [q11EdgeS005G011082P01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (376942863875798502500 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (376942863875798502500 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (201498357892430626487 : Int) * 376942863875798502500 = (201498357892430626487 : Int) * 376942863875798502500 := by decide +kernel
  have hBridge12 : (q11EdgeS005G011082X - pinnedEdge 1) = q11EdgeS005G011082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G011082P01LogArgument_exact : q11EdgeS005G011082P01U ^ 2 + q11EdgeS005G011082Y ^ 2 = q11EdgeS005G011082P01LogArgument := by
  have hBridge1 : q11EdgeS005G011082P01U = N3.frac (201498357892430626487) (376942863875798502500) := by simp only [q11EdgeS005G011082P01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (376942863875798502500 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (376942863875798502500 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (142085922626888759653948331981242506250000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (201498357892430626487 : Int) * (201498357892430626487 : Int) * (142085922626888759653948331981242506250000 : Int) = (40601588233346059743654786809979305961169 : Int) * 376942863875798502500 * 376942863875798502500 := by decide +kernel
  have hBridge6 : (q11EdgeS005G011082P01U * q11EdgeS005G011082P01U) = N3.frac (40601588233346059743654786809979305961169) (142085922626888759653948331981242506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082P01U ^ 2) = (q11EdgeS005G011082P01U * q11EdgeS005G011082P01U) := pow_two q11EdgeS005G011082P01U
  have hBridge8 : (q11EdgeS005G011082P01U ^ 2) = N3.frac (40601588233346059743654786809979305961169) (142085922626888759653948331981242506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G011082Y = N3.frac (170098166322500000) (150777145550319401) := by simp only [q11EdgeS005G011082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (150777145550319401 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (150777145550319401 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (22733747620302201544631733116998801 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (170098166322500000 : Int) * (170098166322500000 : Int) * (22733747620302201544631733116998801 : Int) = (28933386186276873174006250000000000 : Int) * 150777145550319401 * 150777145550319401 := by decide +kernel
  have hBridge14 : (q11EdgeS005G011082Y * q11EdgeS005G011082Y) = N3.frac (28933386186276873174006250000000000) (22733747620302201544631733116998801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G011082Y ^ 2) = (q11EdgeS005G011082Y * q11EdgeS005G011082Y) := pow_two q11EdgeS005G011082Y
  have hBridge16 : (q11EdgeS005G011082Y ^ 2) = N3.frac (28933386186276873174006250000000000) (22733747620302201544631733116998801) := hBridge15.trans hBridge14
  have hInt17 : (142085922626888759653948331981242506250000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (22733747620302201544631733116998801 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (142085922626888759653948331981242506250000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((40601588233346059743654786809979305961169 : Int) * 22733747620302201544631733116998801 + (28933386186276873174006250000000000 : Int) * 142085922626888759653948331981242506250000) * (142085922626888759653948331981242506250000 : Int) = (221435251897576517081193849309979305961169 : Int) * 142085922626888759653948331981242506250000 * 22733747620302201544631733116998801 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G011082P01U ^ 2) + (q11EdgeS005G011082Y ^ 2)) = N3.frac (221435251897576517081193849309979305961169) (142085922626888759653948331981242506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G011082P01LogArgument = N3.frac (221435251897576517081193849309979305961169) (142085922626888759653948331981242506250000) := by simp only [q11EdgeS005G011082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (142085922626888759653948331981242506250000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (142085922626888759653948331981242506250000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (221435251897576517081193849309979305961169 : Int) * 142085922626888759653948331981242506250000 = (221435251897576517081193849309979305961169 : Int) * 142085922626888759653948331981242506250000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G011082P01U ^ 2) + (q11EdgeS005G011082Y ^ 2)) = q11EdgeS005G011082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G011082P01AtanArgument_exact : q11EdgeS005G011082P01U / q11EdgeS005G011082Y = q11EdgeS005G011082P01AtanArgument := by
  have hBridge1 : q11EdgeS005G011082P01U = N3.frac (201498357892430626487) (376942863875798502500) := by simp only [q11EdgeS005G011082P01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G011082Y = N3.frac (170098166322500000) (150777145550319401) := by simp only [q11EdgeS005G011082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (376942863875798502500 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (150777145550319401 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (425245415806250000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (170098166322500000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (201498357892430626487 : Int) * 150777145550319401 * (425245415806250000000 : Int) = (201498357892430626487 : Int) * 376942863875798502500 * (170098166322500000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G011082P01U / q11EdgeS005G011082Y) = N3.frac (201498357892430626487) (425245415806250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G011082P01AtanArgument = N3.frac (201498357892430626487) (425245415806250000000) := by simp only [q11EdgeS005G011082P01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (425245415806250000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (425245415806250000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (201498357892430626487 : Int) * 425245415806250000000 = (201498357892430626487 : Int) * 425245415806250000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G011082P01U / q11EdgeS005G011082Y) = q11EdgeS005G011082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G011082P01LogK : Int := 1
def q11EdgeS005G011082P01LogDown : Rat := ((856772542133 : Rat) / 1099511627776)
def q11EdgeS005G011082P01LogUp : Rat := ((428386271067 : Rat) / 549755813888)
def q11EdgeS005G011082P01LogY : Rat := ((-242739085643 : Rat) / 1956284169909)
theorem q11EdgeS005G011082P01LogK_exact : logRed q11EdgeS005G011082P01LogArgument = q11EdgeS005G011082P01LogK := by
  have hBridge1 : q11EdgeS005G011082P01LogArgument = N3.frac (221435251897576517081193849309979305961169) (142085922626888759653948331981242506250000) := by simp only [q11EdgeS005G011082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (142085922626888759653948331981242506250000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (49526031574325037197235399732035458246929 : Int) * 221435251897576517081193849309979305961169 + (-77184347853702160598175400914864901468334 : Int) * 142085922626888759653948331981242506250000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G011082P01LogArgument.num = (221435251897576517081193849309979305961169 : Int) ∧ q11EdgeS005G011082P01LogArgument.den = (142085922626888759653948331981242506250000 : Nat) := N3.canonical hInt2 (49526031574325037197235399732035458246929) (-77184347853702160598175400914864901468334) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 221435251897576517081193849309979305961169 := by decide +kernel
  have hInt6 : (221435251897576517081193849309979305961169 : Nat) < 2 ^ (137 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 221435251897576517081193849309979305961169 = 137 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 142085922626888759653948331981242506250000 := by decide +kernel
  have hInt9 : (142085922626888759653948331981242506250000 : Nat) < 2 ^ (136 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 142085922626888759653948331981242506250000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (142085922626888759653948331981242506250000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (284171845253777519307896663962485012500000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (221435251897576517081193849309979305961169 : Int) * 1 * (284171845253777519307896663962485012500000 : Int) = (221435251897576517081193849309979305961169 : Int) * 142085922626888759653948331981242506250000 * (2 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G011082P01LogArgument / pow2z (1 : Int)) = N3.frac (221435251897576517081193849309979305961169) (284171845253777519307896663962485012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (284171845253777519307896663962485012500000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (221435251897576517081193849309979305961169 : Int) * 3 ≤ (4 : Int) * 284171845253777519307896663962485012500000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G011082P01LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (284171845253777519307896663962485012500000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 284171845253777519307896663962485012500000 ≤ (221435251897576517081193849309979305961169 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G011082P01LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (137 : Int) - 136 = 1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G011082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G011082P01LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 221435251897576517081193849309979305961169 : Int) - (Nat.log2 142085922626888759653948331981242506250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G011082P01LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS005G011082P01LogDown_exact : rdn (q11EdgeS005G011082P01LogArgument / pow2z q11EdgeS005G011082P01LogK) = q11EdgeS005G011082P01LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G011082P01LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G011082P01LogK]
  have hBridge8 : pow2z q11EdgeS005G011082P01LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G011082P01LogArgument = N3.frac (221435251897576517081193849309979305961169) (142085922626888759653948331981242506250000) := by simp only [q11EdgeS005G011082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (142085922626888759653948331981242506250000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (284171845253777519307896663962485012500000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (221435251897576517081193849309979305961169 : Int) * 1 * (284171845253777519307896663962485012500000 : Int) = (221435251897576517081193849309979305961169 : Int) * 142085922626888759653948331981242506250000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G011082P01LogArgument / pow2z q11EdgeS005G011082P01LogK) = N3.frac (221435251897576517081193849309979305961169) (284171845253777519307896663962485012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (284171845253777519307896663962485012500000 : Nat) := by decide +kernel
  have hInt17 : (856772542133 : Int) * 284171845253777519307896663962485012500000 ≤ (221435251897576517081193849309979305961169 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (221435251897576517081193849309979305961169 : Int) * 1099511627776 < ((856772542133 : Int)+1) * 284171845253777519307896663962485012500000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G011082P01LogArgument / pow2z q11EdgeS005G011082P01LogK)) = N3.frac (856772542133) 1099511627776 := root129_rdn_cert (856772542133 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G011082P01LogDown = N3.frac (856772542133) (1099511627776) := by simp only [q11EdgeS005G011082P01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (856772542133 : Int) * 1099511627776 = (856772542133 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G011082P01LogArgument / pow2z q11EdgeS005G011082P01LogK)) = q11EdgeS005G011082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G011082P01LogUp_exact : rup (q11EdgeS005G011082P01LogArgument / pow2z q11EdgeS005G011082P01LogK) = q11EdgeS005G011082P01LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G011082P01LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G011082P01LogK]
  have hBridge8 : pow2z q11EdgeS005G011082P01LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G011082P01LogArgument = N3.frac (221435251897576517081193849309979305961169) (142085922626888759653948331981242506250000) := by simp only [q11EdgeS005G011082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (142085922626888759653948331981242506250000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (284171845253777519307896663962485012500000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (221435251897576517081193849309979305961169 : Int) * 1 * (284171845253777519307896663962485012500000 : Int) = (221435251897576517081193849309979305961169 : Int) * 142085922626888759653948331981242506250000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G011082P01LogArgument / pow2z q11EdgeS005G011082P01LogK) = N3.frac (221435251897576517081193849309979305961169) (284171845253777519307896663962485012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (284171845253777519307896663962485012500000 : Nat) := by decide +kernel
  have hInt17 : ((856772542134 : Int)-1) * 284171845253777519307896663962485012500000 < (221435251897576517081193849309979305961169 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (221435251897576517081193849309979305961169 : Int) * 1099511627776 ≤ (856772542134 : Int) * 284171845253777519307896663962485012500000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G011082P01LogArgument / pow2z q11EdgeS005G011082P01LogK)) = N3.frac (856772542134) 1099511627776 := root129_rup_cert (856772542134 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G011082P01LogUp = N3.frac (428386271067) (549755813888) := by simp only [q11EdgeS005G011082P01LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (856772542134 : Int) * 549755813888 = (428386271067 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G011082P01LogArgument / pow2z q11EdgeS005G011082P01LogK)) = q11EdgeS005G011082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G011082P01LogY_exact : logCoordinate q11EdgeS005G011082P01LogDown = q11EdgeS005G011082P01LogY := by
  have hBridge1 : q11EdgeS005G011082P01LogDown = N3.frac (856772542133) (1099511627776) := by simp only [q11EdgeS005G011082P01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((856772542133 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-242739085643 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G011082P01LogDown - (1 : Rat)) = N3.frac (-242739085643) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((856772542133 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1956284169909 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G011082P01LogDown + (1 : Rat)) = N3.frac (1956284169909) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1956284169909 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1956284169909 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-242739085643 : Int) * 1099511627776 * (1956284169909 : Int) = (-242739085643 : Int) * 1099511627776 * (1956284169909 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G011082P01LogDown - (1 : Rat)) / (q11EdgeS005G011082P01LogDown + (1 : Rat))) = N3.frac (-242739085643) (1956284169909) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G011082P01LogDown = ((q11EdgeS005G011082P01LogDown - (1 : Rat)) / (q11EdgeS005G011082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G011082P01LogDown = N3.frac (-242739085643) (1956284169909) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G011082P01LogY = N3.frac (-242739085643) (1956284169909) := by simp only [q11EdgeS005G011082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1956284169909 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1956284169909 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-242739085643 : Int) * 1956284169909 = (-242739085643 : Int) * 1956284169909 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G011082P01LogDown = q11EdgeS005G011082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G011082P01LogH0 : Rat := ((105901651295162561585374364916082951075360696513629541396229424212292866102358778497525169367216675902123892633662787683585124 : Rat) / 105355904862992459312384800492391096467286128090660479712030434548662712814357808995892032819462608695832760955015379079159795)
def q11EdgeS005G011082P01LogH1 : Rat := ((9262142998440498267476109288881672084502767866673095633987478149451880318048393433646041110287512121 : Rat) / 27529289324489565813772694737326631708478687704005482790733354448340074606729364163765309068082245195)
def q11EdgeS005G011082P01LogH2 : Rat := ((1454683140634141467922865303025992439597135161768084205651640700880791699744 : Rat) / 7193348789486438389884140425219927366247828095686040299939376982273104778595)
def q11EdgeS005G011082P01LogH3 : Rat := ((54354268596031554550269971419585918108747644486445 : Rat) / 375921559015148492956128944459884188929651196903999)
def q11EdgeS005G011082P01LogH4 : Rat := ((1578808357818192377417116 : Rat) / 14032508429267332330583697)
def q11EdgeS005G011082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G011082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G011082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G011082P01LogP1 : Rat := ((58922263698799688723449 : Rat) / 3827047753436545181068281)
def q11EdgeS005G011082P01LogP2 : Rat := ((3471833159390887574883397450163215491202455601 : Rat) / 14646294507083707517771257576359124244012384294961)
def q11EdgeS005G011082P01LogP3 : Rat := ((204568268935866728572812473591819375814174811420115865707577790087849 : Rat) / 56052068489504714726369925391324109347385673472878236103423716744985232041)
def q11EdgeS005G011082P01LogP4 : Rat := ((12053625486646112168995342748303626657962877745299710340919336667891693761686818452376271201 : Rat) / 214513942788230382964462556394752974351781982109133632135584580116935646286202837639729681049991521)
def q11EdgeS005G011082P01LogP5 : Rat := ((710226899450734947206378685986281082309448280515848632605635811615194278458998451992040675096396159415346312092249 : Rat) / 820955102828512669966634809031618933511320478628523218535302087392176982969021888279678177813994353474021513935184772045401)
def q11EdgeS005G011082P01LogP6 : Rat := ((41848176655417096361779252872526712522332605565686449390879201185164041679695501628601819166132378193121802118834546274374102555137446801 : Rat) / 3141834381952127351941042641723652875734355751246388641494837578529870750965019166992030220152303214726626833808919118544458032607964671182613025681)
theorem q11EdgeS005G011082P01LogH6_exact : hsum (q11EdgeS005G011082P01LogY ^ 2) 6 0 = q11EdgeS005G011082P01LogH6 := by
  have hBridge1 : q11EdgeS005G011082P01LogY = N3.frac (-242739085643) (1956284169909) := by simp only [q11EdgeS005G011082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1956284169909 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1956284169909 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3827047753436545181068281 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-242739085643 : Int) * (-242739085643 : Int) * (3827047753436545181068281 : Int) = (58922263698799688723449 : Int) * 1956284169909 * 1956284169909 := by decide +kernel
  have hBridge6 : (q11EdgeS005G011082P01LogY * q11EdgeS005G011082P01LogY) = N3.frac (58922263698799688723449) (3827047753436545181068281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082P01LogY ^ 2) = (q11EdgeS005G011082P01LogY * q11EdgeS005G011082P01LogY) := pow_two q11EdgeS005G011082P01LogY
  have hBridge8 : (q11EdgeS005G011082P01LogY ^ 2) = N3.frac (58922263698799688723449) (3827047753436545181068281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G011082P01LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G011082P01LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G011082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G011082P01LogH5_exact : hsum (q11EdgeS005G011082P01LogY ^ 2) 5 1 = q11EdgeS005G011082P01LogH5 := by
  have hBridge1 : q11EdgeS005G011082P01LogY = N3.frac (-242739085643) (1956284169909) := by simp only [q11EdgeS005G011082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1956284169909 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1956284169909 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3827047753436545181068281 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-242739085643 : Int) * (-242739085643 : Int) * (3827047753436545181068281 : Int) = (58922263698799688723449 : Int) * 1956284169909 * 1956284169909 := by decide +kernel
  have hBridge6 : (q11EdgeS005G011082P01LogY * q11EdgeS005G011082P01LogY) = N3.frac (58922263698799688723449) (3827047753436545181068281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082P01LogY ^ 2) = (q11EdgeS005G011082P01LogY * q11EdgeS005G011082P01LogY) := pow_two q11EdgeS005G011082P01LogY
  have hBridge8 : (q11EdgeS005G011082P01LogY ^ 2) = N3.frac (58922263698799688723449) (3827047753436545181068281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G011082P01LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G011082P01LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G011082P01LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G011082P01LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3827047753436545181068281 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (58922263698799688723449 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3827047753436545181068281 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G011082P01LogY ^ 2) * q11EdgeS005G011082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G011082P01LogY ^ 2) * q11EdgeS005G011082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G011082P01LogY ^ 2) * q11EdgeS005G011082P01LogH6)) = q11EdgeS005G011082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G011082P01LogY ^ 2) 5 0 q11EdgeS005G011082P01LogH6 q11EdgeS005G011082P01LogH5 q11EdgeS005G011082P01LogH6_exact hBridge32
theorem q11EdgeS005G011082P01LogH4_exact : hsum (q11EdgeS005G011082P01LogY ^ 2) 4 2 = q11EdgeS005G011082P01LogH4 := by
  have hBridge1 : q11EdgeS005G011082P01LogY = N3.frac (-242739085643) (1956284169909) := by simp only [q11EdgeS005G011082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1956284169909 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1956284169909 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3827047753436545181068281 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-242739085643 : Int) * (-242739085643 : Int) * (3827047753436545181068281 : Int) = (58922263698799688723449 : Int) * 1956284169909 * 1956284169909 := by decide +kernel
  have hBridge6 : (q11EdgeS005G011082P01LogY * q11EdgeS005G011082P01LogY) = N3.frac (58922263698799688723449) (3827047753436545181068281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082P01LogY ^ 2) = (q11EdgeS005G011082P01LogY * q11EdgeS005G011082P01LogY) := pow_two q11EdgeS005G011082P01LogY
  have hBridge8 : (q11EdgeS005G011082P01LogY ^ 2) = N3.frac (58922263698799688723449) (3827047753436545181068281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G011082P01LogH4 = N3.frac (1578808357818192377417116) (14032508429267332330583697) := by simp only [q11EdgeS005G011082P01LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G011082P01LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G011082P01LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3827047753436545181068281 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (42097525287801996991751091 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (58922263698799688723449 : Int) * (1 : Int) * (42097525287801996991751091 : Int) = (58922263698799688723449 : Int) * 3827047753436545181068281 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G011082P01LogY ^ 2) * q11EdgeS005G011082P01LogH5) = N3.frac (58922263698799688723449) (42097525287801996991751091) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (42097525287801996991751091 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (14032508429267332330583697 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 42097525287801996991751091 + (58922263698799688723449 : Int) * 9) * (14032508429267332330583697 : Int) = (1578808357818192377417116 : Int) * 9 * 42097525287801996991751091 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G011082P01LogY ^ 2) * q11EdgeS005G011082P01LogH5)) = N3.frac (1578808357818192377417116) (14032508429267332330583697) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (14032508429267332330583697 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (14032508429267332330583697 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1578808357818192377417116 : Int) * 14032508429267332330583697 = (1578808357818192377417116 : Int) * 14032508429267332330583697 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G011082P01LogY ^ 2) * q11EdgeS005G011082P01LogH5)) = q11EdgeS005G011082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G011082P01LogY ^ 2) 4 1 q11EdgeS005G011082P01LogH5 q11EdgeS005G011082P01LogH4 q11EdgeS005G011082P01LogH5_exact hBridge32
theorem q11EdgeS005G011082P01LogH3_exact : hsum (q11EdgeS005G011082P01LogY ^ 2) 3 3 = q11EdgeS005G011082P01LogH3 := by
  have hBridge1 : q11EdgeS005G011082P01LogY = N3.frac (-242739085643) (1956284169909) := by simp only [q11EdgeS005G011082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1956284169909 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1956284169909 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3827047753436545181068281 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-242739085643 : Int) * (-242739085643 : Int) * (3827047753436545181068281 : Int) = (58922263698799688723449 : Int) * 1956284169909 * 1956284169909 := by decide +kernel
  have hBridge6 : (q11EdgeS005G011082P01LogY * q11EdgeS005G011082P01LogY) = N3.frac (58922263698799688723449) (3827047753436545181068281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082P01LogY ^ 2) = (q11EdgeS005G011082P01LogY * q11EdgeS005G011082P01LogY) := pow_two q11EdgeS005G011082P01LogY
  have hBridge8 : (q11EdgeS005G011082P01LogY ^ 2) = N3.frac (58922263698799688723449) (3827047753436545181068281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G011082P01LogH3 = N3.frac (54354268596031554550269971419585918108747644486445) (375921559015148492956128944459884188929651196903999) := by simp only [q11EdgeS005G011082P01LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G011082P01LogH4 = N3.frac (1578808357818192377417116) (14032508429267332330583697) := by simp only [q11EdgeS005G011082P01LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3827047753436545181068281 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (14032508429267332330583697 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (53703079859306927565161277779983455561378742414857 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (58922263698799688723449 : Int) * (1578808357818192377417116 : Int) * (53703079859306927565161277779983455561378742414857 : Int) = (93026962389232426444099091371780363909843153084 : Int) * 3827047753436545181068281 * 14032508429267332330583697 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G011082P01LogY ^ 2) * q11EdgeS005G011082P01LogH4) = N3.frac (93026962389232426444099091371780363909843153084) (53703079859306927565161277779983455561378742414857) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (53703079859306927565161277779983455561378742414857 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (375921559015148492956128944459884188929651196903999 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 53703079859306927565161277779983455561378742414857 + (93026962389232426444099091371780363909843153084 : Int) * 7) * (375921559015148492956128944459884188929651196903999 : Int) = (54354268596031554550269971419585918108747644486445 : Int) * 7 * 53703079859306927565161277779983455561378742414857 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G011082P01LogY ^ 2) * q11EdgeS005G011082P01LogH4)) = N3.frac (54354268596031554550269971419585918108747644486445) (375921559015148492956128944459884188929651196903999) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (375921559015148492956128944459884188929651196903999 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (375921559015148492956128944459884188929651196903999 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (54354268596031554550269971419585918108747644486445 : Int) * 375921559015148492956128944459884188929651196903999 = (54354268596031554550269971419585918108747644486445 : Int) * 375921559015148492956128944459884188929651196903999 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G011082P01LogY ^ 2) * q11EdgeS005G011082P01LogH4)) = q11EdgeS005G011082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G011082P01LogY ^ 2) 3 2 q11EdgeS005G011082P01LogH4 q11EdgeS005G011082P01LogH3 q11EdgeS005G011082P01LogH4_exact hBridge32
theorem q11EdgeS005G011082P01LogH2_exact : hsum (q11EdgeS005G011082P01LogY ^ 2) 2 4 = q11EdgeS005G011082P01LogH2 := by
  have hBridge1 : q11EdgeS005G011082P01LogY = N3.frac (-242739085643) (1956284169909) := by simp only [q11EdgeS005G011082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1956284169909 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1956284169909 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3827047753436545181068281 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-242739085643 : Int) * (-242739085643 : Int) * (3827047753436545181068281 : Int) = (58922263698799688723449 : Int) * 1956284169909 * 1956284169909 := by decide +kernel
  have hBridge6 : (q11EdgeS005G011082P01LogY * q11EdgeS005G011082P01LogY) = N3.frac (58922263698799688723449) (3827047753436545181068281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082P01LogY ^ 2) = (q11EdgeS005G011082P01LogY * q11EdgeS005G011082P01LogY) := pow_two q11EdgeS005G011082P01LogY
  have hBridge8 : (q11EdgeS005G011082P01LogY ^ 2) = N3.frac (58922263698799688723449) (3827047753436545181068281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G011082P01LogH2 = N3.frac (1454683140634141467922865303025992439597135161768084205651640700880791699744) (7193348789486438389884140425219927366247828095686040299939376982273104778595) := by simp only [q11EdgeS005G011082P01LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G011082P01LogH3 = N3.frac (54354268596031554550269971419585918108747644486445) (375921559015148492956128944459884188929651196903999) := by simp only [q11EdgeS005G011082P01LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3827047753436545181068281 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (375921559015148492956128944459884188929651196903999 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1438669757897287677976828085043985473249565619137208059987875396454620955719 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (58922263698799688723449 : Int) * (54354268596031554550269971419585918108747644486445 : Int) * (1438669757897287677976828085043985473249565619137208059987875396454620955719 : Int) = (3202676547370757989207443596401393269513908526175229132753060885234148805 : Int) * 3827047753436545181068281 * 375921559015148492956128944459884188929651196903999 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G011082P01LogY ^ 2) * q11EdgeS005G011082P01LogH3) = N3.frac (3202676547370757989207443596401393269513908526175229132753060885234148805) (1438669757897287677976828085043985473249565619137208059987875396454620955719) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1438669757897287677976828085043985473249565619137208059987875396454620955719 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (7193348789486438389884140425219927366247828095686040299939376982273104778595 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1438669757897287677976828085043985473249565619137208059987875396454620955719 + (3202676547370757989207443596401393269513908526175229132753060885234148805 : Int) * 5) * (7193348789486438389884140425219927366247828095686040299939376982273104778595 : Int) = (1454683140634141467922865303025992439597135161768084205651640700880791699744 : Int) * 5 * 1438669757897287677976828085043985473249565619137208059987875396454620955719 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G011082P01LogY ^ 2) * q11EdgeS005G011082P01LogH3)) = N3.frac (1454683140634141467922865303025992439597135161768084205651640700880791699744) (7193348789486438389884140425219927366247828095686040299939376982273104778595) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7193348789486438389884140425219927366247828095686040299939376982273104778595 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (7193348789486438389884140425219927366247828095686040299939376982273104778595 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1454683140634141467922865303025992439597135161768084205651640700880791699744 : Int) * 7193348789486438389884140425219927366247828095686040299939376982273104778595 = (1454683140634141467922865303025992439597135161768084205651640700880791699744 : Int) * 7193348789486438389884140425219927366247828095686040299939376982273104778595 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G011082P01LogY ^ 2) * q11EdgeS005G011082P01LogH3)) = q11EdgeS005G011082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G011082P01LogY ^ 2) 2 3 q11EdgeS005G011082P01LogH3 q11EdgeS005G011082P01LogH2 q11EdgeS005G011082P01LogH3_exact hBridge32
theorem q11EdgeS005G011082P01LogH1_exact : hsum (q11EdgeS005G011082P01LogY ^ 2) 1 5 = q11EdgeS005G011082P01LogH1 := by
  have hBridge1 : q11EdgeS005G011082P01LogY = N3.frac (-242739085643) (1956284169909) := by simp only [q11EdgeS005G011082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1956284169909 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1956284169909 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3827047753436545181068281 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-242739085643 : Int) * (-242739085643 : Int) * (3827047753436545181068281 : Int) = (58922263698799688723449 : Int) * 1956284169909 * 1956284169909 := by decide +kernel
  have hBridge6 : (q11EdgeS005G011082P01LogY * q11EdgeS005G011082P01LogY) = N3.frac (58922263698799688723449) (3827047753436545181068281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082P01LogY ^ 2) = (q11EdgeS005G011082P01LogY * q11EdgeS005G011082P01LogY) := pow_two q11EdgeS005G011082P01LogY
  have hBridge8 : (q11EdgeS005G011082P01LogY ^ 2) = N3.frac (58922263698799688723449) (3827047753436545181068281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G011082P01LogH1 = N3.frac (9262142998440498267476109288881672084502767866673095633987478149451880318048393433646041110287512121) (27529289324489565813772694737326631708478687704005482790733354448340074606729364163765309068082245195) := by simp only [q11EdgeS005G011082P01LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G011082P01LogH2 = N3.frac (1454683140634141467922865303025992439597135161768084205651640700880791699744) (7193348789486438389884140425219927366247828095686040299939376982273104778595) := by simp only [q11EdgeS005G011082P01LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3827047753436545181068281 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (7193348789486438389884140425219927366247828095686040299939376982273104778595 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (27529289324489565813772694737326631708478687704005482790733354448340074606729364163765309068082245195 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (58922263698799688723449 : Int) * (1454683140634141467922865303025992439597135161768084205651640700880791699744 : Int) * (27529289324489565813772694737326631708478687704005482790733354448340074606729364163765309068082245195 : Int) = (85713223610642996218544376439461515009871965337934703743026666671855449138605379057604754260097056 : Int) * 3827047753436545181068281 * 7193348789486438389884140425219927366247828095686040299939376982273104778595 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G011082P01LogY ^ 2) * q11EdgeS005G011082P01LogH2) = N3.frac (85713223610642996218544376439461515009871965337934703743026666671855449138605379057604754260097056) (27529289324489565813772694737326631708478687704005482790733354448340074606729364163765309068082245195) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (27529289324489565813772694737326631708478687704005482790733354448340074606729364163765309068082245195 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (27529289324489565813772694737326631708478687704005482790733354448340074606729364163765309068082245195 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 27529289324489565813772694737326631708478687704005482790733354448340074606729364163765309068082245195 + (85713223610642996218544376439461515009871965337934703743026666671855449138605379057604754260097056 : Int) * 3) * (27529289324489565813772694737326631708478687704005482790733354448340074606729364163765309068082245195 : Int) = (9262142998440498267476109288881672084502767866673095633987478149451880318048393433646041110287512121 : Int) * 3 * 27529289324489565813772694737326631708478687704005482790733354448340074606729364163765309068082245195 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G011082P01LogY ^ 2) * q11EdgeS005G011082P01LogH2)) = N3.frac (9262142998440498267476109288881672084502767866673095633987478149451880318048393433646041110287512121) (27529289324489565813772694737326631708478687704005482790733354448340074606729364163765309068082245195) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (27529289324489565813772694737326631708478687704005482790733354448340074606729364163765309068082245195 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (27529289324489565813772694737326631708478687704005482790733354448340074606729364163765309068082245195 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (9262142998440498267476109288881672084502767866673095633987478149451880318048393433646041110287512121 : Int) * 27529289324489565813772694737326631708478687704005482790733354448340074606729364163765309068082245195 = (9262142998440498267476109288881672084502767866673095633987478149451880318048393433646041110287512121 : Int) * 27529289324489565813772694737326631708478687704005482790733354448340074606729364163765309068082245195 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G011082P01LogY ^ 2) * q11EdgeS005G011082P01LogH2)) = q11EdgeS005G011082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G011082P01LogY ^ 2) 1 4 q11EdgeS005G011082P01LogH2 q11EdgeS005G011082P01LogH1 q11EdgeS005G011082P01LogH2_exact hBridge32
theorem q11EdgeS005G011082P01LogH0_exact : hsum (q11EdgeS005G011082P01LogY ^ 2) 0 6 = q11EdgeS005G011082P01LogH0 := by
  have hBridge1 : q11EdgeS005G011082P01LogY = N3.frac (-242739085643) (1956284169909) := by simp only [q11EdgeS005G011082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1956284169909 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1956284169909 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3827047753436545181068281 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-242739085643 : Int) * (-242739085643 : Int) * (3827047753436545181068281 : Int) = (58922263698799688723449 : Int) * 1956284169909 * 1956284169909 := by decide +kernel
  have hBridge6 : (q11EdgeS005G011082P01LogY * q11EdgeS005G011082P01LogY) = N3.frac (58922263698799688723449) (3827047753436545181068281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082P01LogY ^ 2) = (q11EdgeS005G011082P01LogY * q11EdgeS005G011082P01LogY) := pow_two q11EdgeS005G011082P01LogY
  have hBridge8 : (q11EdgeS005G011082P01LogY ^ 2) = N3.frac (58922263698799688723449) (3827047753436545181068281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G011082P01LogH0 = N3.frac (105901651295162561585374364916082951075360696513629541396229424212292866102358778497525169367216675902123892633662787683585124) (105355904862992459312384800492391096467286128090660479712030434548662712814357808995892032819462608695832760955015379079159795) := by simp only [q11EdgeS005G011082P01LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G011082P01LogH1 = N3.frac (9262142998440498267476109288881672084502767866673095633987478149451880318048393433646041110287512121) (27529289324489565813772694737326631708478687704005482790733354448340074606729364163765309068082245195) := by simp only [q11EdgeS005G011082P01LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3827047753436545181068281 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (27529289324489565813772694737326631708478687704005482790733354448340074606729364163765309068082245195 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (105355904862992459312384800492391096467286128090660479712030434548662712814357808995892032819462608695832760955015379079159795 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (58922263698799688723449 : Int) * (9262142998440498267476109288881672084502767866673095633987478149451880318048393433646041110287512121 : Int) * (105355904862992459312384800492391096467286128090660479712030434548662712814357808995892032819462608695832760955015379079159795 : Int) = (545746432170102272989564423691854608074568422969061684198989663630153288000969501633136547754067206291131678647408604425329 : Int) * 3827047753436545181068281 * 27529289324489565813772694737326631708478687704005482790733354448340074606729364163765309068082245195 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G011082P01LogY ^ 2) * q11EdgeS005G011082P01LogH1) = N3.frac (545746432170102272989564423691854608074568422969061684198989663630153288000969501633136547754067206291131678647408604425329) (105355904862992459312384800492391096467286128090660479712030434548662712814357808995892032819462608695832760955015379079159795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (105355904862992459312384800492391096467286128090660479712030434548662712814357808995892032819462608695832760955015379079159795 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (105355904862992459312384800492391096467286128090660479712030434548662712814357808995892032819462608695832760955015379079159795 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 105355904862992459312384800492391096467286128090660479712030434548662712814357808995892032819462608695832760955015379079159795 + (545746432170102272989564423691854608074568422969061684198989663630153288000969501633136547754067206291131678647408604425329 : Int) * 1) * (105355904862992459312384800492391096467286128090660479712030434548662712814357808995892032819462608695832760955015379079159795 : Int) = (105901651295162561585374364916082951075360696513629541396229424212292866102358778497525169367216675902123892633662787683585124 : Int) * 1 * 105355904862992459312384800492391096467286128090660479712030434548662712814357808995892032819462608695832760955015379079159795 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G011082P01LogY ^ 2) * q11EdgeS005G011082P01LogH1)) = N3.frac (105901651295162561585374364916082951075360696513629541396229424212292866102358778497525169367216675902123892633662787683585124) (105355904862992459312384800492391096467286128090660479712030434548662712814357808995892032819462608695832760955015379079159795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (105355904862992459312384800492391096467286128090660479712030434548662712814357808995892032819462608695832760955015379079159795 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (105355904862992459312384800492391096467286128090660479712030434548662712814357808995892032819462608695832760955015379079159795 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (105901651295162561585374364916082951075360696513629541396229424212292866102358778497525169367216675902123892633662787683585124 : Int) * 105355904862992459312384800492391096467286128090660479712030434548662712814357808995892032819462608695832760955015379079159795 = (105901651295162561585374364916082951075360696513629541396229424212292866102358778497525169367216675902123892633662787683585124 : Int) * 105355904862992459312384800492391096467286128090660479712030434548662712814357808995892032819462608695832760955015379079159795 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G011082P01LogY ^ 2) * q11EdgeS005G011082P01LogH1)) = q11EdgeS005G011082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G011082P01LogY ^ 2) 0 5 q11EdgeS005G011082P01LogH1 q11EdgeS005G011082P01LogH0 q11EdgeS005G011082P01LogH1_exact hBridge32
theorem q11EdgeS005G011082P01LogP0_exact : (q11EdgeS005G011082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G011082P01LogP0 := by
  have hBridge1 : q11EdgeS005G011082P01LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G011082P01LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G011082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G011082P01LogP1_exact : (q11EdgeS005G011082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G011082P01LogP1 := by
  have hBridge1 : q11EdgeS005G011082P01LogP1 = N3.frac (58922263698799688723449) (3827047753436545181068281) := by simp only [q11EdgeS005G011082P01LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G011082P01LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G011082P01LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G011082P01LogY = N3.frac (-242739085643) (1956284169909) := by simp only [q11EdgeS005G011082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1956284169909 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1956284169909 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3827047753436545181068281 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-242739085643 : Int) * (-242739085643 : Int) * (3827047753436545181068281 : Int) = (58922263698799688723449 : Int) * 1956284169909 * 1956284169909 := by decide +kernel
  have hBridge8 : (q11EdgeS005G011082P01LogY * q11EdgeS005G011082P01LogY) = N3.frac (58922263698799688723449) (3827047753436545181068281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G011082P01LogY ^ 2) = (q11EdgeS005G011082P01LogY * q11EdgeS005G011082P01LogY) := pow_two q11EdgeS005G011082P01LogY
  have hBridge10 : (q11EdgeS005G011082P01LogY ^ 2) = N3.frac (58922263698799688723449) (3827047753436545181068281) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3827047753436545181068281 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3827047753436545181068281 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (58922263698799688723449 : Int) * (3827047753436545181068281 : Int) = (58922263698799688723449 : Int) * 1 * 3827047753436545181068281 := by decide +kernel
  have hBridge15 : (q11EdgeS005G011082P01LogP0 * (q11EdgeS005G011082P01LogY ^ 2)) = N3.frac (58922263698799688723449) (3827047753436545181068281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3827047753436545181068281 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3827047753436545181068281 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (58922263698799688723449 : Int) * 3827047753436545181068281 = (58922263698799688723449 : Int) * 3827047753436545181068281 := by decide +kernel
  have hBridge19 : (q11EdgeS005G011082P01LogP0 * (q11EdgeS005G011082P01LogY ^ 2)) = q11EdgeS005G011082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G011082P01LogY ^ 2) 0 q11EdgeS005G011082P01LogP0 q11EdgeS005G011082P01LogP1 q11EdgeS005G011082P01LogP0_exact hBridge19
theorem q11EdgeS005G011082P01LogP2_exact : (q11EdgeS005G011082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G011082P01LogP2 := by
  have hBridge1 : q11EdgeS005G011082P01LogP2 = N3.frac (3471833159390887574883397450163215491202455601) (14646294507083707517771257576359124244012384294961) := by simp only [q11EdgeS005G011082P01LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G011082P01LogP1 = N3.frac (58922263698799688723449) (3827047753436545181068281) := by simp only [q11EdgeS005G011082P01LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G011082P01LogY = N3.frac (-242739085643) (1956284169909) := by simp only [q11EdgeS005G011082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1956284169909 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1956284169909 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3827047753436545181068281 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-242739085643 : Int) * (-242739085643 : Int) * (3827047753436545181068281 : Int) = (58922263698799688723449 : Int) * 1956284169909 * 1956284169909 := by decide +kernel
  have hBridge8 : (q11EdgeS005G011082P01LogY * q11EdgeS005G011082P01LogY) = N3.frac (58922263698799688723449) (3827047753436545181068281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G011082P01LogY ^ 2) = (q11EdgeS005G011082P01LogY * q11EdgeS005G011082P01LogY) := pow_two q11EdgeS005G011082P01LogY
  have hBridge10 : (q11EdgeS005G011082P01LogY ^ 2) = N3.frac (58922263698799688723449) (3827047753436545181068281) := hBridge9.trans hBridge8
  have hInt11 : (3827047753436545181068281 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3827047753436545181068281 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (14646294507083707517771257576359124244012384294961 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (58922263698799688723449 : Int) * (58922263698799688723449 : Int) * (14646294507083707517771257576359124244012384294961 : Int) = (3471833159390887574883397450163215491202455601 : Int) * 3827047753436545181068281 * 3827047753436545181068281 := by decide +kernel
  have hBridge15 : (q11EdgeS005G011082P01LogP1 * (q11EdgeS005G011082P01LogY ^ 2)) = N3.frac (3471833159390887574883397450163215491202455601) (14646294507083707517771257576359124244012384294961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (14646294507083707517771257576359124244012384294961 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (14646294507083707517771257576359124244012384294961 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3471833159390887574883397450163215491202455601 : Int) * 14646294507083707517771257576359124244012384294961 = (3471833159390887574883397450163215491202455601 : Int) * 14646294507083707517771257576359124244012384294961 := by decide +kernel
  have hBridge19 : (q11EdgeS005G011082P01LogP1 * (q11EdgeS005G011082P01LogY ^ 2)) = q11EdgeS005G011082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G011082P01LogY ^ 2) 1 q11EdgeS005G011082P01LogP1 q11EdgeS005G011082P01LogP2 q11EdgeS005G011082P01LogP1_exact hBridge19
theorem q11EdgeS005G011082P01LogP3_exact : (q11EdgeS005G011082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G011082P01LogP3 := by
  have hBridge1 : q11EdgeS005G011082P01LogP3 = N3.frac (204568268935866728572812473591819375814174811420115865707577790087849) (56052068489504714726369925391324109347385673472878236103423716744985232041) := by simp only [q11EdgeS005G011082P01LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G011082P01LogP2 = N3.frac (3471833159390887574883397450163215491202455601) (14646294507083707517771257576359124244012384294961) := by simp only [q11EdgeS005G011082P01LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G011082P01LogY = N3.frac (-242739085643) (1956284169909) := by simp only [q11EdgeS005G011082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1956284169909 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1956284169909 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3827047753436545181068281 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-242739085643 : Int) * (-242739085643 : Int) * (3827047753436545181068281 : Int) = (58922263698799688723449 : Int) * 1956284169909 * 1956284169909 := by decide +kernel
  have hBridge8 : (q11EdgeS005G011082P01LogY * q11EdgeS005G011082P01LogY) = N3.frac (58922263698799688723449) (3827047753436545181068281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G011082P01LogY ^ 2) = (q11EdgeS005G011082P01LogY * q11EdgeS005G011082P01LogY) := pow_two q11EdgeS005G011082P01LogY
  have hBridge10 : (q11EdgeS005G011082P01LogY ^ 2) = N3.frac (58922263698799688723449) (3827047753436545181068281) := hBridge9.trans hBridge8
  have hInt11 : (14646294507083707517771257576359124244012384294961 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3827047753436545181068281 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (56052068489504714726369925391324109347385673472878236103423716744985232041 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3471833159390887574883397450163215491202455601 : Int) * (58922263698799688723449 : Int) * (56052068489504714726369925391324109347385673472878236103423716744985232041 : Int) = (204568268935866728572812473591819375814174811420115865707577790087849 : Int) * 14646294507083707517771257576359124244012384294961 * 3827047753436545181068281 := by decide +kernel
  have hBridge15 : (q11EdgeS005G011082P01LogP2 * (q11EdgeS005G011082P01LogY ^ 2)) = N3.frac (204568268935866728572812473591819375814174811420115865707577790087849) (56052068489504714726369925391324109347385673472878236103423716744985232041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (56052068489504714726369925391324109347385673472878236103423716744985232041 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (56052068489504714726369925391324109347385673472878236103423716744985232041 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (204568268935866728572812473591819375814174811420115865707577790087849 : Int) * 56052068489504714726369925391324109347385673472878236103423716744985232041 = (204568268935866728572812473591819375814174811420115865707577790087849 : Int) * 56052068489504714726369925391324109347385673472878236103423716744985232041 := by decide +kernel
  have hBridge19 : (q11EdgeS005G011082P01LogP2 * (q11EdgeS005G011082P01LogY ^ 2)) = q11EdgeS005G011082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G011082P01LogY ^ 2) 2 q11EdgeS005G011082P01LogP2 q11EdgeS005G011082P01LogP3 q11EdgeS005G011082P01LogP2_exact hBridge19
theorem q11EdgeS005G011082P01LogP4_exact : (q11EdgeS005G011082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G011082P01LogP4 := by
  have hBridge1 : q11EdgeS005G011082P01LogP4 = N3.frac (12053625486646112168995342748303626657962877745299710340919336667891693761686818452376271201) (214513942788230382964462556394752974351781982109133632135584580116935646286202837639729681049991521) := by simp only [q11EdgeS005G011082P01LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G011082P01LogP3 = N3.frac (204568268935866728572812473591819375814174811420115865707577790087849) (56052068489504714726369925391324109347385673472878236103423716744985232041) := by simp only [q11EdgeS005G011082P01LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G011082P01LogY = N3.frac (-242739085643) (1956284169909) := by simp only [q11EdgeS005G011082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1956284169909 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1956284169909 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3827047753436545181068281 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-242739085643 : Int) * (-242739085643 : Int) * (3827047753436545181068281 : Int) = (58922263698799688723449 : Int) * 1956284169909 * 1956284169909 := by decide +kernel
  have hBridge8 : (q11EdgeS005G011082P01LogY * q11EdgeS005G011082P01LogY) = N3.frac (58922263698799688723449) (3827047753436545181068281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G011082P01LogY ^ 2) = (q11EdgeS005G011082P01LogY * q11EdgeS005G011082P01LogY) := pow_two q11EdgeS005G011082P01LogY
  have hBridge10 : (q11EdgeS005G011082P01LogY ^ 2) = N3.frac (58922263698799688723449) (3827047753436545181068281) := hBridge9.trans hBridge8
  have hInt11 : (56052068489504714726369925391324109347385673472878236103423716744985232041 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3827047753436545181068281 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (214513942788230382964462556394752974351781982109133632135584580116935646286202837639729681049991521 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (204568268935866728572812473591819375814174811420115865707577790087849 : Int) * (58922263698799688723449 : Int) * (214513942788230382964462556394752974351781982109133632135584580116935646286202837639729681049991521 : Int) = (12053625486646112168995342748303626657962877745299710340919336667891693761686818452376271201 : Int) * 56052068489504714726369925391324109347385673472878236103423716744985232041 * 3827047753436545181068281 := by decide +kernel
  have hBridge15 : (q11EdgeS005G011082P01LogP3 * (q11EdgeS005G011082P01LogY ^ 2)) = N3.frac (12053625486646112168995342748303626657962877745299710340919336667891693761686818452376271201) (214513942788230382964462556394752974351781982109133632135584580116935646286202837639729681049991521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (214513942788230382964462556394752974351781982109133632135584580116935646286202837639729681049991521 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (214513942788230382964462556394752974351781982109133632135584580116935646286202837639729681049991521 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (12053625486646112168995342748303626657962877745299710340919336667891693761686818452376271201 : Int) * 214513942788230382964462556394752974351781982109133632135584580116935646286202837639729681049991521 = (12053625486646112168995342748303626657962877745299710340919336667891693761686818452376271201 : Int) * 214513942788230382964462556394752974351781982109133632135584580116935646286202837639729681049991521 := by decide +kernel
  have hBridge19 : (q11EdgeS005G011082P01LogP3 * (q11EdgeS005G011082P01LogY ^ 2)) = q11EdgeS005G011082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G011082P01LogY ^ 2) 3 q11EdgeS005G011082P01LogP3 q11EdgeS005G011082P01LogP4 q11EdgeS005G011082P01LogP3_exact hBridge19
theorem q11EdgeS005G011082P01LogP5_exact : (q11EdgeS005G011082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G011082P01LogP5 := by
  have hBridge1 : q11EdgeS005G011082P01LogP5 = N3.frac (710226899450734947206378685986281082309448280515848632605635811615194278458998451992040675096396159415346312092249) (820955102828512669966634809031618933511320478628523218535302087392176982969021888279678177813994353474021513935184772045401) := by simp only [q11EdgeS005G011082P01LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G011082P01LogP4 = N3.frac (12053625486646112168995342748303626657962877745299710340919336667891693761686818452376271201) (214513942788230382964462556394752974351781982109133632135584580116935646286202837639729681049991521) := by simp only [q11EdgeS005G011082P01LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G011082P01LogY = N3.frac (-242739085643) (1956284169909) := by simp only [q11EdgeS005G011082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1956284169909 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1956284169909 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3827047753436545181068281 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-242739085643 : Int) * (-242739085643 : Int) * (3827047753436545181068281 : Int) = (58922263698799688723449 : Int) * 1956284169909 * 1956284169909 := by decide +kernel
  have hBridge8 : (q11EdgeS005G011082P01LogY * q11EdgeS005G011082P01LogY) = N3.frac (58922263698799688723449) (3827047753436545181068281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G011082P01LogY ^ 2) = (q11EdgeS005G011082P01LogY * q11EdgeS005G011082P01LogY) := pow_two q11EdgeS005G011082P01LogY
  have hBridge10 : (q11EdgeS005G011082P01LogY ^ 2) = N3.frac (58922263698799688723449) (3827047753436545181068281) := hBridge9.trans hBridge8
  have hInt11 : (214513942788230382964462556394752974351781982109133632135584580116935646286202837639729681049991521 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3827047753436545181068281 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (820955102828512669966634809031618933511320478628523218535302087392176982969021888279678177813994353474021513935184772045401 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (12053625486646112168995342748303626657962877745299710340919336667891693761686818452376271201 : Int) * (58922263698799688723449 : Int) * (820955102828512669966634809031618933511320478628523218535302087392176982969021888279678177813994353474021513935184772045401 : Int) = (710226899450734947206378685986281082309448280515848632605635811615194278458998451992040675096396159415346312092249 : Int) * 214513942788230382964462556394752974351781982109133632135584580116935646286202837639729681049991521 * 3827047753436545181068281 := by decide +kernel
  have hBridge15 : (q11EdgeS005G011082P01LogP4 * (q11EdgeS005G011082P01LogY ^ 2)) = N3.frac (710226899450734947206378685986281082309448280515848632605635811615194278458998451992040675096396159415346312092249) (820955102828512669966634809031618933511320478628523218535302087392176982969021888279678177813994353474021513935184772045401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (820955102828512669966634809031618933511320478628523218535302087392176982969021888279678177813994353474021513935184772045401 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (820955102828512669966634809031618933511320478628523218535302087392176982969021888279678177813994353474021513935184772045401 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (710226899450734947206378685986281082309448280515848632605635811615194278458998451992040675096396159415346312092249 : Int) * 820955102828512669966634809031618933511320478628523218535302087392176982969021888279678177813994353474021513935184772045401 = (710226899450734947206378685986281082309448280515848632605635811615194278458998451992040675096396159415346312092249 : Int) * 820955102828512669966634809031618933511320478628523218535302087392176982969021888279678177813994353474021513935184772045401 := by decide +kernel
  have hBridge19 : (q11EdgeS005G011082P01LogP4 * (q11EdgeS005G011082P01LogY ^ 2)) = q11EdgeS005G011082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G011082P01LogY ^ 2) 4 q11EdgeS005G011082P01LogP4 q11EdgeS005G011082P01LogP5 q11EdgeS005G011082P01LogP4_exact hBridge19
theorem q11EdgeS005G011082P01LogP6_exact : (q11EdgeS005G011082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G011082P01LogP6 := by
  have hBridge1 : q11EdgeS005G011082P01LogP6 = N3.frac (41848176655417096361779252872526712522332605565686449390879201185164041679695501628601819166132378193121802118834546274374102555137446801) (3141834381952127351941042641723652875734355751246388641494837578529870750965019166992030220152303214726626833808919118544458032607964671182613025681) := by simp only [q11EdgeS005G011082P01LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G011082P01LogP5 = N3.frac (710226899450734947206378685986281082309448280515848632605635811615194278458998451992040675096396159415346312092249) (820955102828512669966634809031618933511320478628523218535302087392176982969021888279678177813994353474021513935184772045401) := by simp only [q11EdgeS005G011082P01LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G011082P01LogY = N3.frac (-242739085643) (1956284169909) := by simp only [q11EdgeS005G011082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1956284169909 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1956284169909 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3827047753436545181068281 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-242739085643 : Int) * (-242739085643 : Int) * (3827047753436545181068281 : Int) = (58922263698799688723449 : Int) * 1956284169909 * 1956284169909 := by decide +kernel
  have hBridge8 : (q11EdgeS005G011082P01LogY * q11EdgeS005G011082P01LogY) = N3.frac (58922263698799688723449) (3827047753436545181068281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G011082P01LogY ^ 2) = (q11EdgeS005G011082P01LogY * q11EdgeS005G011082P01LogY) := pow_two q11EdgeS005G011082P01LogY
  have hBridge10 : (q11EdgeS005G011082P01LogY ^ 2) = N3.frac (58922263698799688723449) (3827047753436545181068281) := hBridge9.trans hBridge8
  have hInt11 : (820955102828512669966634809031618933511320478628523218535302087392176982969021888279678177813994353474021513935184772045401 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3827047753436545181068281 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3141834381952127351941042641723652875734355751246388641494837578529870750965019166992030220152303214726626833808919118544458032607964671182613025681 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (710226899450734947206378685986281082309448280515848632605635811615194278458998451992040675096396159415346312092249 : Int) * (58922263698799688723449 : Int) * (3141834381952127351941042641723652875734355751246388641494837578529870750965019166992030220152303214726626833808919118544458032607964671182613025681 : Int) = (41848176655417096361779252872526712522332605565686449390879201185164041679695501628601819166132378193121802118834546274374102555137446801 : Int) * 820955102828512669966634809031618933511320478628523218535302087392176982969021888279678177813994353474021513935184772045401 * 3827047753436545181068281 := by decide +kernel
  have hBridge15 : (q11EdgeS005G011082P01LogP5 * (q11EdgeS005G011082P01LogY ^ 2)) = N3.frac (41848176655417096361779252872526712522332605565686449390879201185164041679695501628601819166132378193121802118834546274374102555137446801) (3141834381952127351941042641723652875734355751246388641494837578529870750965019166992030220152303214726626833808919118544458032607964671182613025681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3141834381952127351941042641723652875734355751246388641494837578529870750965019166992030220152303214726626833808919118544458032607964671182613025681 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3141834381952127351941042641723652875734355751246388641494837578529870750965019166992030220152303214726626833808919118544458032607964671182613025681 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (41848176655417096361779252872526712522332605565686449390879201185164041679695501628601819166132378193121802118834546274374102555137446801 : Int) * 3141834381952127351941042641723652875734355751246388641494837578529870750965019166992030220152303214726626833808919118544458032607964671182613025681 = (41848176655417096361779252872526712522332605565686449390879201185164041679695501628601819166132378193121802118834546274374102555137446801 : Int) * 3141834381952127351941042641723652875734355751246388641494837578529870750965019166992030220152303214726626833808919118544458032607964671182613025681 := by decide +kernel
  have hBridge19 : (q11EdgeS005G011082P01LogP5 * (q11EdgeS005G011082P01LogY ^ 2)) = q11EdgeS005G011082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G011082P01LogY ^ 2) 5 q11EdgeS005G011082P01LogP5 q11EdgeS005G011082P01LogP6 q11EdgeS005G011082P01LogP5_exact hBridge19
def q11EdgeS005G011082P01LogPositive : QI := ⟨((121962850873 : Rat) / 274877906944), ((487851403501 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G011082P01LogPositive_exact : logPos q11EdgeS005G011082P01LogArgument q11EdgeS005G011082P01LogK = q11EdgeS005G011082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G011082P01LogArgument q11EdgeS005G011082P01LogK q11EdgeS005G011082P01LogDown q11EdgeS005G011082P01LogUp q11EdgeS005G011082P01LogY q11EdgeS005G011082P01LogH0 q11EdgeS005G011082P01LogP6 q11EdgeS005G011082P01LogPositive
    q11EdgeS005G011082P01LogDown_exact q11EdgeS005G011082P01LogUp_exact q11EdgeS005G011082P01LogY_exact q11EdgeS005G011082P01LogH0_exact q11EdgeS005G011082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G011082P01LogDown = N3.frac (856772542133) (1099511627776) := by simp only [q11EdgeS005G011082P01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G011082P01LogUp = N3.frac (428386271067) (549755813888) := by simp only [q11EdgeS005G011082P01LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G011082P01LogY = N3.frac (-242739085643) (1956284169909) := by simp only [q11EdgeS005G011082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G011082P01LogH0 = N3.frac (105901651295162561585374364916082951075360696513629541396229424212292866102358778497525169367216675902123892633662787683585124) (105355904862992459312384800492391096467286128090660479712030434548662712814357808995892032819462608695832760955015379079159795) := by simp only [q11EdgeS005G011082P01LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G011082P01LogP6 = N3.frac (41848176655417096361779252872526712522332605565686449390879201185164041679695501628601819166132378193121802118834546274374102555137446801) (3141834381952127351941042641723652875734355751246388641494837578529870750965019166992030220152303214726626833808919118544458032607964671182613025681) := by simp only [q11EdgeS005G011082P01LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (856772542133 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G011082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1956284169909 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-242739085643 : Int) * 1 < (0 : Int) * 1956284169909 := by decide +kernel
  have hBridge16 : q11EdgeS005G011082P01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G011082P01LogY) = N3.frac (242739085643) (1956284169909) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-242739085643) (1956284169909))
  have hInt18 : (1956284169909 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (105355904862992459312384800492391096467286128090660479712030434548662712814357808995892032819462608695832760955015379079159795 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (206106088889910779639655156354445890623087185465828383649001194011975190204056023588440618215208994311990877832369886952203084362741608655 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-242739085643 : Int) * (105901651295162561585374364916082951075360696513629541396229424212292866102358778497525169367216675902123892633662787683585124 : Int) * (206106088889910779639655156354445890623087185465828383649001194011975190204056023588440618215208994311990877832369886952203084362741608655 : Int) = (-25706470003471586908279449821581793969174159058138052765754148001144335838218399138023628950576888808343425859599208244307894999916774732 : Int) * 1956284169909 * 105355904862992459312384800492391096467286128090660479712030434548662712814357808995892032819462608695832760955015379079159795 := by decide +kernel
  have hBridge22 : (q11EdgeS005G011082P01LogY * q11EdgeS005G011082P01LogH0) = N3.frac (-25706470003471586908279449821581793969174159058138052765754148001144335838218399138023628950576888808343425859599208244307894999916774732) (206106088889910779639655156354445890623087185465828383649001194011975190204056023588440618215208994311990877832369886952203084362741608655) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (206106088889910779639655156354445890623087185465828383649001194011975190204056023588440618215208994311990877832369886952203084362741608655 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (206106088889910779639655156354445890623087185465828383649001194011975190204056023588440618215208994311990877832369886952203084362741608655 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-25706470003471586908279449821581793969174159058138052765754148001144335838218399138023628950576888808343425859599208244307894999916774732 : Int) * (206106088889910779639655156354445890623087185465828383649001194011975190204056023588440618215208994311990877832369886952203084362741608655 : Int) = (-51412940006943173816558899643163587938348318116276105531508296002288671676436798276047257901153777616686851719198416488615789999833549464 : Int) * 1 * 206106088889910779639655156354445890623087185465828383649001194011975190204056023588440618215208994311990877832369886952203084362741608655 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G011082P01LogY * q11EdgeS005G011082P01LogH0)) = N3.frac (-51412940006943173816558899643163587938348318116276105531508296002288671676436798276047257901153777616686851719198416488615789999833549464) (206106088889910779639655156354445890623087185465828383649001194011975190204056023588440618215208994311990877832369886952203084362741608655) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1956284169909 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (3141834381952127351941042641723652875734355751246388641494837578529870750965019166992030220152303214726626833808919118544458032607964671182613025681 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (6146320865888773507668636904272328754977244869619941495660734525223087802612660981795278491649291017975951359937486234542265050632759421186476256297925984433029 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (242739085643 : Int) * (41848176655417096361779252872526712522332605565686449390879201185164041679695501628601819166132378193121802118834546274374102555137446801 : Int) * (6146320865888773507668636904272328754977244869619941495660734525223087802612660981795278491649291017975951359937486234542265050632759421186476256297925984433029 : Int) = (10158188137162683853648317774884815432763734892540501500777211599552961414291627943987022960913406195295458718054277791442341856352773828664295378043 : Int) * 1956284169909 * 3141834381952127351941042641723652875734355751246388641494837578529870750965019166992030220152303214726626833808919118544458032607964671182613025681 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G011082P01LogY) * q11EdgeS005G011082P01LogP6) = N3.frac (10158188137162683853648317774884815432763734892540501500777211599552961414291627943987022960913406195295458718054277791442341856352773828664295378043) (6146320865888773507668636904272328754977244869619941495660734525223087802612660981795278491649291017975951359937486234542265050632759421186476256297925984433029) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1956284169909 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1956284169909 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (3827047753436545181068281 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-242739085643 : Int) * (-242739085643 : Int) * (3827047753436545181068281 : Int) = (58922263698799688723449 : Int) * 1956284169909 * 1956284169909 := by decide +kernel
  have hBridge37 : (q11EdgeS005G011082P01LogY * q11EdgeS005G011082P01LogY) = N3.frac (58922263698799688723449) (3827047753436545181068281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G011082P01LogY ^ 2) = (q11EdgeS005G011082P01LogY * q11EdgeS005G011082P01LogY) := pow_two q11EdgeS005G011082P01LogY
  have hBridge39 : (q11EdgeS005G011082P01LogY ^ 2) = N3.frac (58922263698799688723449) (3827047753436545181068281) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (3827047753436545181068281 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (3827047753436545181068281 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 3827047753436545181068281 - (58922263698799688723449 : Int) * 1) * (3827047753436545181068281 : Int) = (3768125489737745492344832 : Int) * 1 * 3827047753436545181068281 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G011082P01LogY ^ 2)) = N3.frac (3768125489737745492344832) (3827047753436545181068281) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (6146320865888773507668636904272328754977244869619941495660734525223087802612660981795278491649291017975951359937486234542265050632759421186476256297925984433029 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (3827047753436545181068281 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (6051690445217348273138195584168165472165533186474147001167756667292526440147514940181901243370723182231804065565323895271618345858908015389965577880732579135488 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (3768125489737745492344832 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (10158188137162683853648317774884815432763734892540501500777211599552961414291627943987022960913406195295458718054277791442341856352773828664295378043 : Int) * 3827047753436545181068281 * (6051690445217348273138195584168165472165533186474147001167756667292526440147514940181901243370723182231804065565323895271618345858908015389965577880732579135488 : Int) = (10158188137162683853648317774884815432763734892540501500777211599552961414291627943987022960913406195295458718054277791442341856352773828664295378043 : Int) * 6146320865888773507668636904272328754977244869619941495660734525223087802612660981795278491649291017975951359937486234542265050632759421186476256297925984433029 * (3768125489737745492344832 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G011082P01LogY) * q11EdgeS005G011082P01LogP6) / ((1 : Rat) - (q11EdgeS005G011082P01LogY ^ 2))) = N3.frac (10158188137162683853648317774884815432763734892540501500777211599552961414291627943987022960913406195295458718054277791442341856352773828664295378043) (6051690445217348273138195584168165472165533186474147001167756667292526440147514940181901243370723182231804065565323895271618345858908015389965577880732579135488) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (6051690445217348273138195584168165472165533186474147001167756667292526440147514940181901243370723182231804065565323895271618345858908015389965577880732579135488 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (3025845222608674136569097792084082736082766593237073500583878333646263220073757470090950621685361591115902032782661947635809172929454007694982788940366289567744 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (10158188137162683853648317774884815432763734892540501500777211599552961414291627943987022960913406195295458718054277791442341856352773828664295378043 : Int) * (3025845222608674136569097792084082736082766593237073500583878333646263220073757470090950621685361591115902032782661947635809172929454007694982788940366289567744 : Int) = (10158188137162683853648317774884815432763734892540501500777211599552961414291627943987022960913406195295458718054277791442341856352773828664295378043 : Int) * 1 * 6051690445217348273138195584168165472165533186474147001167756667292526440147514940181901243370723182231804065565323895271618345858908015389965577880732579135488 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G011082P01LogY) * q11EdgeS005G011082P01LogP6) / ((1 : Rat) - (q11EdgeS005G011082P01LogY ^ 2)))) = N3.frac (10158188137162683853648317774884815432763734892540501500777211599552961414291627943987022960913406195295458718054277791442341856352773828664295378043) (3025845222608674136569097792084082736082766593237073500583878333646263220073757470090950621685361591115902032782661947635809172929454007694982788940366289567744) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS005G011082P01LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS005G011082P01LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS005G011082P01LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G011082P01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((428386271067 : Int) * 1099511627776 - (856772542133 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge71 : (q11EdgeS005G011082P01LogUp - q11EdgeS005G011082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (856772542133 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (856772542133 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 1099511627776 * (856772542133 : Int) = (1 : Int) * 1099511627776 * (856772542133 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G011082P01LogUp - q11EdgeS005G011082P01LogDown) / q11EdgeS005G011082P01LogDown) = N3.frac (1) (856772542133) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (206106088889910779639655156354445890623087185465828383649001194011975190204056023588440618215208994311990877832369886952203084362741608655 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (3025845222608674136569097792084082736082766593237073500583878333646263220073757470090950621685361591115902032782661947635809172929454007694982788940366289567744 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (1164950410704339542579102649952371853391865138396273297724793158453811339728396625985015989348864212579622282621324849839786531577839792962568373742041021483581440 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-51412940006943173816558899643163587938348318116276105531508296002288671676436798276047257901153777616686851719198416488615789999833549464 : Int) * 3025845222608674136569097792084082736082766593237073500583878333646263220073757470090950621685361591115902032782661947635809172929454007694982788940366289567744 - (10158188137162683853648317774884815432763734892540501500777211599552961414291627943987022960913406195295458718054277791442341856352773828664295378043 : Int) * 206106088889910779639655156354445890623087185465828383649001194011975190204056023588440618215208994311990877832369886952203084362741608655) * (1164950410704339542579102649952371853391865138396273297724793158453811339728396625985015989348864212579622282621324849839786531577839792962568373742041021483581440 : Int) = (-290595614617691014889383536474170670320709517175664874414055281123357692624125417475320479431170726937060021534679119747180114994145551974154212715007181945701627 : Int) * 206106088889910779639655156354445890623087185465828383649001194011975190204056023588440618215208994311990877832369886952203084362741608655 * 3025845222608674136569097792084082736082766593237073500583878333646263220073757470090950621685361591115902032782661947635809172929454007694982788940366289567744 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G011082P01LogY * q11EdgeS005G011082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS005G011082P01LogY) * q11EdgeS005G011082P01LogP6) / ((1 : Rat) - (q11EdgeS005G011082P01LogY ^ 2))))) = N3.frac (-290595614617691014889383536474170670320709517175664874414055281123357692624125417475320479431170726937060021534679119747180114994145551974154212715007181945701627) (1164950410704339542579102649952371853391865138396273297724793158453811339728396625985015989348864212579622282621324849839786531577839792962568373742041021483581440) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G011082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (1164950410704339542579102649952371853391865138396273297724793158453811339728396625985015989348864212579622282621324849839786531577839792962568373742041021483581440 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (111098328657564119584951653475987611140429033126475648663024249883061536763038313482762907919775410898172596227772221549967435033592204376465642332271673344000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-290595614617691014889383536474170670320709517175664874414055281123357692624125417475320479431170726937060021534679119747180114994145551974154212715007181945701627 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 1164950410704339542579102649952371853391865138396273297724793158453811339728396625985015989348864212579622282621324849839786531577839792962568373742041021483581440) * (111098328657564119584951653475987611140429033126475648663024249883061536763038313482762907919775410898172596227772221549967435033592204376465642332271673344000000000000000000000 : Int) = (49294135861794688319121744760983170861723016376931321171114186439170748232210041968809931690157235982615264606463419969041532140448129969712891120181576411625663981635089283573 : Int) * 1164950410704339542579102649952371853391865138396273297724793158453811339728396625985015989348864212579622282621324849839786531577839792962568373742041021483581440 * 1000000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G011082P01LogY * q11EdgeS005G011082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS005G011082P01LogY) * q11EdgeS005G011082P01LogP6) / ((1 : Rat) - (q11EdgeS005G011082P01LogY ^ 2))))) + ((q11EdgeS005G011082P01LogK : Rat) * L2.lo)) = N3.frac (49294135861794688319121744760983170861723016376931321171114186439170748232210041968809931690157235982615264606463419969041532140448129969712891120181576411625663981635089283573) (111098328657564119584951653475987611140429033126475648663024249883061536763038313482762907919775410898172596227772221549967435033592204376465642332271673344000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (206106088889910779639655156354445890623087185465828383649001194011975190204056023588440618215208994311990877832369886952203084362741608655 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (3025845222608674136569097792084082736082766593237073500583878333646263220073757470090950621685361591115902032782661947635809172929454007694982788940366289567744 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (1164950410704339542579102649952371853391865138396273297724793158453811339728396625985015989348864212579622282621324849839786531577839792962568373742041021483581440 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-51412940006943173816558899643163587938348318116276105531508296002288671676436798276047257901153777616686851719198416488615789999833549464 : Int) * 3025845222608674136569097792084082736082766593237073500583878333646263220073757470090950621685361591115902032782661947635809172929454007694982788940366289567744 + (10158188137162683853648317774884815432763734892540501500777211599552961414291627943987022960913406195295458718054277791442341856352773828664295378043 : Int) * 206106088889910779639655156354445890623087185465828383649001194011975190204056023588440618215208994311990877832369886952203084362741608655) * (1164950410704339542579102649952371853391865138396273297724793158453811339728396625985015989348864212579622282621324849839786531577839792962568373742041021483581440 : Int) = (-290595614609869210023768269906861465634048209292436798546799094967759239692469637186315925914300719257156698764301616534278321094734948744762576866935674504608517 : Int) * 206106088889910779639655156354445890623087185465828383649001194011975190204056023588440618215208994311990877832369886952203084362741608655 * 3025845222608674136569097792084082736082766593237073500583878333646263220073757470090950621685361591115902032782661947635809172929454007694982788940366289567744 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G011082P01LogY * q11EdgeS005G011082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS005G011082P01LogY) * q11EdgeS005G011082P01LogP6) / ((1 : Rat) - (q11EdgeS005G011082P01LogY ^ 2))))) = N3.frac (-290595614609869210023768269906861465634048209292436798546799094967759239692469637186315925914300719257156698764301616534278321094734948744762576866935674504608517) (1164950410704339542579102649952371853391865138396273297724793158453811339728396625985015989348864212579622282621324849839786531577839792962568373742041021483581440) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (1164950410704339542579102649952371853391865138396273297724793158453811339728396625985015989348864212579622282621324849839786531577839792962568373742041021483581440 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (856772542133 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (1164950410704339542579102649952371853391865138396273297724793158453811339728396625985015989348864212579622282621324849839786531577839792962568373742041021483581440 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-290595614609869210023768269906861465634048209292436798546799094967759239692469637186315925914300719257156698764301616534278321094734948744762576866935674504608517 : Int) * 856772542133 + (1 : Int) * 1164950410704339542579102649952371853391865138396273297724793158453811339728396625985015989348864212579622282621324849839786531577839792962568373742041021483581440) * (1164950410704339542579102649952371853391865138396273297724793158453811339728396625985015989348864212579622282621324849839786531577839792962568373742041021483581440 : Int) = (-290595614608509513776028925405751426755952677745155770669731698718178181739681590633806792825741374076168777581005538442593928081535697243980541600265611584600837 : Int) * 1164950410704339542579102649952371853391865138396273297724793158453811339728396625985015989348864212579622282621324849839786531577839792962568373742041021483581440 * 856772542133 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G011082P01LogY * q11EdgeS005G011082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS005G011082P01LogY) * q11EdgeS005G011082P01LogP6) / ((1 : Rat) - (q11EdgeS005G011082P01LogY ^ 2))))) + ((q11EdgeS005G011082P01LogUp - q11EdgeS005G011082P01LogDown) / q11EdgeS005G011082P01LogDown)) = N3.frac (-290595614608509513776028925405751426755952677745155770669731698718178181739681590633806792825741374076168777581005538442593928081535697243980541600265611584600837) (1164950410704339542579102649952371853391865138396273297724793158453811339728396625985015989348864212579622282621324849839786531577839792962568373742041021483581440) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G011082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (1164950410704339542579102649952371853391865138396273297724793158453811339728396625985015989348864212579622282621324849839786531577839792962568373742041021483581440 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (111098328657564119584951653475987611140429033126475648663024249883061536763038313482762907919775410898172596227772221549967435033592204376465642332271673344000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-290595614608509513776028925405751426755952677745155770669731698718178181739681590633806792825741374076168777581005538442593928081535697243980541600265611584600837 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 1164950410704339542579102649952371853391865138396273297724793158453811339728396625985015989348864212579622282621324849839786531577839792962568373742041021483581440) * (111098328657564119584951653475987611140429033126475648663024249883061536763038313482762907919775410898172596227772221549967435033592204376465642332271673344000000000000000000000 : Int) = (49294135862670304499019011289982841186748187855246815288633130945203289906077136008723824240163887812036904997147780999349855923867851533053407939784486468127372810918044550667 : Int) * 1164950410704339542579102649952371853391865138396273297724793158453811339728396625985015989348864212579622282621324849839786531577839792962568373742041021483581440 * 500000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G011082P01LogY * q11EdgeS005G011082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS005G011082P01LogY) * q11EdgeS005G011082P01LogP6) / ((1 : Rat) - (q11EdgeS005G011082P01LogY ^ 2))))) + ((q11EdgeS005G011082P01LogUp - q11EdgeS005G011082P01LogDown) / q11EdgeS005G011082P01LogDown)) + ((q11EdgeS005G011082P01LogK : Rat) * L2.hi)) = N3.frac (49294135862670304499019011289982841186748187855246815288633130945203289906077136008723824240163887812036904997147780999349855923867851533053407939784486468127372810918044550667) (111098328657564119584951653475987611140429033126475648663024249883061536763038313482762907919775410898172596227772221549967435033592204376465642332271673344000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (111098328657564119584951653475987611140429033126475648663024249883061536763038313482762907919775410898172596227772221549967435033592204376465642332271673344000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (487851403492 : Int) * 111098328657564119584951653475987611140429033126475648663024249883061536763038313482762907919775410898172596227772221549967435033592204376465642332271673344000000000000000000000 ≤ (49294135861794688319121744760983170861723016376931321171114186439170748232210041968809931690157235982615264606463419969041532140448129969712891120181576411625663981635089283573 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (49294135861794688319121744760983170861723016376931321171114186439170748232210041968809931690157235982615264606463419969041532140448129969712891120181576411625663981635089283573 : Int) * 1099511627776 < ((487851403492 : Int)+1) * 111098328657564119584951653475987611140429033126475648663024249883061536763038313482762907919775410898172596227772221549967435033592204376465642332271673344000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G011082P01LogY * q11EdgeS005G011082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS005G011082P01LogY) * q11EdgeS005G011082P01LogP6) / ((1 : Rat) - (q11EdgeS005G011082P01LogY ^ 2))))) + ((q11EdgeS005G011082P01LogK : Rat) * L2.lo))) = N3.frac (487851403492) 1099511627776 := root129_rdn_cert (487851403492 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (111098328657564119584951653475987611140429033126475648663024249883061536763038313482762907919775410898172596227772221549967435033592204376465642332271673344000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((487851403501 : Int)-1) * 111098328657564119584951653475987611140429033126475648663024249883061536763038313482762907919775410898172596227772221549967435033592204376465642332271673344000000000000000000000 < (49294135862670304499019011289982841186748187855246815288633130945203289906077136008723824240163887812036904997147780999349855923867851533053407939784486468127372810918044550667 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (49294135862670304499019011289982841186748187855246815288633130945203289906077136008723824240163887812036904997147780999349855923867851533053407939784486468127372810918044550667 : Int) * 1099511627776 ≤ (487851403501 : Int) * 111098328657564119584951653475987611140429033126475648663024249883061536763038313482762907919775410898172596227772221549967435033592204376465642332271673344000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G011082P01LogY * q11EdgeS005G011082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS005G011082P01LogY) * q11EdgeS005G011082P01LogP6) / ((1 : Rat) - (q11EdgeS005G011082P01LogY ^ 2))))) + ((q11EdgeS005G011082P01LogUp - q11EdgeS005G011082P01LogDown) / q11EdgeS005G011082P01LogDown)) + ((q11EdgeS005G011082P01LogK : Rat) * L2.hi))) = N3.frac (487851403501) 1099511627776 := root129_rup_cert (487851403501 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G011082P01LogPositive.lo = N3.frac (121962850873) (274877906944) := by simp only [q11EdgeS005G011082P01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G011082P01LogPositive.hi = N3.frac (487851403501) (1099511627776) := by simp only [q11EdgeS005G011082P01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (487851403492 : Int) * 274877906944 = (121962850873 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G011082P01LogY * q11EdgeS005G011082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS005G011082P01LogY) * q11EdgeS005G011082P01LogP6) / ((1 : Rat) - (q11EdgeS005G011082P01LogY ^ 2))))) + ((q11EdgeS005G011082P01LogK : Rat) * L2.lo))) = q11EdgeS005G011082P01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (487851403501 : Int) * 1099511627776 = (487851403501 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G011082P01LogY * q11EdgeS005G011082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS005G011082P01LogY) * q11EdgeS005G011082P01LogP6) / ((1 : Rat) - (q11EdgeS005G011082P01LogY ^ 2))))) + ((q11EdgeS005G011082P01LogUp - q11EdgeS005G011082P01LogDown) / q11EdgeS005G011082P01LogDown)) + ((q11EdgeS005G011082P01LogK : Rat) * L2.hi))) = q11EdgeS005G011082P01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G011082P01LogValue : QI := ⟨((121962850873 : Rat) / 274877906944), ((487851403501 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G011082P01LogValue_exact : logI q11EdgeS005G011082P01LogArgument = q11EdgeS005G011082P01LogValue := by
  refine q11LogI082_exact q11EdgeS005G011082P01LogArgument q11EdgeS005G011082P01LogK q11EdgeS005G011082P01LogPositive q11EdgeS005G011082P01LogValue q11EdgeS005G011082P01LogK_exact q11EdgeS005G011082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G011082P01LogArgument = N3.frac (221435251897576517081193849309979305961169) (142085922626888759653948331981242506250000) := by simp only [q11EdgeS005G011082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (142085922626888759653948331981242506250000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 142085922626888759653948331981242506250000 < (221435251897576517081193849309979305961169 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G011082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G011082P01LogPositive.lo = N3.frac (121962850873) (274877906944) := by simp only [q11EdgeS005G011082P01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G011082P01LogPositive.hi = N3.frac (487851403501) (1099511627776) := by simp only [q11EdgeS005G011082P01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G011082P01LogValue.lo = N3.frac (121962850873) (274877906944) := by simp only [q11EdgeS005G011082P01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G011082P01LogValue.hi = N3.frac (487851403501) (1099511627776) := by simp only [q11EdgeS005G011082P01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (121962850873 : Int) * 274877906944 = (121962850873 : Int) * 274877906944 := by decide +kernel
  have hBridge16 : q11EdgeS005G011082P01LogPositive.lo = q11EdgeS005G011082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (487851403501 : Int) * 1099511627776 = (487851403501 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G011082P01LogPositive.hi = q11EdgeS005G011082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G011082P01AtanMagnitude : Rat := ((201498357892430626487 : Rat) / 425245415806250000000)
def q11EdgeS005G011082P01AtanReduced : Rat := ((201498357892430626487 : Rat) / 425245415806250000000)
def q11EdgeS005G011082P01AtanRatio : Rat := ((-22248700021388747026 : Rat) / 1051989189504930626487)
def q11EdgeS005G011082P01AtanDown : Rat := ((-11626880115 : Rat) / 549755813888)
def q11EdgeS005G011082P01AtanUp : Rat := ((-23253760229 : Rat) / 1099511627776)
def q11EdgeS005G011082P01AtanIndex : Nat := 2
theorem q11EdgeS005G011082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G011082P01AtanArgument = q11EdgeS005G011082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS005G011082P01AtanArgument = N3.frac (201498357892430626487) (425245415806250000000) := by simp only [q11EdgeS005G011082P01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (425245415806250000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 425245415806250000000 ≤ (201498357892430626487 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G011082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G011082P01AtanMagnitude = N3.frac (201498357892430626487) (425245415806250000000) := by simp only [q11EdgeS005G011082P01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (425245415806250000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (425245415806250000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (201498357892430626487 : Int) * 425245415806250000000 = (201498357892430626487 : Int) * 425245415806250000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G011082P01AtanArgument = q11EdgeS005G011082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G011082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS005G011082P01AtanMagnitude = q11EdgeS005G011082P01AtanReduced := by
  have hBridge1 : q11EdgeS005G011082P01AtanMagnitude = N3.frac (201498357892430626487) (425245415806250000000) := by simp only [q11EdgeS005G011082P01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (425245415806250000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (201498357892430626487 : Int) * 1 ≤ (1 : Int) * 425245415806250000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G011082P01AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G011082P01AtanReduced = N3.frac (201498357892430626487) (425245415806250000000) := by simp only [q11EdgeS005G011082P01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (425245415806250000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (425245415806250000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (201498357892430626487 : Int) * 425245415806250000000 = (201498357892430626487 : Int) * 425245415806250000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G011082P01AtanMagnitude = q11EdgeS005G011082P01AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G011082P01AtanIndex_exact : atIdx q11EdgeS005G011082P01AtanReduced = q11EdgeS005G011082P01AtanIndex := by
  have hBridge1 : q11EdgeS005G011082P01AtanReduced = N3.frac (201498357892430626487) (425245415806250000000) := by simp only [q11EdgeS005G011082P01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (425245415806250000000 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 425245415806250000000 ≤ (201498357892430626487 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G011082P01AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (425245415806250000000 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 425245415806250000000 ≤ (201498357892430626487 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G011082P01AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (425245415806250000000 : Int) := by decide +kernel
  have hInt35 : 0 < (8 : Int) := by decide +kernel
  have hInt36 : (201498357892430626487 : Int) * 8 < (5 : Int) * 425245415806250000000 := by decide +kernel
  have hBridge37 : q11EdgeS005G011082P01AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS005G011082P01AtanIndex]
theorem q11EdgeS005G011082P01AtanRatio_exact : (q11EdgeS005G011082P01AtanReduced - (q11EdgeS005G011082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS005G011082P01AtanReduced * ((q11EdgeS005G011082P01AtanIndex : Rat) / 4)) = q11EdgeS005G011082P01AtanRatio := by
  have hBridge1 : q11EdgeS005G011082P01AtanReduced = N3.frac (201498357892430626487) (425245415806250000000) := by simp only [q11EdgeS005G011082P01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS005G011082P01AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS005G011082P01AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G011082P01AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G011082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (425245415806250000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (425245415806250000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((201498357892430626487 : Int) * 2 - (1 : Int) * 425245415806250000000) * (425245415806250000000 : Int) = (-11124350010694373513 : Int) * 425245415806250000000 * 2 := by decide +kernel
  have hBridge16 : (q11EdgeS005G011082P01AtanReduced - ((q11EdgeS005G011082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (-11124350010694373513) (425245415806250000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (425245415806250000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (850490831612500000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (201498357892430626487 : Int) * (1 : Int) * (850490831612500000000 : Int) = (201498357892430626487 : Int) * 425245415806250000000 * 2 := by decide +kernel
  have hBridge22 : (q11EdgeS005G011082P01AtanReduced * ((q11EdgeS005G011082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (201498357892430626487) (850490831612500000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (850490831612500000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (850490831612500000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 850490831612500000000 + (201498357892430626487 : Int) * 1) * (850490831612500000000 : Int) = (1051989189504930626487 : Int) * 1 * 850490831612500000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G011082P01AtanReduced * ((q11EdgeS005G011082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1051989189504930626487) (850490831612500000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (425245415806250000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (850490831612500000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1051989189504930626487 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1051989189504930626487 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-11124350010694373513 : Int) * 850490831612500000000 * (1051989189504930626487 : Int) = (-22248700021388747026 : Int) * 425245415806250000000 * (1051989189504930626487 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G011082P01AtanReduced - ((q11EdgeS005G011082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G011082P01AtanReduced * ((q11EdgeS005G011082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-22248700021388747026) (1051989189504930626487) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G011082P01AtanRatio = N3.frac (-22248700021388747026) (1051989189504930626487) := by simp only [q11EdgeS005G011082P01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (1051989189504930626487 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (1051989189504930626487 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-22248700021388747026 : Int) * 1051989189504930626487 = (-22248700021388747026 : Int) * 1051989189504930626487 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G011082P01AtanReduced - ((q11EdgeS005G011082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G011082P01AtanReduced * ((q11EdgeS005G011082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G011082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G011082P01AtanDown_exact : rdn q11EdgeS005G011082P01AtanRatio = q11EdgeS005G011082P01AtanDown := by
  have hBridge1 : q11EdgeS005G011082P01AtanRatio = N3.frac (-22248700021388747026) (1051989189504930626487) := by simp only [q11EdgeS005G011082P01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1051989189504930626487 : Nat) := by decide +kernel
  have hInt3 : (-23253760230 : Int) * 1051989189504930626487 ≤ (-22248700021388747026 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-22248700021388747026 : Int) * 1099511627776 < ((-23253760230 : Int)+1) * 1051989189504930626487 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G011082P01AtanRatio) = N3.frac (-23253760230) 1099511627776 := root129_rdn_cert (-23253760230 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G011082P01AtanDown = N3.frac (-11626880115) (549755813888) := by simp only [q11EdgeS005G011082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-23253760230 : Int) * 549755813888 = (-11626880115 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G011082P01AtanRatio) = q11EdgeS005G011082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G011082P01AtanUp_exact : rup q11EdgeS005G011082P01AtanRatio = q11EdgeS005G011082P01AtanUp := by
  have hBridge1 : q11EdgeS005G011082P01AtanRatio = N3.frac (-22248700021388747026) (1051989189504930626487) := by simp only [q11EdgeS005G011082P01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1051989189504930626487 : Nat) := by decide +kernel
  have hInt3 : ((-23253760229 : Int)-1) * 1051989189504930626487 < (-22248700021388747026 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-22248700021388747026 : Int) * 1099511627776 ≤ (-23253760229 : Int) * 1051989189504930626487 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G011082P01AtanRatio) = N3.frac (-23253760229) 1099511627776 := root129_rup_cert (-23253760229 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G011082P01AtanUp = N3.frac (-23253760229) (1099511627776) := by simp only [q11EdgeS005G011082P01AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-23253760229 : Int) * 1099511627776 = (-23253760229 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G011082P01AtanRatio) = q11EdgeS005G011082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G011082P01AtanH0 : Rat := ((194144143906978563587084063413953652802633571389840200107571589315214827774410133983986172201658526336386678532775929473 : Rat) / (77 * 2 ^ 390))
def q11EdgeS005G011082P01AtanH1 : Rat := ((642292485831025328519515555899548419152304112545415416264721058111707722508661478797092667936437 : Rat) / (231 * 2 ^ 312))
def q11EdgeS005G011082P01AtanH2 : Rat := ((2125058956778596686627315041697385442505476974450805281584328250252538293 : Rat) / (385 * 2 ^ 234))
def q11EdgeS005G011082P01AtanH3 : Rat := ((1004432949596469401499811276832553404902978164471 : Rat) / (77 * 2 ^ 156))
def q11EdgeS005G011082P01AtanH4 : Rat := ((3323329344869352988722959 : Rat) / (99 * 2 ^ 78))
def q11EdgeS005G011082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G011082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G011082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G011082P01AtanP1 : Rat := ((135184341208582413225 : Rat) / (1 * 2 ^ 78))
def q11EdgeS005G011082P01AtanP2 : Rat := ((18274806107998433195529242556764654900625 : Rat) / (1 * 2 ^ 156))
def q11EdgeS005G011082P01AtanP3 : Rat := ((2470467624424346179795427971707822658379751880681685060765625 : Rat) / (1 * 2 ^ 234))
def q11EdgeS005G011082P01AtanP4 : Rat := ((333968538284936841568175522792828753778419560428647641458464099112049828625390625 : Rat) / (1 * 2 ^ 312))
def q11EdgeS005G011082P01AtanP5 : Rat := ((45147316832442420810713143702078578509891121485328497772517788589232141636703300439334786070791015625 : Rat) / (1 * 2 ^ 390))
def q11EdgeS005G011082P01AtanP6 : Rat := ((6103210283328872373285445174963301412682153593915788791309249658468464191358805434735059172314515188321033848711181640625 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS005G011082P01AtanH6_exact : hsum (-q11EdgeS005G011082P01AtanDown ^ 2) 6 0 = q11EdgeS005G011082P01AtanH6 := by
  have hBridge1 : q11EdgeS005G011082P01AtanDown = N3.frac (-11626880115) (549755813888) := by simp only [q11EdgeS005G011082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-11626880115 : Int) * (-11626880115 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (135184341208582413225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G011082P01AtanDown * q11EdgeS005G011082P01AtanDown) = N3.frac (135184341208582413225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082P01AtanDown ^ 2) = (q11EdgeS005G011082P01AtanDown * q11EdgeS005G011082P01AtanDown) := pow_two q11EdgeS005G011082P01AtanDown
  have hBridge8 : (q11EdgeS005G011082P01AtanDown ^ 2) = N3.frac (135184341208582413225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G011082P01AtanDown ^ 2)) = N3.frac (-135184341208582413225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (135184341208582413225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G011082P01AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G011082P01AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G011082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G011082P01AtanH5_exact : hsum (-q11EdgeS005G011082P01AtanDown ^ 2) 5 1 = q11EdgeS005G011082P01AtanH5 := by
  have hBridge1 : q11EdgeS005G011082P01AtanDown = N3.frac (-11626880115) (549755813888) := by simp only [q11EdgeS005G011082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-11626880115 : Int) * (-11626880115 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (135184341208582413225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G011082P01AtanDown * q11EdgeS005G011082P01AtanDown) = N3.frac (135184341208582413225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082P01AtanDown ^ 2) = (q11EdgeS005G011082P01AtanDown * q11EdgeS005G011082P01AtanDown) := pow_two q11EdgeS005G011082P01AtanDown
  have hBridge8 : (q11EdgeS005G011082P01AtanDown ^ 2) = N3.frac (135184341208582413225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G011082P01AtanDown ^ 2)) = N3.frac (-135184341208582413225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (135184341208582413225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G011082P01AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G011082P01AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G011082P01AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G011082P01AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-135184341208582413225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G011082P01AtanDown ^ 2)) * q11EdgeS005G011082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G011082P01AtanDown ^ 2)) * q11EdgeS005G011082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G011082P01AtanDown ^ 2)) * q11EdgeS005G011082P01AtanH6)) = q11EdgeS005G011082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G011082P01AtanDown ^ 2) 5 0 q11EdgeS005G011082P01AtanH6 q11EdgeS005G011082P01AtanH5 q11EdgeS005G011082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_0480ee7724e943fb : q11EdgeS005G011082P01AtanH4 = N3.frac (3323329344869352988722959) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G011082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082P01AtanH4_exact : hsum (-q11EdgeS005G011082P01AtanDown ^ 2) 4 2 = q11EdgeS005G011082P01AtanH4 := by
  have hBridge1 : q11EdgeS005G011082P01AtanDown = N3.frac (-11626880115) (549755813888) := by simp only [q11EdgeS005G011082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-11626880115 : Int) * (-11626880115 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (135184341208582413225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G011082P01AtanDown * q11EdgeS005G011082P01AtanDown) = N3.frac (135184341208582413225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082P01AtanDown ^ 2) = (q11EdgeS005G011082P01AtanDown * q11EdgeS005G011082P01AtanDown) := pow_two q11EdgeS005G011082P01AtanDown
  have hBridge8 : (q11EdgeS005G011082P01AtanDown ^ 2) = N3.frac (135184341208582413225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G011082P01AtanDown ^ 2)) = N3.frac (-135184341208582413225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (135184341208582413225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G011082P01AtanH4 = N3.frac (3323329344869352988722959) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_0480ee7724e943fb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G011082P01AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G011082P01AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-135184341208582413225 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-135184341208582413225 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G011082P01AtanDown ^ 2)) * q11EdgeS005G011082P01AtanH5) = N3.frac (-135184341208582413225) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-135184341208582413225 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3323329344869352988722959 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G011082P01AtanDown ^ 2)) * q11EdgeS005G011082P01AtanH5)) = N3.frac (3323329344869352988722959) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3323329344869352988722959 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3323329344869352988722959 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G011082P01AtanDown ^ 2)) * q11EdgeS005G011082P01AtanH5)) = q11EdgeS005G011082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G011082P01AtanDown ^ 2) 4 1 q11EdgeS005G011082P01AtanH5 q11EdgeS005G011082P01AtanH4 q11EdgeS005G011082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_2a4aff28a9eb39ad : q11EdgeS005G011082P01AtanH3 = N3.frac (1004432949596469401499811276832553404902978164471) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G011082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082P01AtanH3_exact : hsum (-q11EdgeS005G011082P01AtanDown ^ 2) 3 3 = q11EdgeS005G011082P01AtanH3 := by
  have hBridge1 : q11EdgeS005G011082P01AtanDown = N3.frac (-11626880115) (549755813888) := by simp only [q11EdgeS005G011082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-11626880115 : Int) * (-11626880115 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (135184341208582413225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G011082P01AtanDown * q11EdgeS005G011082P01AtanDown) = N3.frac (135184341208582413225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082P01AtanDown ^ 2) = (q11EdgeS005G011082P01AtanDown * q11EdgeS005G011082P01AtanDown) := pow_two q11EdgeS005G011082P01AtanDown
  have hBridge8 : (q11EdgeS005G011082P01AtanDown ^ 2) = N3.frac (135184341208582413225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G011082P01AtanDown ^ 2)) = N3.frac (-135184341208582413225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (135184341208582413225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G011082P01AtanH3 = N3.frac (1004432949596469401499811276832553404902978164471) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_2a4aff28a9eb39ad
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G011082P01AtanH4 = N3.frac (3323329344869352988722959) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_0480ee7724e943fb
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-135184341208582413225 : Int) * (3323329344869352988722959 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-49918009789479252174577951413024444353636975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G011082P01AtanDown ^ 2)) * q11EdgeS005G011082P01AtanH4) = N3.frac (-49918009789479252174577951413024444353636975) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-49918009789479252174577951413024444353636975 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (1004432949596469401499811276832553404902978164471 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G011082P01AtanDown ^ 2)) * q11EdgeS005G011082P01AtanH4)) = N3.frac (1004432949596469401499811276832553404902978164471) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (1004432949596469401499811276832553404902978164471 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (1004432949596469401499811276832553404902978164471 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G011082P01AtanDown ^ 2)) * q11EdgeS005G011082P01AtanH4)) = q11EdgeS005G011082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G011082P01AtanDown ^ 2) 3 2 q11EdgeS005G011082P01AtanH4 q11EdgeS005G011082P01AtanH3 q11EdgeS005G011082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_bc9e1597d43d1a31 : q11EdgeS005G011082P01AtanH2 = N3.frac (2125058956778596686627315041697385442505476974450805281584328250252538293) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G011082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082P01AtanH2_exact : hsum (-q11EdgeS005G011082P01AtanDown ^ 2) 2 4 = q11EdgeS005G011082P01AtanH2 := by
  have hBridge1 : q11EdgeS005G011082P01AtanDown = N3.frac (-11626880115) (549755813888) := by simp only [q11EdgeS005G011082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-11626880115 : Int) * (-11626880115 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (135184341208582413225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G011082P01AtanDown * q11EdgeS005G011082P01AtanDown) = N3.frac (135184341208582413225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082P01AtanDown ^ 2) = (q11EdgeS005G011082P01AtanDown * q11EdgeS005G011082P01AtanDown) := pow_two q11EdgeS005G011082P01AtanDown
  have hBridge8 : (q11EdgeS005G011082P01AtanDown ^ 2) = N3.frac (135184341208582413225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G011082P01AtanDown ^ 2)) = N3.frac (-135184341208582413225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (135184341208582413225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G011082P01AtanH2 = N3.frac (2125058956778596686627315041697385442505476974450805281584328250252538293) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_bc9e1597d43d1a31
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G011082P01AtanH3 = N3.frac (1004432949596469401499811276832553404902978164471) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_2a4aff28a9eb39ad
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-135184341208582413225 : Int) * (1004432949596469401499811276832553404902978164471 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-135783606579391980517952776787679369892917795534755481145842135528975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G011082P01AtanDown ^ 2)) * q11EdgeS005G011082P01AtanH3) = N3.frac (-135783606579391980517952776787679369892917795534755481145842135528975) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-135783606579391980517952776787679369892917795534755481145842135528975 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2125058956778596686627315041697385442505476974450805281584328250252538293 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G011082P01AtanDown ^ 2)) * q11EdgeS005G011082P01AtanH3)) = N3.frac (2125058956778596686627315041697385442505476974450805281584328250252538293) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2125058956778596686627315041697385442505476974450805281584328250252538293 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2125058956778596686627315041697385442505476974450805281584328250252538293 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G011082P01AtanDown ^ 2)) * q11EdgeS005G011082P01AtanH3)) = q11EdgeS005G011082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G011082P01AtanDown ^ 2) 2 3 q11EdgeS005G011082P01AtanH3 q11EdgeS005G011082P01AtanH2 q11EdgeS005G011082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_c897639ea81493b9 : q11EdgeS005G011082P01AtanH1 = N3.frac (642292485831025328519515555899548419152304112545415416264721058111707722508661478797092667936437) (((231 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G011082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082P01AtanH1_exact : hsum (-q11EdgeS005G011082P01AtanDown ^ 2) 1 5 = q11EdgeS005G011082P01AtanH1 := by
  have hBridge1 : q11EdgeS005G011082P01AtanDown = N3.frac (-11626880115) (549755813888) := by simp only [q11EdgeS005G011082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-11626880115 : Int) * (-11626880115 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (135184341208582413225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G011082P01AtanDown * q11EdgeS005G011082P01AtanDown) = N3.frac (135184341208582413225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082P01AtanDown ^ 2) = (q11EdgeS005G011082P01AtanDown * q11EdgeS005G011082P01AtanDown) := pow_two q11EdgeS005G011082P01AtanDown
  have hBridge8 : (q11EdgeS005G011082P01AtanDown ^ 2) = N3.frac (135184341208582413225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G011082P01AtanDown ^ 2)) = N3.frac (-135184341208582413225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (135184341208582413225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G011082P01AtanH1 = N3.frac (642292485831025328519515555899548419152304112545415416264721058111707722508661478797092667936437) (((231 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_c897639ea81493b9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G011082P01AtanH2 = N3.frac (2125058956778596686627315041697385442505476974450805281584328250252538293) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_bc9e1597d43d1a31
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((77 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-135184341208582413225 : Int) * (2125058956778596686627315041697385442505476974450805281584328250252538293 : Int) * (((77 * 2 ^ 312 : Nat) : Int) : Int) = (-57454939020302400287355553087392606013535689890516565304183497023101462098937213167132424985 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G011082P01AtanDown ^ 2)) * q11EdgeS005G011082P01AtanH2) = N3.frac (-57454939020302400287355553087392606013535689890516565304183497023101462098937213167132424985) (((77 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 312 : Nat) : Int) + (-57454939020302400287355553087392606013535689890516565304183497023101462098937213167132424985 : Int) * 3) * (((231 * 2 ^ 312 : Nat) : Int) : Int) = (642292485831025328519515555899548419152304112545415416264721058111707722508661478797092667936437 : Int) * 3 * ((77 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G011082P01AtanDown ^ 2)) * q11EdgeS005G011082P01AtanH2)) = N3.frac (642292485831025328519515555899548419152304112545415416264721058111707722508661478797092667936437) (((231 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt31 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt32 : (642292485831025328519515555899548419152304112545415416264721058111707722508661478797092667936437 : Int) * ((231 * 2 ^ 312 : Nat) : Int) = (642292485831025328519515555899548419152304112545415416264721058111707722508661478797092667936437 : Int) * ((231 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G011082P01AtanDown ^ 2)) * q11EdgeS005G011082P01AtanH2)) = q11EdgeS005G011082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G011082P01AtanDown ^ 2) 1 4 q11EdgeS005G011082P01AtanH2 q11EdgeS005G011082P01AtanH1 q11EdgeS005G011082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_749a93be106811e3 : q11EdgeS005G011082P01AtanH0 = N3.frac (194144143906978563587084063413953652802633571389840200107571589315214827774410133983986172201658526336386678532775929473) (((77 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G011082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082P01AtanH0_exact : hsum (-q11EdgeS005G011082P01AtanDown ^ 2) 0 6 = q11EdgeS005G011082P01AtanH0 := by
  have hBridge1 : q11EdgeS005G011082P01AtanDown = N3.frac (-11626880115) (549755813888) := by simp only [q11EdgeS005G011082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-11626880115 : Int) * (-11626880115 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (135184341208582413225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G011082P01AtanDown * q11EdgeS005G011082P01AtanDown) = N3.frac (135184341208582413225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082P01AtanDown ^ 2) = (q11EdgeS005G011082P01AtanDown * q11EdgeS005G011082P01AtanDown) := pow_two q11EdgeS005G011082P01AtanDown
  have hBridge8 : (q11EdgeS005G011082P01AtanDown ^ 2) = N3.frac (135184341208582413225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G011082P01AtanDown ^ 2)) = N3.frac (-135184341208582413225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (135184341208582413225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G011082P01AtanH0 = N3.frac (194144143906978563587084063413953652802633571389840200107571589315214827774410133983986172201658526336386678532775929473) (((77 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_749a93be106811e3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G011082P01AtanH1 = N3.frac (642292485831025328519515555899548419152304112545415416264721058111707722508661478797092667936437) (((231 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_c897639ea81493b9
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt22 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-135184341208582413225 : Int) * (642292485831025328519515555899548419152304112545415416264721058111707722508661478797092667936437 : Int) * (((77 * 2 ^ 390 : Nat) : Int) : Int) = (-28942628853429971027046199554076028799383735013521072077600580908089115528119909063331902414337941508384203456059775 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((231 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G011082P01AtanDown ^ 2)) * q11EdgeS005G011082P01AtanH1) = N3.frac (-28942628853429971027046199554076028799383735013521072077600580908089115528119909063331902414337941508384203456059775) (((77 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 390 : Nat) : Int) + (-28942628853429971027046199554076028799383735013521072077600580908089115528119909063331902414337941508384203456059775 : Int) * 1) * (((77 * 2 ^ 390 : Nat) : Int) : Int) = (194144143906978563587084063413953652802633571389840200107571589315214827774410133983986172201658526336386678532775929473 : Int) * 1 * ((77 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G011082P01AtanDown ^ 2)) * q11EdgeS005G011082P01AtanH1)) = N3.frac (194144143906978563587084063413953652802633571389840200107571589315214827774410133983986172201658526336386678532775929473) (((77 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (194144143906978563587084063413953652802633571389840200107571589315214827774410133983986172201658526336386678532775929473 : Int) * ((77 * 2 ^ 390 : Nat) : Int) = (194144143906978563587084063413953652802633571389840200107571589315214827774410133983986172201658526336386678532775929473 : Int) * ((77 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G011082P01AtanDown ^ 2)) * q11EdgeS005G011082P01AtanH1)) = q11EdgeS005G011082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G011082P01AtanDown ^ 2) 0 5 q11EdgeS005G011082P01AtanH1 q11EdgeS005G011082P01AtanH0 q11EdgeS005G011082P01AtanH1_exact hBridge33
theorem q11EdgeS005G011082P01AtanP0_exact : (q11EdgeS005G011082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G011082P01AtanP0 := by
  have hBridge1 : q11EdgeS005G011082P01AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G011082P01AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G011082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_aea70033f6f721d4 : q11EdgeS005G011082P01AtanP1 = N3.frac (135184341208582413225) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G011082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082P01AtanP1_exact : (q11EdgeS005G011082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G011082P01AtanP1 := by
  have hBridge1 : q11EdgeS005G011082P01AtanP1 = N3.frac (135184341208582413225) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_aea70033f6f721d4
  have hBridge2 : q11EdgeS005G011082P01AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G011082P01AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G011082P01AtanDown = N3.frac (-11626880115) (549755813888) := by simp only [q11EdgeS005G011082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-11626880115 : Int) * (-11626880115 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (135184341208582413225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G011082P01AtanDown * q11EdgeS005G011082P01AtanDown) = N3.frac (135184341208582413225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G011082P01AtanDown ^ 2) = (q11EdgeS005G011082P01AtanDown * q11EdgeS005G011082P01AtanDown) := pow_two q11EdgeS005G011082P01AtanDown
  have hBridge10 : (q11EdgeS005G011082P01AtanDown ^ 2) = N3.frac (135184341208582413225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (135184341208582413225 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (135184341208582413225 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G011082P01AtanP0 * (q11EdgeS005G011082P01AtanDown ^ 2)) = N3.frac (135184341208582413225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (135184341208582413225 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (135184341208582413225 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G011082P01AtanP0 * (q11EdgeS005G011082P01AtanDown ^ 2)) = q11EdgeS005G011082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G011082P01AtanDown ^ 2) 0 q11EdgeS005G011082P01AtanP0 q11EdgeS005G011082P01AtanP1 q11EdgeS005G011082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_78d9f1923df8d56e : q11EdgeS005G011082P01AtanP2 = N3.frac (18274806107998433195529242556764654900625) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G011082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082P01AtanP2_exact : (q11EdgeS005G011082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G011082P01AtanP2 := by
  have hBridge1 : q11EdgeS005G011082P01AtanP2 = N3.frac (18274806107998433195529242556764654900625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_78d9f1923df8d56e
  have hBridge2 : q11EdgeS005G011082P01AtanP1 = N3.frac (135184341208582413225) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_aea70033f6f721d4
  have hBridge3 : q11EdgeS005G011082P01AtanDown = N3.frac (-11626880115) (549755813888) := by simp only [q11EdgeS005G011082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-11626880115 : Int) * (-11626880115 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (135184341208582413225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G011082P01AtanDown * q11EdgeS005G011082P01AtanDown) = N3.frac (135184341208582413225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G011082P01AtanDown ^ 2) = (q11EdgeS005G011082P01AtanDown * q11EdgeS005G011082P01AtanDown) := pow_two q11EdgeS005G011082P01AtanDown
  have hBridge10 : (q11EdgeS005G011082P01AtanDown ^ 2) = N3.frac (135184341208582413225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (135184341208582413225 : Int) * (135184341208582413225 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (18274806107998433195529242556764654900625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G011082P01AtanP1 * (q11EdgeS005G011082P01AtanDown ^ 2)) = N3.frac (18274806107998433195529242556764654900625) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (18274806107998433195529242556764654900625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (18274806107998433195529242556764654900625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G011082P01AtanP1 * (q11EdgeS005G011082P01AtanDown ^ 2)) = q11EdgeS005G011082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G011082P01AtanDown ^ 2) 1 q11EdgeS005G011082P01AtanP1 q11EdgeS005G011082P01AtanP2 q11EdgeS005G011082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_cc1a15bce55caad3 : q11EdgeS005G011082P01AtanP3 = N3.frac (2470467624424346179795427971707822658379751880681685060765625) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G011082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082P01AtanP3_exact : (q11EdgeS005G011082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G011082P01AtanP3 := by
  have hBridge1 : q11EdgeS005G011082P01AtanP3 = N3.frac (2470467624424346179795427971707822658379751880681685060765625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_cc1a15bce55caad3
  have hBridge2 : q11EdgeS005G011082P01AtanP2 = N3.frac (18274806107998433195529242556764654900625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_78d9f1923df8d56e
  have hBridge3 : q11EdgeS005G011082P01AtanDown = N3.frac (-11626880115) (549755813888) := by simp only [q11EdgeS005G011082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-11626880115 : Int) * (-11626880115 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (135184341208582413225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G011082P01AtanDown * q11EdgeS005G011082P01AtanDown) = N3.frac (135184341208582413225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G011082P01AtanDown ^ 2) = (q11EdgeS005G011082P01AtanDown * q11EdgeS005G011082P01AtanDown) := pow_two q11EdgeS005G011082P01AtanDown
  have hBridge10 : (q11EdgeS005G011082P01AtanDown ^ 2) = N3.frac (135184341208582413225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (18274806107998433195529242556764654900625 : Int) * (135184341208582413225 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (2470467624424346179795427971707822658379751880681685060765625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G011082P01AtanP2 * (q11EdgeS005G011082P01AtanDown ^ 2)) = N3.frac (2470467624424346179795427971707822658379751880681685060765625) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2470467624424346179795427971707822658379751880681685060765625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (2470467624424346179795427971707822658379751880681685060765625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G011082P01AtanP2 * (q11EdgeS005G011082P01AtanDown ^ 2)) = q11EdgeS005G011082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G011082P01AtanDown ^ 2) 2 q11EdgeS005G011082P01AtanP2 q11EdgeS005G011082P01AtanP3 q11EdgeS005G011082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_7a966e53eb6f2a8b : q11EdgeS005G011082P01AtanP4 = N3.frac (333968538284936841568175522792828753778419560428647641458464099112049828625390625) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G011082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082P01AtanP4_exact : (q11EdgeS005G011082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G011082P01AtanP4 := by
  have hBridge1 : q11EdgeS005G011082P01AtanP4 = N3.frac (333968538284936841568175522792828753778419560428647641458464099112049828625390625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_7a966e53eb6f2a8b
  have hBridge2 : q11EdgeS005G011082P01AtanP3 = N3.frac (2470467624424346179795427971707822658379751880681685060765625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_cc1a15bce55caad3
  have hBridge3 : q11EdgeS005G011082P01AtanDown = N3.frac (-11626880115) (549755813888) := by simp only [q11EdgeS005G011082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-11626880115 : Int) * (-11626880115 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (135184341208582413225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G011082P01AtanDown * q11EdgeS005G011082P01AtanDown) = N3.frac (135184341208582413225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G011082P01AtanDown ^ 2) = (q11EdgeS005G011082P01AtanDown * q11EdgeS005G011082P01AtanDown) := pow_two q11EdgeS005G011082P01AtanDown
  have hBridge10 : (q11EdgeS005G011082P01AtanDown ^ 2) = N3.frac (135184341208582413225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2470467624424346179795427971707822658379751880681685060765625 : Int) * (135184341208582413225 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (333968538284936841568175522792828753778419560428647641458464099112049828625390625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G011082P01AtanP3 * (q11EdgeS005G011082P01AtanDown ^ 2)) = N3.frac (333968538284936841568175522792828753778419560428647641458464099112049828625390625) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (333968538284936841568175522792828753778419560428647641458464099112049828625390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (333968538284936841568175522792828753778419560428647641458464099112049828625390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G011082P01AtanP3 * (q11EdgeS005G011082P01AtanDown ^ 2)) = q11EdgeS005G011082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G011082P01AtanDown ^ 2) 3 q11EdgeS005G011082P01AtanP3 q11EdgeS005G011082P01AtanP4 q11EdgeS005G011082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_5f06e892c3cc0e40 : q11EdgeS005G011082P01AtanP5 = N3.frac (45147316832442420810713143702078578509891121485328497772517788589232141636703300439334786070791015625) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G011082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082P01AtanP5_exact : (q11EdgeS005G011082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G011082P01AtanP5 := by
  have hBridge1 : q11EdgeS005G011082P01AtanP5 = N3.frac (45147316832442420810713143702078578509891121485328497772517788589232141636703300439334786070791015625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_5f06e892c3cc0e40
  have hBridge2 : q11EdgeS005G011082P01AtanP4 = N3.frac (333968538284936841568175522792828753778419560428647641458464099112049828625390625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_7a966e53eb6f2a8b
  have hBridge3 : q11EdgeS005G011082P01AtanDown = N3.frac (-11626880115) (549755813888) := by simp only [q11EdgeS005G011082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-11626880115 : Int) * (-11626880115 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (135184341208582413225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G011082P01AtanDown * q11EdgeS005G011082P01AtanDown) = N3.frac (135184341208582413225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G011082P01AtanDown ^ 2) = (q11EdgeS005G011082P01AtanDown * q11EdgeS005G011082P01AtanDown) := pow_two q11EdgeS005G011082P01AtanDown
  have hBridge10 : (q11EdgeS005G011082P01AtanDown ^ 2) = N3.frac (135184341208582413225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (333968538284936841568175522792828753778419560428647641458464099112049828625390625 : Int) * (135184341208582413225 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (45147316832442420810713143702078578509891121485328497772517788589232141636703300439334786070791015625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G011082P01AtanP4 * (q11EdgeS005G011082P01AtanDown ^ 2)) = N3.frac (45147316832442420810713143702078578509891121485328497772517788589232141636703300439334786070791015625) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (45147316832442420810713143702078578509891121485328497772517788589232141636703300439334786070791015625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (45147316832442420810713143702078578509891121485328497772517788589232141636703300439334786070791015625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G011082P01AtanP4 * (q11EdgeS005G011082P01AtanDown ^ 2)) = q11EdgeS005G011082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G011082P01AtanDown ^ 2) 4 q11EdgeS005G011082P01AtanP4 q11EdgeS005G011082P01AtanP5 q11EdgeS005G011082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_eae41298537cda76 : q11EdgeS005G011082P01AtanP6 = N3.frac (6103210283328872373285445174963301412682153593915788791309249658468464191358805434735059172314515188321033848711181640625) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G011082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082P01AtanP6_exact : (q11EdgeS005G011082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G011082P01AtanP6 := by
  have hBridge1 : q11EdgeS005G011082P01AtanP6 = N3.frac (6103210283328872373285445174963301412682153593915788791309249658468464191358805434735059172314515188321033848711181640625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_eae41298537cda76
  have hBridge2 : q11EdgeS005G011082P01AtanP5 = N3.frac (45147316832442420810713143702078578509891121485328497772517788589232141636703300439334786070791015625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_5f06e892c3cc0e40
  have hBridge3 : q11EdgeS005G011082P01AtanDown = N3.frac (-11626880115) (549755813888) := by simp only [q11EdgeS005G011082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-11626880115 : Int) * (-11626880115 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (135184341208582413225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G011082P01AtanDown * q11EdgeS005G011082P01AtanDown) = N3.frac (135184341208582413225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G011082P01AtanDown ^ 2) = (q11EdgeS005G011082P01AtanDown * q11EdgeS005G011082P01AtanDown) := pow_two q11EdgeS005G011082P01AtanDown
  have hBridge10 : (q11EdgeS005G011082P01AtanDown ^ 2) = N3.frac (135184341208582413225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (45147316832442420810713143702078578509891121485328497772517788589232141636703300439334786070791015625 : Int) * (135184341208582413225 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (6103210283328872373285445174963301412682153593915788791309249658468464191358805434735059172314515188321033848711181640625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G011082P01AtanP5 * (q11EdgeS005G011082P01AtanDown ^ 2)) = N3.frac (6103210283328872373285445174963301412682153593915788791309249658468464191358805434735059172314515188321033848711181640625) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6103210283328872373285445174963301412682153593915788791309249658468464191358805434735059172314515188321033848711181640625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (6103210283328872373285445174963301412682153593915788791309249658468464191358805434735059172314515188321033848711181640625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G011082P01AtanP5 * (q11EdgeS005G011082P01AtanDown ^ 2)) = q11EdgeS005G011082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G011082P01AtanDown ^ 2) 5 q11EdgeS005G011082P01AtanP5 q11EdgeS005G011082P01AtanP6 q11EdgeS005G011082P01AtanP5_exact hBridge19
def q11EdgeS005G011082P01AtanSeries : QI := ⟨((-8868915227139564186363171254754247174088165432823155366776188407069255942324768364453908455164756948985861191512230260547856498562466652601221531173075815 : Rat) / (1001 * 2 ^ 507)), ((-8868915226758110292447664574857232372358431213837195903364764470041987955312140470807303788309680768875798553152522951303003393045612665139227220431914137 : Rat) / (1001 * 2 ^ 507))⟩
def q11EdgeS005G011082P01AtanShifted : QI := ⟨((88496644787194233876087799496889196889729245474779938840142628860124200375141446862855544329937553943426937569086943580874233239874032642233601389373763626547228080448621 : Rat) / (477313995361328125 * 2 ^ 507)), ((17699328957475225053409595543118067236227059440077475012404387688481317601918046819819379482320596260933288120807176843796714964108377199932646266967376710756483968825527 : Rat) / (95462799072265625 * 2 ^ 507))⟩
def q11EdgeS005G011082P01AtanPositive : QI := ⟨((88496644787194233876087799496889196889729245474779938840142628860124200375141446862855544329937553943426937569086943580874233239874032642233601389373763626547228080448621 : Rat) / (477313995361328125 * 2 ^ 507)), ((17699328957475225053409595543118067236227059440077475012404387688481317601918046819819379482320596260933288120807176843796714964108377199932646266967376710756483968825527 : Rat) / (95462799072265625 * 2 ^ 507))⟩
def q11EdgeS005G011082P01AtanValue : QI := ⟨((486535643165 : Rat) / 1099511627776), ((486535643167 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_a51dc95c8ab9c4a6 : q11EdgeS005G011082P01AtanSeries.lo = N3.frac (-8868915227139564186363171254754247174088165432823155366776188407069255942324768364453908455164756948985861191512230260547856498562466652601221531173075815) (((1001 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G011082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_177e6d812dfeb18c : q11EdgeS005G011082P01AtanSeries.hi = N3.frac (-8868915226758110292447664574857232372358431213837195903364764470041987955312140470807303788309680768875798553152522951303003393045612665139227220431914137) (((1001 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G011082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082P01AtanSeries_exact : atser q11EdgeS005G011082P01AtanRatio = q11EdgeS005G011082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G011082P01AtanRatio q11EdgeS005G011082P01AtanDown q11EdgeS005G011082P01AtanUp q11EdgeS005G011082P01AtanH0 q11EdgeS005G011082P01AtanP6 q11EdgeS005G011082P01AtanSeries
    q11EdgeS005G011082P01AtanDown_exact q11EdgeS005G011082P01AtanUp_exact q11EdgeS005G011082P01AtanH0_exact q11EdgeS005G011082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G011082P01AtanDown = N3.frac (-11626880115) (549755813888) := by simp only [q11EdgeS005G011082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G011082P01AtanUp = N3.frac (-23253760229) (1099511627776) := by simp only [q11EdgeS005G011082P01AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G011082P01AtanH0 = N3.frac (194144143906978563587084063413953652802633571389840200107571589315214827774410133983986172201658526336386678532775929473) (((77 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_749a93be106811e3
  have hBridge7 : q11EdgeS005G011082P01AtanP6 = N3.frac (6103210283328872373285445174963301412682153593915788791309249658468464191358805434735059172314515188321033848711181640625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_eae41298537cda76
  have hInt8 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-11626880115 : Int) * 1 < (0 : Int) * 549755813888 := by decide +kernel
  have hBridge11 : q11EdgeS005G011082P01AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : (((77 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt15 : (-11626880115 : Int) * (194144143906978563587084063413953652802633571389840200107571589315214827774410133983986172201658526336386678532775929473 : Int) * (((77 * 2 ^ 429 : Nat) : Int) : Int) = (-2257290686235747470701930767741096739302554290823965935658344972748017748003438892672894554006429289880738073583629830140266129395 : Int) * 549755813888 * ((77 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G011082P01AtanDown * q11EdgeS005G011082P01AtanH0) = N3.frac (-2257290686235747470701930767741096739302554290823965935658344972748017748003438892672894554006429289880738073583629830140266129395) (((77 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G011082P01AtanDown) = N3.frac (11626880115) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-11626880115) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11626880115 : Int) * (6103210283328872373285445174963301412682153593915788791309249658468464191358805434735059172314515188321033848711181640625 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (70961294280899982202325399723703505049865540436475269682213399669617527661099249739274989783931995168955308691821956195535888671875 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G011082P01AtanDown) * q11EdgeS005G011082P01AtanP6) = N3.frac (70961294280899982202325399723703505049865540436475269682213399669617527661099249739274989783931995168955308691821956195535888671875) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (70961294280899982202325399723703505049865540436475269682213399669617527661099249739274989783931995168955308691821956195535888671875 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (70961294280899982202325399723703505049865540436475269682213399669617527661099249739274989783931995168955308691821956195535888671875 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G011082P01AtanDown) * q11EdgeS005G011082P01AtanP6) / (13 : Rat)) = N3.frac (70961294280899982202325399723703505049865540436475269682213399669617527661099249739274989783931995168955308691821956195535888671875) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((77 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt33 : ((-2257290686235747470701930767741096739302554290823965935658344972748017748003438892672894554006429289880738073583629830140266129395 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (70961294280899982202325399723703505049865540436475269682213399669617527661099249739274989783931995168955308691821956195535888671875 : Int) * ((77 * 2 ^ 429 : Nat) : Int)) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (-8868915227139564186363171254754247174088165432823155366776188407069255942324768364453908455164756948985861191512230260547856498562466652601221531173075815 : Int) * ((77 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G011082P01AtanDown * q11EdgeS005G011082P01AtanH0) - (((-q11EdgeS005G011082P01AtanDown) * q11EdgeS005G011082P01AtanP6) / (13 : Rat))) = N3.frac (-8868915227139564186363171254754247174088165432823155366776188407069255942324768364453908455164756948985861191512230260547856498562466652601221531173075815) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((77 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt36 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt38 : ((-2257290686235747470701930767741096739302554290823965935658344972748017748003438892672894554006429289880738073583629830140266129395 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (70961294280899982202325399723703505049865540436475269682213399669617527661099249739274989783931995168955308691821956195535888671875 : Int) * ((77 * 2 ^ 429 : Nat) : Int)) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (-8868915227139564186352243215434988576829007321265705026998509113842038750793707500904787355904947664526012843085504733291837381023926071347109004317607065 : Int) * ((77 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G011082P01AtanDown * q11EdgeS005G011082P01AtanH0) + (((-q11EdgeS005G011082P01AtanDown) * q11EdgeS005G011082P01AtanP6) / (13 : Rat))) = N3.frac (-8868915227139564186352243215434988576829007321265705026998509113842038750793707500904787355904947664526012843085504733291837381023926071347109004317607065) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-23253760229 : Int) * 549755813888 - (-11626880115 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge44 : (q11EdgeS005G011082P01AtanUp - q11EdgeS005G011082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt48 : ((-8868915227139564186352243215434988576829007321265705026998509113842038750793707500904787355904947664526012843085504733291837381023926071347109004317607065 : Int) * 1099511627776 + (1 : Int) * ((1001 * 2 ^ 507 : Nat) : Int)) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (-8868915226758110292447664574857232372358431213837195903364764470041987955312140470807303788309680768875798553152522951303003393045612665139227220431914137 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G011082P01AtanDown * q11EdgeS005G011082P01AtanH0) + (((-q11EdgeS005G011082P01AtanDown) * q11EdgeS005G011082P01AtanP6) / (13 : Rat))) + (q11EdgeS005G011082P01AtanUp - q11EdgeS005G011082P01AtanDown)) = N3.frac (-8868915226758110292447664574857232372358431213837195903364764470041987955312140470807303788309680768875798553152522951303003393045612665139227220431914137) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G011082P01AtanSeries.lo = N3.frac (-8868915227139564186363171254754247174088165432823155366776188407069255942324768364453908455164756948985861191512230260547856498562466652601221531173075815) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a51dc95c8ab9c4a6
  have hBridge53 : q11EdgeS005G011082P01AtanSeries.hi = N3.frac (-8868915226758110292447664574857232372358431213837195903364764470041987955312140470807303788309680768875798553152522951303003393045612665139227220431914137) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_177e6d812dfeb18c
  have hInt54 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt55 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt56 : (-8868915227139564186363171254754247174088165432823155366776188407069255942324768364453908455164756948985861191512230260547856498562466652601221531173075815 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) = (-8868915227139564186363171254754247174088165432823155366776188407069255942324768364453908455164756948985861191512230260547856498562466652601221531173075815 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G011082P01AtanDown * q11EdgeS005G011082P01AtanH0) - (((-q11EdgeS005G011082P01AtanDown) * q11EdgeS005G011082P01AtanP6) / (13 : Rat))) = q11EdgeS005G011082P01AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt59 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt60 : (-8868915226758110292447664574857232372358431213837195903364764470041987955312140470807303788309680768875798553152522951303003393045612665139227220431914137 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) = (-8868915226758110292447664574857232372358431213837195903364764470041987955312140470807303788309680768875798553152522951303003393045612665139227220431914137 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G011082P01AtanDown * q11EdgeS005G011082P01AtanH0) + (((-q11EdgeS005G011082P01AtanDown) * q11EdgeS005G011082P01AtanP6) / (13 : Rat))) + (q11EdgeS005G011082P01AtanUp - q11EdgeS005G011082P01AtanDown)) = q11EdgeS005G011082P01AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_97bd65932c6a54bd : q11EdgeS005G011082P01AtanShifted.lo = N3.frac (88496644787194233876087799496889196889729245474779938840142628860124200375141446862855544329937553943426937569086943580874233239874032642233601389373763626547228080448621) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G011082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_49ebe1512f71fc0c : q11EdgeS005G011082P01AtanShifted.hi = N3.frac (17699328957475225053409595543118067236227059440077475012404387688481317601918046819819379482320596260933288120807176843796714964108377199932646266967376710756483968825527) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G011082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082P01AtanShifted_exact : atanS q11EdgeS005G011082P01AtanReduced = q11EdgeS005G011082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G011082P01AtanReduced q11EdgeS005G011082P01AtanRatio q11EdgeS005G011082P01AtanIndex q11EdgeS005G011082P01AtanSeries q11EdgeS005G011082P01AtanShifted
    q11EdgeS005G011082P01AtanIndex_exact q11EdgeS005G011082P01AtanRatio_exact q11EdgeS005G011082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G011082P01AtanSeries.lo = N3.frac (-8868915227139564186363171254754247174088165432823155366776188407069255942324768364453908455164756948985861191512230260547856498562466652601221531173075815) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a51dc95c8ab9c4a6
  have hBridge9 : q11EdgeS005G011082P01AtanSeries.hi = N3.frac (-8868915226758110292447664574857232372358431213837195903364764470041987955312140470807303788309680768875798553152522951303003393045612665139227220431914137) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_177e6d812dfeb18c
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt12 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((463647609000806116214 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) + (-8868915227139564186363171254754247174088165432823155366776188407069255942324768364453908455164756948985861191512230260547856498562466652601221531173075815 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (88496644787194233876087799496889196889729245474779938840142628860124200375141446862855544329937553943426937569086943580874233239874032642233601389373763626547228080448621 : Int) * 1000000000000000000000 * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS005G011082P01AtanSeries.lo) = N3.frac (88496644787194233876087799496889196889729245474779938840142628860124200375141446862855544329937553943426937569086943580874233239874032642233601389373763626547228080448621) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt17 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt18 : ((463647609000806116215 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) + (-8868915226758110292447664574857232372358431213837195903364764470041987955312140470807303788309680768875798553152522951303003393045612665139227220431914137 : Int) * 1000000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (17699328957475225053409595543118067236227059440077475012404387688481317601918046819819379482320596260933288120807176843796714964108377199932646266967376710756483968825527 : Int) * 1000000000000000000000 * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS005G011082P01AtanSeries.hi) = N3.frac (17699328957475225053409595543118067236227059440077475012404387688481317601918046819819379482320596260933288120807176843796714964108377199932646266967376710756483968825527) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G011082P01AtanShifted.lo = N3.frac (88496644787194233876087799496889196889729245474779938840142628860124200375141446862855544329937553943426937569086943580874233239874032642233601389373763626547228080448621) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_97bd65932c6a54bd
  have hBridge21 : q11EdgeS005G011082P01AtanShifted.hi = N3.frac (17699328957475225053409595543118067236227059440077475012404387688481317601918046819819379482320596260933288120807176843796714964108377199932646266967376710756483968825527) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_49ebe1512f71fc0c
  have hInt22 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (88496644787194233876087799496889196889729245474779938840142628860124200375141446862855544329937553943426937569086943580874233239874032642233601389373763626547228080448621 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (88496644787194233876087799496889196889729245474779938840142628860124200375141446862855544329937553943426937569086943580874233239874032642233601389373763626547228080448621 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS005G011082P01AtanSeries.lo) = q11EdgeS005G011082P01AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt27 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt28 : (17699328957475225053409595543118067236227059440077475012404387688481317601918046819819379482320596260933288120807176843796714964108377199932646266967376710756483968825527 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (17699328957475225053409595543118067236227059440077475012404387688481317601918046819819379482320596260933288120807176843796714964108377199932646266967376710756483968825527 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS005G011082P01AtanSeries.hi) = q11EdgeS005G011082P01AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G011082P01AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_e5f8e1b73b1ee60b : q11EdgeS005G011082P01AtanPositive.lo = N3.frac (88496644787194233876087799496889196889729245474779938840142628860124200375141446862855544329937553943426937569086943580874233239874032642233601389373763626547228080448621) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G011082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bcd1e7b546afe348 : q11EdgeS005G011082P01AtanPositive.hi = N3.frac (17699328957475225053409595543118067236227059440077475012404387688481317601918046819819379482320596260933288120807176843796714964108377199932646266967376710756483968825527) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G011082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082P01AtanPositive_exact : atanP q11EdgeS005G011082P01AtanMagnitude = q11EdgeS005G011082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G011082P01AtanMagnitude q11EdgeS005G011082P01AtanReduced q11EdgeS005G011082P01AtanShifted q11EdgeS005G011082P01AtanPositive
    q11EdgeS005G011082P01AtanReduced_exact q11EdgeS005G011082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G011082P01AtanMagnitude = N3.frac (201498357892430626487) (425245415806250000000) := by simp only [q11EdgeS005G011082P01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (425245415806250000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (201498357892430626487 : Int) * 1 ≤ (1 : Int) * 425245415806250000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G011082P01AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G011082P01AtanShifted.lo = N3.frac (88496644787194233876087799496889196889729245474779938840142628860124200375141446862855544329937553943426937569086943580874233239874032642233601389373763626547228080448621) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_97bd65932c6a54bd
  have hBridge10 : q11EdgeS005G011082P01AtanShifted.hi = N3.frac (17699328957475225053409595543118067236227059440077475012404387688481317601918046819819379482320596260933288120807176843796714964108377199932646266967376710756483968825527) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_49ebe1512f71fc0c
  have hBridge11 : q11EdgeS005G011082P01AtanPositive.lo = N3.frac (88496644787194233876087799496889196889729245474779938840142628860124200375141446862855544329937553943426937569086943580874233239874032642233601389373763626547228080448621) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e5f8e1b73b1ee60b
  have hBridge12 : q11EdgeS005G011082P01AtanPositive.hi = N3.frac (17699328957475225053409595543118067236227059440077475012404387688481317601918046819819379482320596260933288120807176843796714964108377199932646266967376710756483968825527) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_bcd1e7b546afe348
  have hInt13 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt14 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt15 : (88496644787194233876087799496889196889729245474779938840142628860124200375141446862855544329937553943426937569086943580874233239874032642233601389373763626547228080448621 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (88496644787194233876087799496889196889729245474779938840142628860124200375141446862855544329937553943426937569086943580874233239874032642233601389373763626547228080448621 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G011082P01AtanShifted.lo = q11EdgeS005G011082P01AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt18 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt19 : (17699328957475225053409595543118067236227059440077475012404387688481317601918046819819379482320596260933288120807176843796714964108377199932646266967376710756483968825527 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (17699328957475225053409595543118067236227059440077475012404387688481317601918046819819379482320596260933288120807176843796714964108377199932646266967376710756483968825527 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G011082P01AtanShifted.hi = q11EdgeS005G011082P01AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G011082P01AtanValue_exact : atanI q11EdgeS005G011082P01AtanArgument = q11EdgeS005G011082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G011082P01AtanArgument q11EdgeS005G011082P01AtanMagnitude q11EdgeS005G011082P01AtanPositive q11EdgeS005G011082P01AtanValue
    q11EdgeS005G011082P01AtanMagnitude_exact q11EdgeS005G011082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G011082P01AtanArgument = N3.frac (201498357892430626487) (425245415806250000000) := by simp only [q11EdgeS005G011082P01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (425245415806250000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 425245415806250000000 ≤ (201498357892430626487 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G011082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G011082P01AtanPositive.lo = N3.frac (88496644787194233876087799496889196889729245474779938840142628860124200375141446862855544329937553943426937569086943580874233239874032642233601389373763626547228080448621) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e5f8e1b73b1ee60b
  have hBridge10 : q11EdgeS005G011082P01AtanPositive.hi = N3.frac (17699328957475225053409595543118067236227059440077475012404387688481317601918046819819379482320596260933288120807176843796714964108377199932646266967376710756483968825527) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_bcd1e7b546afe348
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (486535643165 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) ≤ (88496644787194233876087799496889196889729245474779938840142628860124200375141446862855544329937553943426937569086943580874233239874032642233601389373763626547228080448621 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 50394525799703514101411107243371204030625810927452663302374647183733090339677283343270257596098376221675862138273831937449597920786542627877036721843713274799156044496896 rfl
  have hInt13 : (88496644787194233876087799496889196889729245474779938840142628860124200375141446862855544329937553943426937569086943580874233239874032642233601389373763626547228080448621 : Int) * 1099511627776 < ((486535643165 : Int)+1) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 149597173327740212209819537686098202180852380484236048506266384277706724736072181344117032590561173418707290377087961951724381193131382081985137113420286725200843955503103 rfl
  have hBridge14 : (rdn q11EdgeS005G011082P01AtanPositive.lo) = N3.frac (486535643165) 1099511627776 := root129_rdn_cert (486535643165 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((486535643167 : Int)-1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) < (17699328957475225053409595543118067236227059440077475012404387688481317601918046819819379482320596260933288120807176843796714964108377199932646266967376710756483968825527 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 10078905205065230525866049814696187683806704440877427224815250594178676378550041096518173277714635506258929535462067695997575405997556525496792051289616909804030711037951 rfl
  have hInt17 : (17699328957475225053409595543118067236227059440077475012404387688481317601918046819819379482320596260933288120807176843796714964108377199932646266967376710756483968825527 : Int) * 1099511627776 ≤ (486535643167 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 29919434620423514736380079171197693558488933841460315136912955698109286636599851840959284759617274421817700967610291081837220416786028416475642715763183090195969288962048 rfl
  have hBridge18 : (rup q11EdgeS005G011082P01AtanPositive.hi) = N3.frac (486535643167) 1099511627776 := root129_rup_cert (486535643167 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G011082P01AtanValue.lo = N3.frac (486535643165) (1099511627776) := by simp only [q11EdgeS005G011082P01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G011082P01AtanValue.hi = N3.frac (486535643167) (1099511627776) := by simp only [q11EdgeS005G011082P01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (486535643165 : Int) * 1099511627776 = (486535643165 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G011082P01AtanPositive.lo) = q11EdgeS005G011082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (486535643167 : Int) * 1099511627776 = (486535643167 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G011082P01AtanPositive.hi) = q11EdgeS005G011082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G011082P01 : EV := ⟨⟨((22880054285 : Rat) / 274877906944), ((91520217145 : Rat) / 1099511627776)⟩, ⟨((121962850873 : Rat) / 549755813888), ((487851403501 : Rat) / 2199023255552)⟩, ⟨((486535643165 : Rat) / 1099511627776), ((486535643167 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G011082P01AtU_exact : edge q11EdgeS005G011082P01U q11EdgeS005G011082Y = q11EdgeS005G011082P01 := by
  refine q11Edge082_exact q11EdgeS005G011082P01U q11EdgeS005G011082Y q11EdgeS005G011082P01LogArgument q11EdgeS005G011082P01AtanArgument q11EdgeS005G011082P01LogValue q11EdgeS005G011082P01AtanValue q11EdgeS005G011082P01
    q11EdgeS005G011082P01LogArgument_exact q11EdgeS005G011082P01AtanArgument_exact q11EdgeS005G011082P01LogValue_exact q11EdgeS005G011082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G011082P01U = N3.frac (201498357892430626487) (376942863875798502500) := by simp only [q11EdgeS005G011082P01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G011082Y = N3.frac (170098166322500000) (150777145550319401) := by simp only [q11EdgeS005G011082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt17 : 0 < (376942863875798502500 : Int) := by decide +kernel
  have hInt18 : (0 : Int) * 376942863875798502500 ≤ (201498357892430626487 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G011082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (150777145550319401 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 150777145550319401 ≤ (170098166322500000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G011082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G011082P01LogValue.lo = N3.frac (121962850873) (274877906944) := by simp only [q11EdgeS005G011082P01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G011082P01LogValue.hi = N3.frac (487851403501) (1099511627776) := by simp only [q11EdgeS005G011082P01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (121962850873 : Int) * (549755813888 : Int) = (121962850873 : Int) * 2 * 274877906944 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082P01LogValue.lo) = N3.frac (121962850873) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (487851403501 : Int) * (2199023255552 : Int) = (487851403501 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082P01LogValue.hi) = N3.frac (487851403501) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G011082P01AtanValue.lo = N3.frac (486535643165) (1099511627776) := by simp only [q11EdgeS005G011082P01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G011082P01AtanValue.hi = N3.frac (486535643167) (1099511627776) := by simp only [q11EdgeS005G011082P01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((121962850873 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-427792963015 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082P01LogValue.lo) - (1 : Rat)) = N3.frac (-427792963015) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (376942863875798502500 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (41445306183862639977555820544000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (201498357892430626487 : Int) * (-427792963015 : Int) * (41445306183862639977555820544000 : Int) = (-17239915913091961669041294075661 : Int) * 376942863875798502500 * 549755813888 := by decide +kernel
  have hBridge47 : (q11EdgeS005G011082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082P01LogValue.lo) - (1 : Rat))) = N3.frac (-17239915913091961669041294075661) (41445306183862639977555820544000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (150777145550319401 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (5180663272982829997194477568 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (170098166322500000 : Int) * (486535643165 : Int) * (5180663272982829997194477568 : Int) = (2586213148528271259709765625 : Int) * 150777145550319401 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G011082Y * q11EdgeS005G011082P01AtanValue.lo) = N3.frac (2586213148528271259709765625) (5180663272982829997194477568) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (41445306183862639977555820544000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (5180663272982829997194477568 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (41445306183862639977555820544000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-17239915913091961669041294075661 : Int) * 5180663272982829997194477568 + (2586213148528271259709765625 : Int) * 41445306183862639977555820544000) * (41445306183862639977555820544000 : Int) = (3449789275134208408636830924339 : Int) * 41445306183862639977555820544000 * 5180663272982829997194477568 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G011082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G011082Y * q11EdgeS005G011082P01AtanValue.lo)) = N3.frac (3449789275134208408636830924339) (41445306183862639977555820544000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((487851403501 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1711171852051 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082P01LogValue.hi) - (1 : Rat)) = N3.frac (-1711171852051) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (376942863875798502500 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (828906123677252799551116410880000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (201498357892430626487 : Int) * (-1711171852051 : Int) * (828906123677252799551116410880000 : Int) = (-344798318260025748159794005874837 : Int) * 376942863875798502500 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G011082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082P01LogValue.hi) - (1 : Rat))) = N3.frac (-344798318260025748159794005874837) (828906123677252799551116410880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (150777145550319401 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (5180663272982829997194477568 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (170098166322500000 : Int) * (486535643167 : Int) * (5180663272982829997194477568 : Int) = (2586213148538902395104921875 : Int) * 150777145550319401 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G011082Y * q11EdgeS005G011082P01AtanValue.hi) = N3.frac (2586213148538902395104921875) (5180663272982829997194477568) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (828906123677252799551116410880000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (5180663272982829997194477568 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (828906123677252799551116410880000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-344798318260025748159794005874837 : Int) * 5180663272982829997194477568 + (2586213148538902395104921875 : Int) * 828906123677252799551116410880000) * (828906123677252799551116410880000 : Int) = (68995785506198635056993494125163 : Int) * 828906123677252799551116410880000 * 5180663272982829997194477568 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G011082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G011082Y * q11EdgeS005G011082P01AtanValue.hi)) = N3.frac (68995785506198635056993494125163) (828906123677252799551116410880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (41445306183862639977555820544000 : Nat) := by decide +kernel
  have hInt79 : (91520217140 : Int) * 41445306183862639977555820544000 ≤ (3449789275134208408636830924339 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (3449789275134208408636830924339 : Int) * 1099511627776 < ((91520217140 : Int)+1) * 41445306183862639977555820544000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G011082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G011082Y * q11EdgeS005G011082P01AtanValue.lo))) = N3.frac (91520217140) 1099511627776 := root129_rdn_cert (91520217140 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (828906123677252799551116410880000 : Nat) := by decide +kernel
  have hInt83 : ((91520217145 : Int)-1) * 828906123677252799551116410880000 < (68995785506198635056993494125163 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (68995785506198635056993494125163 : Int) * 1099511627776 ≤ (91520217145 : Int) * 828906123677252799551116410880000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G011082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G011082Y * q11EdgeS005G011082P01AtanValue.hi))) = N3.frac (91520217145) 1099511627776 := root129_rup_cert (91520217145 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G011082P01.g.lo = N3.frac (22880054285) (274877906944) := by simp only [q11EdgeS005G011082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (91520217140 : Int) * 274877906944 = (22880054285 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G011082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G011082Y * q11EdgeS005G011082P01AtanValue.lo))) = q11EdgeS005G011082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G011082P01.g.hi = N3.frac (91520217145) (1099511627776) := by simp only [q11EdgeS005G011082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (91520217145 : Int) * 1099511627776 = (91520217145 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G011082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G011082Y * q11EdgeS005G011082P01AtanValue.hi))) = q11EdgeS005G011082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G011082P01.l.lo = N3.frac (121962850873) (549755813888) := by simp only [q11EdgeS005G011082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (121962850873 : Int) * 549755813888 = (121962850873 : Int) * 549755813888 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082P01LogValue.lo) = q11EdgeS005G011082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G011082P01.l.hi = N3.frac (487851403501) (2199023255552) := by simp only [q11EdgeS005G011082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (487851403501 : Int) * 2199023255552 = (487851403501 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082P01LogValue.hi) = q11EdgeS005G011082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G011082P01.a.lo = N3.frac (486535643165) (1099511627776) := by simp only [q11EdgeS005G011082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (486535643165 : Int) * 1099511627776 = (486535643165 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G011082P01AtanValue.lo = q11EdgeS005G011082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G011082P01.a.hi = N3.frac (486535643167) (1099511627776) := by simp only [q11EdgeS005G011082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (486535643167 : Int) * 1099511627776 = (486535643167 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G011082P01AtanValue.hi = q11EdgeS005G011082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G011082P01_exact : edge (q11EdgeS005G011082X - pinnedEdge 1) q11EdgeS005G011082Y = q11EdgeS005G011082P01 := by
  rw [q11EdgeS005G011082P01U_exact]
  exact q11EdgeS005G011082P01AtU_exact

end Li2Lean.P0.Q11Data
end
