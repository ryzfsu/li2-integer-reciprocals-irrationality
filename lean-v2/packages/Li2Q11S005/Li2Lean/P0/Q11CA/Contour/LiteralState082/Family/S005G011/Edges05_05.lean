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

def q11EdgeS005G011082P05U : Rat := ((13026925954531375237 : Rat) / 376942863875798502500)
def q11EdgeS005G011082P05LogArgument : Rat := ((181003364464055300519387721261838496806169 : Rat) / 142085922626888759653948331981242506250000)
def q11EdgeS005G011082P05AtanArgument : Rat := ((1002071227271644249 : Rat) / 32711185831250000000)
theorem q11EdgeS005G011082P05U_exact : q11EdgeS005G011082X - pinnedEdge 5 = q11EdgeS005G011082P05U := by
  have hBridge1 : q11EdgeS005G011082X = N3.frac (685703863691710129849) (753885727751597005000) := by simp only [q11EdgeS005G011082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (753885727751597005000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (376942863875798502500 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((685703863691710129849 : Int) * 32 - (28 : Int) * 753885727751597005000) * (376942863875798502500 : Int) = (13026925954531375237 : Int) * 753885727751597005000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G011082X - pinnedEdge 5) = N3.frac (13026925954531375237) (376942863875798502500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G011082P05U = N3.frac (13026925954531375237) (376942863875798502500) := by simp only [q11EdgeS005G011082P05U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (376942863875798502500 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (376942863875798502500 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (13026925954531375237 : Int) * 376942863875798502500 = (13026925954531375237 : Int) * 376942863875798502500 := by decide +kernel
  have hBridge12 : (q11EdgeS005G011082X - pinnedEdge 5) = q11EdgeS005G011082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G011082P05LogArgument_exact : q11EdgeS005G011082P05U ^ 2 + q11EdgeS005G011082Y ^ 2 = q11EdgeS005G011082P05LogArgument := by
  have hBridge1 : q11EdgeS005G011082P05U = N3.frac (13026925954531375237) (376942863875798502500) := by simp only [q11EdgeS005G011082P05U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (376942863875798502500 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (376942863875798502500 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (142085922626888759653948331981242506250000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (13026925954531375237 : Int) * (13026925954531375237 : Int) * (142085922626888759653948331981242506250000 : Int) = (169700799824843181848658761838496806169 : Int) * 376942863875798502500 * 376942863875798502500 := by decide +kernel
  have hBridge6 : (q11EdgeS005G011082P05U * q11EdgeS005G011082P05U) = N3.frac (169700799824843181848658761838496806169) (142085922626888759653948331981242506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082P05U ^ 2) = (q11EdgeS005G011082P05U * q11EdgeS005G011082P05U) := pow_two q11EdgeS005G011082P05U
  have hBridge8 : (q11EdgeS005G011082P05U ^ 2) = N3.frac (169700799824843181848658761838496806169) (142085922626888759653948331981242506250000) := hBridge7.trans hBridge6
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
  have hInt20 : ((169700799824843181848658761838496806169 : Int) * 22733747620302201544631733116998801 + (28933386186276873174006250000000000 : Int) * 142085922626888759653948331981242506250000) * (142085922626888759653948331981242506250000 : Int) = (181003364464055300519387721261838496806169 : Int) * 142085922626888759653948331981242506250000 * 22733747620302201544631733116998801 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G011082P05U ^ 2) + (q11EdgeS005G011082Y ^ 2)) = N3.frac (181003364464055300519387721261838496806169) (142085922626888759653948331981242506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G011082P05LogArgument = N3.frac (181003364464055300519387721261838496806169) (142085922626888759653948331981242506250000) := by simp only [q11EdgeS005G011082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (142085922626888759653948331981242506250000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (142085922626888759653948331981242506250000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (181003364464055300519387721261838496806169 : Int) * 142085922626888759653948331981242506250000 = (181003364464055300519387721261838496806169 : Int) * 142085922626888759653948331981242506250000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G011082P05U ^ 2) + (q11EdgeS005G011082Y ^ 2)) = q11EdgeS005G011082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G011082P05AtanArgument_exact : q11EdgeS005G011082P05U / q11EdgeS005G011082Y = q11EdgeS005G011082P05AtanArgument := by
  have hBridge1 : q11EdgeS005G011082P05U = N3.frac (13026925954531375237) (376942863875798502500) := by simp only [q11EdgeS005G011082P05U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G011082Y = N3.frac (170098166322500000) (150777145550319401) := by simp only [q11EdgeS005G011082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (376942863875798502500 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (150777145550319401 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (32711185831250000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (170098166322500000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (13026925954531375237 : Int) * 150777145550319401 * (32711185831250000000 : Int) = (1002071227271644249 : Int) * 376942863875798502500 * (170098166322500000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G011082P05U / q11EdgeS005G011082Y) = N3.frac (1002071227271644249) (32711185831250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G011082P05AtanArgument = N3.frac (1002071227271644249) (32711185831250000000) := by simp only [q11EdgeS005G011082P05AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (32711185831250000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (32711185831250000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1002071227271644249 : Int) * 32711185831250000000 = (1002071227271644249 : Int) * 32711185831250000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G011082P05U / q11EdgeS005G011082Y) = q11EdgeS005G011082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G011082P05LogK : Int := 0
def q11EdgeS005G011082P05LogDown : Rat := ((350167173875 : Rat) / 274877906944)
def q11EdgeS005G011082P05LogUp : Rat := ((1400668695501 : Rat) / 1099511627776)
def q11EdgeS005G011082P05LogY : Rat := ((75289266931 : Rat) / 625045080819)
theorem q11EdgeS005G011082P05LogK_exact : logRed q11EdgeS005G011082P05LogArgument = q11EdgeS005G011082P05LogK := by
  have hBridge1 : q11EdgeS005G011082P05LogArgument = N3.frac (181003364464055300519387721261838496806169) (142085922626888759653948331981242506250000) := by simp only [q11EdgeS005G011082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (142085922626888759653948331981242506250000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (56980508540004871585824997188459694851929 : Int) * 181003364464055300519387721261838496806169 + (-72587512991677116062100161605835534478459 : Int) * 142085922626888759653948331981242506250000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G011082P05LogArgument.num = (181003364464055300519387721261838496806169 : Int) ∧ q11EdgeS005G011082P05LogArgument.den = (142085922626888759653948331981242506250000 : Nat) := N3.canonical hInt2 (56980508540004871585824997188459694851929) (-72587512991677116062100161605835534478459) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 181003364464055300519387721261838496806169 := by decide +kernel
  have hInt6 : (181003364464055300519387721261838496806169 : Nat) < 2 ^ (137 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 181003364464055300519387721261838496806169 = 137 := N3.log2 hInt5 hInt6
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
  have hInt21 : (181003364464055300519387721261838496806169 : Int) * 1 * (284171845253777519307896663962485012500000 : Int) = (181003364464055300519387721261838496806169 : Int) * 142085922626888759653948331981242506250000 * (2 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G011082P05LogArgument / pow2z (1 : Int)) = N3.frac (181003364464055300519387721261838496806169) (284171845253777519307896663962485012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (181003364464055300519387721261838496806169 : Int) * 3 ≤ (4 : Int) * 284171845253777519307896663962485012500000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G011082P05LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (284171845253777519307896663962485012500000 : Int) := by decide +kernel
  have hInt44 : 0 < (3 : Int) := by decide +kernel
  have hInt45 : (181003364464055300519387721261838496806169 : Int) * 3 < (2 : Int) * 284171845253777519307896663962485012500000 := by decide +kernel
  have hBridge46 : (q11EdgeS005G011082P05LogArgument / pow2z (1 : Int)) < ((2 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge38] using N3.lt hInt43 hInt44 hInt45
  have hInt47 : (137 : Int) - 136 = 1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G011082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G011082P05LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 181003364464055300519387721261838496806169 : Int) - (Nat.log2 142085922626888759653948331981242506250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_lower q11EdgeS005G011082P05LogArgument 1 he hBridge42 hBridge46
theorem q11EdgeS005G011082P05LogDown_exact : rdn (q11EdgeS005G011082P05LogArgument / pow2z q11EdgeS005G011082P05LogK) = q11EdgeS005G011082P05LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G011082P05LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G011082P05LogK]
  have hBridge8 : pow2z q11EdgeS005G011082P05LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G011082P05LogArgument = N3.frac (181003364464055300519387721261838496806169) (142085922626888759653948331981242506250000) := by simp only [q11EdgeS005G011082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (142085922626888759653948331981242506250000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (142085922626888759653948331981242506250000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (181003364464055300519387721261838496806169 : Int) * 1 * (142085922626888759653948331981242506250000 : Int) = (181003364464055300519387721261838496806169 : Int) * 142085922626888759653948331981242506250000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G011082P05LogArgument / pow2z q11EdgeS005G011082P05LogK) = N3.frac (181003364464055300519387721261838496806169) (142085922626888759653948331981242506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (142085922626888759653948331981242506250000 : Nat) := by decide +kernel
  have hInt17 : (1400668695500 : Int) * 142085922626888759653948331981242506250000 ≤ (181003364464055300519387721261838496806169 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (181003364464055300519387721261838496806169 : Int) * 1099511627776 < ((1400668695500 : Int)+1) * 142085922626888759653948331981242506250000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G011082P05LogArgument / pow2z q11EdgeS005G011082P05LogK)) = N3.frac (1400668695500) 1099511627776 := root129_rdn_cert (1400668695500 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G011082P05LogDown = N3.frac (350167173875) (274877906944) := by simp only [q11EdgeS005G011082P05LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1400668695500 : Int) * 274877906944 = (350167173875 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G011082P05LogArgument / pow2z q11EdgeS005G011082P05LogK)) = q11EdgeS005G011082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G011082P05LogUp_exact : rup (q11EdgeS005G011082P05LogArgument / pow2z q11EdgeS005G011082P05LogK) = q11EdgeS005G011082P05LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G011082P05LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G011082P05LogK]
  have hBridge8 : pow2z q11EdgeS005G011082P05LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G011082P05LogArgument = N3.frac (181003364464055300519387721261838496806169) (142085922626888759653948331981242506250000) := by simp only [q11EdgeS005G011082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (142085922626888759653948331981242506250000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (142085922626888759653948331981242506250000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (181003364464055300519387721261838496806169 : Int) * 1 * (142085922626888759653948331981242506250000 : Int) = (181003364464055300519387721261838496806169 : Int) * 142085922626888759653948331981242506250000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G011082P05LogArgument / pow2z q11EdgeS005G011082P05LogK) = N3.frac (181003364464055300519387721261838496806169) (142085922626888759653948331981242506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (142085922626888759653948331981242506250000 : Nat) := by decide +kernel
  have hInt17 : ((1400668695501 : Int)-1) * 142085922626888759653948331981242506250000 < (181003364464055300519387721261838496806169 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (181003364464055300519387721261838496806169 : Int) * 1099511627776 ≤ (1400668695501 : Int) * 142085922626888759653948331981242506250000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G011082P05LogArgument / pow2z q11EdgeS005G011082P05LogK)) = N3.frac (1400668695501) 1099511627776 := root129_rup_cert (1400668695501 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G011082P05LogUp = N3.frac (1400668695501) (1099511627776) := by simp only [q11EdgeS005G011082P05LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1400668695501 : Int) * 1099511627776 = (1400668695501 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G011082P05LogArgument / pow2z q11EdgeS005G011082P05LogK)) = q11EdgeS005G011082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G011082P05LogY_exact : logCoordinate q11EdgeS005G011082P05LogDown = q11EdgeS005G011082P05LogY := by
  have hBridge1 : q11EdgeS005G011082P05LogDown = N3.frac (350167173875) (274877906944) := by simp only [q11EdgeS005G011082P05LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((350167173875 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (75289266931 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G011082P05LogDown - (1 : Rat)) = N3.frac (75289266931) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((350167173875 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (625045080819 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G011082P05LogDown + (1 : Rat)) = N3.frac (625045080819) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (625045080819 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (625045080819 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (75289266931 : Int) * 274877906944 * (625045080819 : Int) = (75289266931 : Int) * 274877906944 * (625045080819 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G011082P05LogDown - (1 : Rat)) / (q11EdgeS005G011082P05LogDown + (1 : Rat))) = N3.frac (75289266931) (625045080819) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G011082P05LogDown = ((q11EdgeS005G011082P05LogDown - (1 : Rat)) / (q11EdgeS005G011082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G011082P05LogDown = N3.frac (75289266931) (625045080819) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G011082P05LogY = N3.frac (75289266931) (625045080819) := by simp only [q11EdgeS005G011082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (625045080819 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (625045080819 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (75289266931 : Int) * 625045080819 = (75289266931 : Int) * 625045080819 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G011082P05LogDown = q11EdgeS005G011082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G011082P05LogH0 : Rat := ((391241920689855900043794448729687642141181949170080121351919669856671237592507572097995689684863395551182563120264275468 : Rat) / 389342340994489458599718968952325553563496589844941539508397719387519120823185470676388295047151778195668338721017619265)
def q11EdgeS005G011082P05LogH1 : Rat := ((335113081734378582623490111389971453660785240342574985665378559399426558003923315195710658352723 : Rat) / 996572623568883907338232160321967663102356655308572227272926357055321704676781271318623449051865)
def q11EdgeS005G011082P05LogH2 : Rat := ((515519231161060560520693698107773525291093061644010564102891871684449888 : Rat) / 2550857919819783980119779766911188393476983164630564947566461141033868465)
def q11EdgeS005G011082P05LogH3 : Rat := ((188680320875292670458757100480538900162476653999 : Rat) / 1305850867908685819097245862715365248322522925813)
def q11EdgeS005G011082P05LogH4 : Rat := ((53685322803103691237620 : Rat) / 477499431512925850979819)
def q11EdgeS005G011082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G011082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G011082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G011082P05LogP1 : Rat := ((5668473715007370158761 : Rat) / 390681353056030241710761)
def q11EdgeS005G011082P05LogP2 : Rat := ((32131594257729456327424265253470162345055121 : Rat) / 152631919625690550284093672265432301751983199121)
def q11EdgeS005G011082P05LogP3 : Rat := ((182137097471221173724168383287002760622849564617304015305066065081 : Rat) / 59630444878904041093709137408313494912448957095259959813241948751441081)
def q11EdgeS005G011082P05LogP4 : Rat := ((1032439349543352571531527772575312332330581694806017525456173955050728956662240528324641 : Rat) / 23296502888623260171543089462071971345249895838382207910276200554539987901535146602253535172641)
def q11EdgeS005G011082P05LogP5 : Rat := ((5852355315225800546621360553940040782332007781386499947103866246933408943425641718035321096659036121518329801 : Rat) / 9101509270001052278954469404080337615770050152219412611884622011656291136126413600227258845258093516262376749322489801)
def q11EdgeS005G011082P05LogP6 : Rat := ((33173922275241122476154810708138880870113383516605442747167862080930001547550980588998643324656945685550188090570504494004927536561 : Rat) / 3555789956456013180096556391881846088005542658433442226809624997171418354966507071524550497837406433914232262452258342992879603995274214448561)
theorem q11EdgeS005G011082P05LogH6_exact : hsum (q11EdgeS005G011082P05LogY ^ 2) 6 0 = q11EdgeS005G011082P05LogH6 := by
  have hBridge1 : q11EdgeS005G011082P05LogY = N3.frac (75289266931) (625045080819) := by simp only [q11EdgeS005G011082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (625045080819 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (625045080819 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (390681353056030241710761 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (75289266931 : Int) * (75289266931 : Int) * (390681353056030241710761 : Int) = (5668473715007370158761 : Int) * 625045080819 * 625045080819 := by decide +kernel
  have hBridge6 : (q11EdgeS005G011082P05LogY * q11EdgeS005G011082P05LogY) = N3.frac (5668473715007370158761) (390681353056030241710761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082P05LogY ^ 2) = (q11EdgeS005G011082P05LogY * q11EdgeS005G011082P05LogY) := pow_two q11EdgeS005G011082P05LogY
  have hBridge8 : (q11EdgeS005G011082P05LogY ^ 2) = N3.frac (5668473715007370158761) (390681353056030241710761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G011082P05LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G011082P05LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G011082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G011082P05LogH5_exact : hsum (q11EdgeS005G011082P05LogY ^ 2) 5 1 = q11EdgeS005G011082P05LogH5 := by
  have hBridge1 : q11EdgeS005G011082P05LogY = N3.frac (75289266931) (625045080819) := by simp only [q11EdgeS005G011082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (625045080819 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (625045080819 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (390681353056030241710761 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (75289266931 : Int) * (75289266931 : Int) * (390681353056030241710761 : Int) = (5668473715007370158761 : Int) * 625045080819 * 625045080819 := by decide +kernel
  have hBridge6 : (q11EdgeS005G011082P05LogY * q11EdgeS005G011082P05LogY) = N3.frac (5668473715007370158761) (390681353056030241710761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082P05LogY ^ 2) = (q11EdgeS005G011082P05LogY * q11EdgeS005G011082P05LogY) := pow_two q11EdgeS005G011082P05LogY
  have hBridge8 : (q11EdgeS005G011082P05LogY ^ 2) = N3.frac (5668473715007370158761) (390681353056030241710761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G011082P05LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G011082P05LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G011082P05LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G011082P05LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (390681353056030241710761 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (5668473715007370158761 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 390681353056030241710761 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G011082P05LogY ^ 2) * q11EdgeS005G011082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G011082P05LogY ^ 2) * q11EdgeS005G011082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G011082P05LogY ^ 2) * q11EdgeS005G011082P05LogH6)) = q11EdgeS005G011082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G011082P05LogY ^ 2) 5 0 q11EdgeS005G011082P05LogH6 q11EdgeS005G011082P05LogH5 q11EdgeS005G011082P05LogH6_exact hBridge32
theorem q11EdgeS005G011082P05LogH4_exact : hsum (q11EdgeS005G011082P05LogY ^ 2) 4 2 = q11EdgeS005G011082P05LogH4 := by
  have hBridge1 : q11EdgeS005G011082P05LogY = N3.frac (75289266931) (625045080819) := by simp only [q11EdgeS005G011082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (625045080819 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (625045080819 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (390681353056030241710761 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (75289266931 : Int) * (75289266931 : Int) * (390681353056030241710761 : Int) = (5668473715007370158761 : Int) * 625045080819 * 625045080819 := by decide +kernel
  have hBridge6 : (q11EdgeS005G011082P05LogY * q11EdgeS005G011082P05LogY) = N3.frac (5668473715007370158761) (390681353056030241710761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082P05LogY ^ 2) = (q11EdgeS005G011082P05LogY * q11EdgeS005G011082P05LogY) := pow_two q11EdgeS005G011082P05LogY
  have hBridge8 : (q11EdgeS005G011082P05LogY ^ 2) = N3.frac (5668473715007370158761) (390681353056030241710761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G011082P05LogH4 = N3.frac (53685322803103691237620) (477499431512925850979819) := by simp only [q11EdgeS005G011082P05LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G011082P05LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G011082P05LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (390681353056030241710761 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (4297494883616332658818371 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (5668473715007370158761 : Int) * (1 : Int) * (4297494883616332658818371 : Int) = (5668473715007370158761 : Int) * 390681353056030241710761 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G011082P05LogY ^ 2) * q11EdgeS005G011082P05LogH5) = N3.frac (5668473715007370158761) (4297494883616332658818371) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (4297494883616332658818371 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (477499431512925850979819 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 4297494883616332658818371 + (5668473715007370158761 : Int) * 9) * (477499431512925850979819 : Int) = (53685322803103691237620 : Int) * 9 * 4297494883616332658818371 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G011082P05LogY ^ 2) * q11EdgeS005G011082P05LogH5)) = N3.frac (53685322803103691237620) (477499431512925850979819) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (477499431512925850979819 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (477499431512925850979819 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (53685322803103691237620 : Int) * 477499431512925850979819 = (53685322803103691237620 : Int) * 477499431512925850979819 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G011082P05LogY ^ 2) * q11EdgeS005G011082P05LogH5)) = q11EdgeS005G011082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G011082P05LogY ^ 2) 4 1 q11EdgeS005G011082P05LogH5 q11EdgeS005G011082P05LogH4 q11EdgeS005G011082P05LogH5_exact hBridge32
theorem q11EdgeS005G011082P05LogH3_exact : hsum (q11EdgeS005G011082P05LogY ^ 2) 3 3 = q11EdgeS005G011082P05LogH3 := by
  have hBridge1 : q11EdgeS005G011082P05LogY = N3.frac (75289266931) (625045080819) := by simp only [q11EdgeS005G011082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (625045080819 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (625045080819 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (390681353056030241710761 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (75289266931 : Int) * (75289266931 : Int) * (390681353056030241710761 : Int) = (5668473715007370158761 : Int) * 625045080819 * 625045080819 := by decide +kernel
  have hBridge6 : (q11EdgeS005G011082P05LogY * q11EdgeS005G011082P05LogY) = N3.frac (5668473715007370158761) (390681353056030241710761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082P05LogY ^ 2) = (q11EdgeS005G011082P05LogY * q11EdgeS005G011082P05LogY) := pow_two q11EdgeS005G011082P05LogY
  have hBridge8 : (q11EdgeS005G011082P05LogY ^ 2) = N3.frac (5668473715007370158761) (390681353056030241710761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G011082P05LogH3 = N3.frac (188680320875292670458757100480538900162476653999) (1305850867908685819097245862715365248322522925813) := by simp only [q11EdgeS005G011082P05LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G011082P05LogH4 = N3.frac (53685322803103691237620) (477499431512925850979819) := by simp only [q11EdgeS005G011082P05LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (390681353056030241710761 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (477499431512925850979819 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (186550123986955117013892266102195035474646132259 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (5668473715007370158761 : Int) * (53685322803103691237620 : Int) * (186550123986955117013892266102195035474646132259 : Int) = (304313841191079063552119196906266383975788820 : Int) * 390681353056030241710761 * 477499431512925850979819 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G011082P05LogY ^ 2) * q11EdgeS005G011082P05LogH4) = N3.frac (304313841191079063552119196906266383975788820) (186550123986955117013892266102195035474646132259) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (186550123986955117013892266102195035474646132259 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1305850867908685819097245862715365248322522925813 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 186550123986955117013892266102195035474646132259 + (304313841191079063552119196906266383975788820 : Int) * 7) * (1305850867908685819097245862715365248322522925813 : Int) = (188680320875292670458757100480538900162476653999 : Int) * 7 * 186550123986955117013892266102195035474646132259 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G011082P05LogY ^ 2) * q11EdgeS005G011082P05LogH4)) = N3.frac (188680320875292670458757100480538900162476653999) (1305850867908685819097245862715365248322522925813) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1305850867908685819097245862715365248322522925813 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1305850867908685819097245862715365248322522925813 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (188680320875292670458757100480538900162476653999 : Int) * 1305850867908685819097245862715365248322522925813 = (188680320875292670458757100480538900162476653999 : Int) * 1305850867908685819097245862715365248322522925813 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G011082P05LogY ^ 2) * q11EdgeS005G011082P05LogH4)) = q11EdgeS005G011082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G011082P05LogY ^ 2) 3 2 q11EdgeS005G011082P05LogH4 q11EdgeS005G011082P05LogH3 q11EdgeS005G011082P05LogH4_exact hBridge32
theorem q11EdgeS005G011082P05LogH2_exact : hsum (q11EdgeS005G011082P05LogY ^ 2) 2 4 = q11EdgeS005G011082P05LogH2 := by
  have hBridge1 : q11EdgeS005G011082P05LogY = N3.frac (75289266931) (625045080819) := by simp only [q11EdgeS005G011082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (625045080819 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (625045080819 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (390681353056030241710761 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (75289266931 : Int) * (75289266931 : Int) * (390681353056030241710761 : Int) = (5668473715007370158761 : Int) * 625045080819 * 625045080819 := by decide +kernel
  have hBridge6 : (q11EdgeS005G011082P05LogY * q11EdgeS005G011082P05LogY) = N3.frac (5668473715007370158761) (390681353056030241710761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082P05LogY ^ 2) = (q11EdgeS005G011082P05LogY * q11EdgeS005G011082P05LogY) := pow_two q11EdgeS005G011082P05LogY
  have hBridge8 : (q11EdgeS005G011082P05LogY ^ 2) = N3.frac (5668473715007370158761) (390681353056030241710761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G011082P05LogH2 = N3.frac (515519231161060560520693698107773525291093061644010564102891871684449888) (2550857919819783980119779766911188393476983164630564947566461141033868465) := by simp only [q11EdgeS005G011082P05LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G011082P05LogH3 = N3.frac (188680320875292670458757100480538900162476653999) (1305850867908685819097245862715365248322522925813) := by simp only [q11EdgeS005G011082P05LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (390681353056030241710761 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1305850867908685819097245862715365248322522925813 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (510171583963956796023955953382237678695396632926112989513292228206773693 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (5668473715007370158761 : Int) * (188680320875292670458757100480538900162476653999 : Int) * (510171583963956796023955953382237678695396632926112989513292228206773693 : Int) = (1069529439420752899347548945107169319139285743579514917919928695535239 : Int) * 390681353056030241710761 * 1305850867908685819097245862715365248322522925813 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G011082P05LogY ^ 2) * q11EdgeS005G011082P05LogH3) = N3.frac (1069529439420752899347548945107169319139285743579514917919928695535239) (510171583963956796023955953382237678695396632926112989513292228206773693) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (510171583963956796023955953382237678695396632926112989513292228206773693 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2550857919819783980119779766911188393476983164630564947566461141033868465 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 510171583963956796023955953382237678695396632926112989513292228206773693 + (1069529439420752899347548945107169319139285743579514917919928695535239 : Int) * 5) * (2550857919819783980119779766911188393476983164630564947566461141033868465 : Int) = (515519231161060560520693698107773525291093061644010564102891871684449888 : Int) * 5 * 510171583963956796023955953382237678695396632926112989513292228206773693 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G011082P05LogY ^ 2) * q11EdgeS005G011082P05LogH3)) = N3.frac (515519231161060560520693698107773525291093061644010564102891871684449888) (2550857919819783980119779766911188393476983164630564947566461141033868465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2550857919819783980119779766911188393476983164630564947566461141033868465 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2550857919819783980119779766911188393476983164630564947566461141033868465 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (515519231161060560520693698107773525291093061644010564102891871684449888 : Int) * 2550857919819783980119779766911188393476983164630564947566461141033868465 = (515519231161060560520693698107773525291093061644010564102891871684449888 : Int) * 2550857919819783980119779766911188393476983164630564947566461141033868465 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G011082P05LogY ^ 2) * q11EdgeS005G011082P05LogH3)) = q11EdgeS005G011082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G011082P05LogY ^ 2) 2 3 q11EdgeS005G011082P05LogH3 q11EdgeS005G011082P05LogH2 q11EdgeS005G011082P05LogH3_exact hBridge32
theorem q11EdgeS005G011082P05LogH1_exact : hsum (q11EdgeS005G011082P05LogY ^ 2) 1 5 = q11EdgeS005G011082P05LogH1 := by
  have hBridge1 : q11EdgeS005G011082P05LogY = N3.frac (75289266931) (625045080819) := by simp only [q11EdgeS005G011082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (625045080819 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (625045080819 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (390681353056030241710761 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (75289266931 : Int) * (75289266931 : Int) * (390681353056030241710761 : Int) = (5668473715007370158761 : Int) * 625045080819 * 625045080819 := by decide +kernel
  have hBridge6 : (q11EdgeS005G011082P05LogY * q11EdgeS005G011082P05LogY) = N3.frac (5668473715007370158761) (390681353056030241710761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082P05LogY ^ 2) = (q11EdgeS005G011082P05LogY * q11EdgeS005G011082P05LogY) := pow_two q11EdgeS005G011082P05LogY
  have hBridge8 : (q11EdgeS005G011082P05LogY ^ 2) = N3.frac (5668473715007370158761) (390681353056030241710761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G011082P05LogH1 = N3.frac (335113081734378582623490111389971453660785240342574985665378559399426558003923315195710658352723) (996572623568883907338232160321967663102356655308572227272926357055321704676781271318623449051865) := by simp only [q11EdgeS005G011082P05LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G011082P05LogH2 = N3.frac (515519231161060560520693698107773525291093061644010564102891871684449888) (2550857919819783980119779766911188393476983164630564947566461141033868465) := by simp only [q11EdgeS005G011082P05LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (390681353056030241710761 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2550857919819783980119779766911188393476983164630564947566461141033868465 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (996572623568883907338232160321967663102356655308572227272926357055321704676781271318623449051865 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (5668473715007370158761 : Int) * (515519231161060560520693698107773525291093061644010564102891871684449888 : Int) * (996572623568883907338232160321967663102356655308572227272926357055321704676781271318623449051865 : Int) = (2922207211417280177412724615982232626666355239717576574403107047652656444996224756169508668768 : Int) * 390681353056030241710761 * 2550857919819783980119779766911188393476983164630564947566461141033868465 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G011082P05LogY ^ 2) * q11EdgeS005G011082P05LogH2) = N3.frac (2922207211417280177412724615982232626666355239717576574403107047652656444996224756169508668768) (996572623568883907338232160321967663102356655308572227272926357055321704676781271318623449051865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (996572623568883907338232160321967663102356655308572227272926357055321704676781271318623449051865 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (996572623568883907338232160321967663102356655308572227272926357055321704676781271318623449051865 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 996572623568883907338232160321967663102356655308572227272926357055321704676781271318623449051865 + (2922207211417280177412724615982232626666355239717576574403107047652656444996224756169508668768 : Int) * 3) * (996572623568883907338232160321967663102356655308572227272926357055321704676781271318623449051865 : Int) = (335113081734378582623490111389971453660785240342574985665378559399426558003923315195710658352723 : Int) * 3 * 996572623568883907338232160321967663102356655308572227272926357055321704676781271318623449051865 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G011082P05LogY ^ 2) * q11EdgeS005G011082P05LogH2)) = N3.frac (335113081734378582623490111389971453660785240342574985665378559399426558003923315195710658352723) (996572623568883907338232160321967663102356655308572227272926357055321704676781271318623449051865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (996572623568883907338232160321967663102356655308572227272926357055321704676781271318623449051865 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (996572623568883907338232160321967663102356655308572227272926357055321704676781271318623449051865 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (335113081734378582623490111389971453660785240342574985665378559399426558003923315195710658352723 : Int) * 996572623568883907338232160321967663102356655308572227272926357055321704676781271318623449051865 = (335113081734378582623490111389971453660785240342574985665378559399426558003923315195710658352723 : Int) * 996572623568883907338232160321967663102356655308572227272926357055321704676781271318623449051865 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G011082P05LogY ^ 2) * q11EdgeS005G011082P05LogH2)) = q11EdgeS005G011082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G011082P05LogY ^ 2) 1 4 q11EdgeS005G011082P05LogH2 q11EdgeS005G011082P05LogH1 q11EdgeS005G011082P05LogH2_exact hBridge32
theorem q11EdgeS005G011082P05LogH0_exact : hsum (q11EdgeS005G011082P05LogY ^ 2) 0 6 = q11EdgeS005G011082P05LogH0 := by
  have hBridge1 : q11EdgeS005G011082P05LogY = N3.frac (75289266931) (625045080819) := by simp only [q11EdgeS005G011082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (625045080819 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (625045080819 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (390681353056030241710761 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (75289266931 : Int) * (75289266931 : Int) * (390681353056030241710761 : Int) = (5668473715007370158761 : Int) * 625045080819 * 625045080819 := by decide +kernel
  have hBridge6 : (q11EdgeS005G011082P05LogY * q11EdgeS005G011082P05LogY) = N3.frac (5668473715007370158761) (390681353056030241710761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082P05LogY ^ 2) = (q11EdgeS005G011082P05LogY * q11EdgeS005G011082P05LogY) := pow_two q11EdgeS005G011082P05LogY
  have hBridge8 : (q11EdgeS005G011082P05LogY ^ 2) = N3.frac (5668473715007370158761) (390681353056030241710761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G011082P05LogH0 = N3.frac (391241920689855900043794448729687642141181949170080121351919669856671237592507572097995689684863395551182563120264275468) (389342340994489458599718968952325553563496589844941539508397719387519120823185470676388295047151778195668338721017619265) := by simp only [q11EdgeS005G011082P05LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G011082P05LogH1 = N3.frac (335113081734378582623490111389971453660785240342574985665378559399426558003923315195710658352723) (996572623568883907338232160321967663102356655308572227272926357055321704676781271318623449051865) := by simp only [q11EdgeS005G011082P05LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (390681353056030241710761 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (996572623568883907338232160321967663102356655308572227272926357055321704676781271318623449051865 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (389342340994489458599718968952325553563496589844941539508397719387519120823185470676388295047151778195668338721017619265 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (5668473715007370158761 : Int) * (335113081734378582623490111389971453660785240342574985665378559399426558003923315195710658352723 : Int) * (389342340994489458599718968952325553563496589844941539508397719387519120823185470676388295047151778195668338721017619265 : Int) = (1899579695366441444075479777362088577685359325138581843521950469152116769322101421607394637711617355514224399246656203 : Int) * 390681353056030241710761 * 996572623568883907338232160321967663102356655308572227272926357055321704676781271318623449051865 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G011082P05LogY ^ 2) * q11EdgeS005G011082P05LogH1) = N3.frac (1899579695366441444075479777362088577685359325138581843521950469152116769322101421607394637711617355514224399246656203) (389342340994489458599718968952325553563496589844941539508397719387519120823185470676388295047151778195668338721017619265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (389342340994489458599718968952325553563496589844941539508397719387519120823185470676388295047151778195668338721017619265 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (389342340994489458599718968952325553563496589844941539508397719387519120823185470676388295047151778195668338721017619265 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 389342340994489458599718968952325553563496589844941539508397719387519120823185470676388295047151778195668338721017619265 + (1899579695366441444075479777362088577685359325138581843521950469152116769322101421607394637711617355514224399246656203 : Int) * 1) * (389342340994489458599718968952325553563496589844941539508397719387519120823185470676388295047151778195668338721017619265 : Int) = (391241920689855900043794448729687642141181949170080121351919669856671237592507572097995689684863395551182563120264275468 : Int) * 1 * 389342340994489458599718968952325553563496589844941539508397719387519120823185470676388295047151778195668338721017619265 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G011082P05LogY ^ 2) * q11EdgeS005G011082P05LogH1)) = N3.frac (391241920689855900043794448729687642141181949170080121351919669856671237592507572097995689684863395551182563120264275468) (389342340994489458599718968952325553563496589844941539508397719387519120823185470676388295047151778195668338721017619265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (389342340994489458599718968952325553563496589844941539508397719387519120823185470676388295047151778195668338721017619265 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (389342340994489458599718968952325553563496589844941539508397719387519120823185470676388295047151778195668338721017619265 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (391241920689855900043794448729687642141181949170080121351919669856671237592507572097995689684863395551182563120264275468 : Int) * 389342340994489458599718968952325553563496589844941539508397719387519120823185470676388295047151778195668338721017619265 = (391241920689855900043794448729687642141181949170080121351919669856671237592507572097995689684863395551182563120264275468 : Int) * 389342340994489458599718968952325553563496589844941539508397719387519120823185470676388295047151778195668338721017619265 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G011082P05LogY ^ 2) * q11EdgeS005G011082P05LogH1)) = q11EdgeS005G011082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G011082P05LogY ^ 2) 0 5 q11EdgeS005G011082P05LogH1 q11EdgeS005G011082P05LogH0 q11EdgeS005G011082P05LogH1_exact hBridge32
theorem q11EdgeS005G011082P05LogP0_exact : (q11EdgeS005G011082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G011082P05LogP0 := by
  have hBridge1 : q11EdgeS005G011082P05LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G011082P05LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G011082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G011082P05LogP1_exact : (q11EdgeS005G011082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G011082P05LogP1 := by
  have hBridge1 : q11EdgeS005G011082P05LogP1 = N3.frac (5668473715007370158761) (390681353056030241710761) := by simp only [q11EdgeS005G011082P05LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G011082P05LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G011082P05LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G011082P05LogY = N3.frac (75289266931) (625045080819) := by simp only [q11EdgeS005G011082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (625045080819 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (625045080819 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (390681353056030241710761 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (75289266931 : Int) * (75289266931 : Int) * (390681353056030241710761 : Int) = (5668473715007370158761 : Int) * 625045080819 * 625045080819 := by decide +kernel
  have hBridge8 : (q11EdgeS005G011082P05LogY * q11EdgeS005G011082P05LogY) = N3.frac (5668473715007370158761) (390681353056030241710761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G011082P05LogY ^ 2) = (q11EdgeS005G011082P05LogY * q11EdgeS005G011082P05LogY) := pow_two q11EdgeS005G011082P05LogY
  have hBridge10 : (q11EdgeS005G011082P05LogY ^ 2) = N3.frac (5668473715007370158761) (390681353056030241710761) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (390681353056030241710761 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (390681353056030241710761 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (5668473715007370158761 : Int) * (390681353056030241710761 : Int) = (5668473715007370158761 : Int) * 1 * 390681353056030241710761 := by decide +kernel
  have hBridge15 : (q11EdgeS005G011082P05LogP0 * (q11EdgeS005G011082P05LogY ^ 2)) = N3.frac (5668473715007370158761) (390681353056030241710761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (390681353056030241710761 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (390681353056030241710761 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (5668473715007370158761 : Int) * 390681353056030241710761 = (5668473715007370158761 : Int) * 390681353056030241710761 := by decide +kernel
  have hBridge19 : (q11EdgeS005G011082P05LogP0 * (q11EdgeS005G011082P05LogY ^ 2)) = q11EdgeS005G011082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G011082P05LogY ^ 2) 0 q11EdgeS005G011082P05LogP0 q11EdgeS005G011082P05LogP1 q11EdgeS005G011082P05LogP0_exact hBridge19
theorem q11EdgeS005G011082P05LogP2_exact : (q11EdgeS005G011082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G011082P05LogP2 := by
  have hBridge1 : q11EdgeS005G011082P05LogP2 = N3.frac (32131594257729456327424265253470162345055121) (152631919625690550284093672265432301751983199121) := by simp only [q11EdgeS005G011082P05LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G011082P05LogP1 = N3.frac (5668473715007370158761) (390681353056030241710761) := by simp only [q11EdgeS005G011082P05LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G011082P05LogY = N3.frac (75289266931) (625045080819) := by simp only [q11EdgeS005G011082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (625045080819 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (625045080819 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (390681353056030241710761 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (75289266931 : Int) * (75289266931 : Int) * (390681353056030241710761 : Int) = (5668473715007370158761 : Int) * 625045080819 * 625045080819 := by decide +kernel
  have hBridge8 : (q11EdgeS005G011082P05LogY * q11EdgeS005G011082P05LogY) = N3.frac (5668473715007370158761) (390681353056030241710761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G011082P05LogY ^ 2) = (q11EdgeS005G011082P05LogY * q11EdgeS005G011082P05LogY) := pow_two q11EdgeS005G011082P05LogY
  have hBridge10 : (q11EdgeS005G011082P05LogY ^ 2) = N3.frac (5668473715007370158761) (390681353056030241710761) := hBridge9.trans hBridge8
  have hInt11 : (390681353056030241710761 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (390681353056030241710761 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (152631919625690550284093672265432301751983199121 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5668473715007370158761 : Int) * (5668473715007370158761 : Int) * (152631919625690550284093672265432301751983199121 : Int) = (32131594257729456327424265253470162345055121 : Int) * 390681353056030241710761 * 390681353056030241710761 := by decide +kernel
  have hBridge15 : (q11EdgeS005G011082P05LogP1 * (q11EdgeS005G011082P05LogY ^ 2)) = N3.frac (32131594257729456327424265253470162345055121) (152631919625690550284093672265432301751983199121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (152631919625690550284093672265432301751983199121 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (152631919625690550284093672265432301751983199121 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (32131594257729456327424265253470162345055121 : Int) * 152631919625690550284093672265432301751983199121 = (32131594257729456327424265253470162345055121 : Int) * 152631919625690550284093672265432301751983199121 := by decide +kernel
  have hBridge19 : (q11EdgeS005G011082P05LogP1 * (q11EdgeS005G011082P05LogY ^ 2)) = q11EdgeS005G011082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G011082P05LogY ^ 2) 1 q11EdgeS005G011082P05LogP1 q11EdgeS005G011082P05LogP2 q11EdgeS005G011082P05LogP1_exact hBridge19
theorem q11EdgeS005G011082P05LogP3_exact : (q11EdgeS005G011082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G011082P05LogP3 := by
  have hBridge1 : q11EdgeS005G011082P05LogP3 = N3.frac (182137097471221173724168383287002760622849564617304015305066065081) (59630444878904041093709137408313494912448957095259959813241948751441081) := by simp only [q11EdgeS005G011082P05LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G011082P05LogP2 = N3.frac (32131594257729456327424265253470162345055121) (152631919625690550284093672265432301751983199121) := by simp only [q11EdgeS005G011082P05LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G011082P05LogY = N3.frac (75289266931) (625045080819) := by simp only [q11EdgeS005G011082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (625045080819 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (625045080819 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (390681353056030241710761 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (75289266931 : Int) * (75289266931 : Int) * (390681353056030241710761 : Int) = (5668473715007370158761 : Int) * 625045080819 * 625045080819 := by decide +kernel
  have hBridge8 : (q11EdgeS005G011082P05LogY * q11EdgeS005G011082P05LogY) = N3.frac (5668473715007370158761) (390681353056030241710761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G011082P05LogY ^ 2) = (q11EdgeS005G011082P05LogY * q11EdgeS005G011082P05LogY) := pow_two q11EdgeS005G011082P05LogY
  have hBridge10 : (q11EdgeS005G011082P05LogY ^ 2) = N3.frac (5668473715007370158761) (390681353056030241710761) := hBridge9.trans hBridge8
  have hInt11 : (152631919625690550284093672265432301751983199121 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (390681353056030241710761 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (59630444878904041093709137408313494912448957095259959813241948751441081 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (32131594257729456327424265253470162345055121 : Int) * (5668473715007370158761 : Int) * (59630444878904041093709137408313494912448957095259959813241948751441081 : Int) = (182137097471221173724168383287002760622849564617304015305066065081 : Int) * 152631919625690550284093672265432301751983199121 * 390681353056030241710761 := by decide +kernel
  have hBridge15 : (q11EdgeS005G011082P05LogP2 * (q11EdgeS005G011082P05LogY ^ 2)) = N3.frac (182137097471221173724168383287002760622849564617304015305066065081) (59630444878904041093709137408313494912448957095259959813241948751441081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (59630444878904041093709137408313494912448957095259959813241948751441081 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (59630444878904041093709137408313494912448957095259959813241948751441081 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (182137097471221173724168383287002760622849564617304015305066065081 : Int) * 59630444878904041093709137408313494912448957095259959813241948751441081 = (182137097471221173724168383287002760622849564617304015305066065081 : Int) * 59630444878904041093709137408313494912448957095259959813241948751441081 := by decide +kernel
  have hBridge19 : (q11EdgeS005G011082P05LogP2 * (q11EdgeS005G011082P05LogY ^ 2)) = q11EdgeS005G011082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G011082P05LogY ^ 2) 2 q11EdgeS005G011082P05LogP2 q11EdgeS005G011082P05LogP3 q11EdgeS005G011082P05LogP2_exact hBridge19
theorem q11EdgeS005G011082P05LogP4_exact : (q11EdgeS005G011082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G011082P05LogP4 := by
  have hBridge1 : q11EdgeS005G011082P05LogP4 = N3.frac (1032439349543352571531527772575312332330581694806017525456173955050728956662240528324641) (23296502888623260171543089462071971345249895838382207910276200554539987901535146602253535172641) := by simp only [q11EdgeS005G011082P05LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G011082P05LogP3 = N3.frac (182137097471221173724168383287002760622849564617304015305066065081) (59630444878904041093709137408313494912448957095259959813241948751441081) := by simp only [q11EdgeS005G011082P05LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G011082P05LogY = N3.frac (75289266931) (625045080819) := by simp only [q11EdgeS005G011082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (625045080819 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (625045080819 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (390681353056030241710761 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (75289266931 : Int) * (75289266931 : Int) * (390681353056030241710761 : Int) = (5668473715007370158761 : Int) * 625045080819 * 625045080819 := by decide +kernel
  have hBridge8 : (q11EdgeS005G011082P05LogY * q11EdgeS005G011082P05LogY) = N3.frac (5668473715007370158761) (390681353056030241710761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G011082P05LogY ^ 2) = (q11EdgeS005G011082P05LogY * q11EdgeS005G011082P05LogY) := pow_two q11EdgeS005G011082P05LogY
  have hBridge10 : (q11EdgeS005G011082P05LogY ^ 2) = N3.frac (5668473715007370158761) (390681353056030241710761) := hBridge9.trans hBridge8
  have hInt11 : (59630444878904041093709137408313494912448957095259959813241948751441081 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (390681353056030241710761 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (23296502888623260171543089462071971345249895838382207910276200554539987901535146602253535172641 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (182137097471221173724168383287002760622849564617304015305066065081 : Int) * (5668473715007370158761 : Int) * (23296502888623260171543089462071971345249895838382207910276200554539987901535146602253535172641 : Int) = (1032439349543352571531527772575312332330581694806017525456173955050728956662240528324641 : Int) * 59630444878904041093709137408313494912448957095259959813241948751441081 * 390681353056030241710761 := by decide +kernel
  have hBridge15 : (q11EdgeS005G011082P05LogP3 * (q11EdgeS005G011082P05LogY ^ 2)) = N3.frac (1032439349543352571531527772575312332330581694806017525456173955050728956662240528324641) (23296502888623260171543089462071971345249895838382207910276200554539987901535146602253535172641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (23296502888623260171543089462071971345249895838382207910276200554539987901535146602253535172641 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (23296502888623260171543089462071971345249895838382207910276200554539987901535146602253535172641 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1032439349543352571531527772575312332330581694806017525456173955050728956662240528324641 : Int) * 23296502888623260171543089462071971345249895838382207910276200554539987901535146602253535172641 = (1032439349543352571531527772575312332330581694806017525456173955050728956662240528324641 : Int) * 23296502888623260171543089462071971345249895838382207910276200554539987901535146602253535172641 := by decide +kernel
  have hBridge19 : (q11EdgeS005G011082P05LogP3 * (q11EdgeS005G011082P05LogY ^ 2)) = q11EdgeS005G011082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G011082P05LogY ^ 2) 3 q11EdgeS005G011082P05LogP3 q11EdgeS005G011082P05LogP4 q11EdgeS005G011082P05LogP3_exact hBridge19
theorem q11EdgeS005G011082P05LogP5_exact : (q11EdgeS005G011082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G011082P05LogP5 := by
  have hBridge1 : q11EdgeS005G011082P05LogP5 = N3.frac (5852355315225800546621360553940040782332007781386499947103866246933408943425641718035321096659036121518329801) (9101509270001052278954469404080337615770050152219412611884622011656291136126413600227258845258093516262376749322489801) := by simp only [q11EdgeS005G011082P05LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G011082P05LogP4 = N3.frac (1032439349543352571531527772575312332330581694806017525456173955050728956662240528324641) (23296502888623260171543089462071971345249895838382207910276200554539987901535146602253535172641) := by simp only [q11EdgeS005G011082P05LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G011082P05LogY = N3.frac (75289266931) (625045080819) := by simp only [q11EdgeS005G011082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (625045080819 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (625045080819 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (390681353056030241710761 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (75289266931 : Int) * (75289266931 : Int) * (390681353056030241710761 : Int) = (5668473715007370158761 : Int) * 625045080819 * 625045080819 := by decide +kernel
  have hBridge8 : (q11EdgeS005G011082P05LogY * q11EdgeS005G011082P05LogY) = N3.frac (5668473715007370158761) (390681353056030241710761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G011082P05LogY ^ 2) = (q11EdgeS005G011082P05LogY * q11EdgeS005G011082P05LogY) := pow_two q11EdgeS005G011082P05LogY
  have hBridge10 : (q11EdgeS005G011082P05LogY ^ 2) = N3.frac (5668473715007370158761) (390681353056030241710761) := hBridge9.trans hBridge8
  have hInt11 : (23296502888623260171543089462071971345249895838382207910276200554539987901535146602253535172641 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (390681353056030241710761 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (9101509270001052278954469404080337615770050152219412611884622011656291136126413600227258845258093516262376749322489801 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1032439349543352571531527772575312332330581694806017525456173955050728956662240528324641 : Int) * (5668473715007370158761 : Int) * (9101509270001052278954469404080337615770050152219412611884622011656291136126413600227258845258093516262376749322489801 : Int) = (5852355315225800546621360553940040782332007781386499947103866246933408943425641718035321096659036121518329801 : Int) * 23296502888623260171543089462071971345249895838382207910276200554539987901535146602253535172641 * 390681353056030241710761 := by decide +kernel
  have hBridge15 : (q11EdgeS005G011082P05LogP4 * (q11EdgeS005G011082P05LogY ^ 2)) = N3.frac (5852355315225800546621360553940040782332007781386499947103866246933408943425641718035321096659036121518329801) (9101509270001052278954469404080337615770050152219412611884622011656291136126413600227258845258093516262376749322489801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9101509270001052278954469404080337615770050152219412611884622011656291136126413600227258845258093516262376749322489801 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (9101509270001052278954469404080337615770050152219412611884622011656291136126413600227258845258093516262376749322489801 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (5852355315225800546621360553940040782332007781386499947103866246933408943425641718035321096659036121518329801 : Int) * 9101509270001052278954469404080337615770050152219412611884622011656291136126413600227258845258093516262376749322489801 = (5852355315225800546621360553940040782332007781386499947103866246933408943425641718035321096659036121518329801 : Int) * 9101509270001052278954469404080337615770050152219412611884622011656291136126413600227258845258093516262376749322489801 := by decide +kernel
  have hBridge19 : (q11EdgeS005G011082P05LogP4 * (q11EdgeS005G011082P05LogY ^ 2)) = q11EdgeS005G011082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G011082P05LogY ^ 2) 4 q11EdgeS005G011082P05LogP4 q11EdgeS005G011082P05LogP5 q11EdgeS005G011082P05LogP4_exact hBridge19
theorem q11EdgeS005G011082P05LogP6_exact : (q11EdgeS005G011082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G011082P05LogP6 := by
  have hBridge1 : q11EdgeS005G011082P05LogP6 = N3.frac (33173922275241122476154810708138880870113383516605442747167862080930001547550980588998643324656945685550188090570504494004927536561) (3555789956456013180096556391881846088005542658433442226809624997171418354966507071524550497837406433914232262452258342992879603995274214448561) := by simp only [q11EdgeS005G011082P05LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G011082P05LogP5 = N3.frac (5852355315225800546621360553940040782332007781386499947103866246933408943425641718035321096659036121518329801) (9101509270001052278954469404080337615770050152219412611884622011656291136126413600227258845258093516262376749322489801) := by simp only [q11EdgeS005G011082P05LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G011082P05LogY = N3.frac (75289266931) (625045080819) := by simp only [q11EdgeS005G011082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (625045080819 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (625045080819 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (390681353056030241710761 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (75289266931 : Int) * (75289266931 : Int) * (390681353056030241710761 : Int) = (5668473715007370158761 : Int) * 625045080819 * 625045080819 := by decide +kernel
  have hBridge8 : (q11EdgeS005G011082P05LogY * q11EdgeS005G011082P05LogY) = N3.frac (5668473715007370158761) (390681353056030241710761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G011082P05LogY ^ 2) = (q11EdgeS005G011082P05LogY * q11EdgeS005G011082P05LogY) := pow_two q11EdgeS005G011082P05LogY
  have hBridge10 : (q11EdgeS005G011082P05LogY ^ 2) = N3.frac (5668473715007370158761) (390681353056030241710761) := hBridge9.trans hBridge8
  have hInt11 : (9101509270001052278954469404080337615770050152219412611884622011656291136126413600227258845258093516262376749322489801 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (390681353056030241710761 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3555789956456013180096556391881846088005542658433442226809624997171418354966507071524550497837406433914232262452258342992879603995274214448561 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5852355315225800546621360553940040782332007781386499947103866246933408943425641718035321096659036121518329801 : Int) * (5668473715007370158761 : Int) * (3555789956456013180096556391881846088005542658433442226809624997171418354966507071524550497837406433914232262452258342992879603995274214448561 : Int) = (33173922275241122476154810708138880870113383516605442747167862080930001547550980588998643324656945685550188090570504494004927536561 : Int) * 9101509270001052278954469404080337615770050152219412611884622011656291136126413600227258845258093516262376749322489801 * 390681353056030241710761 := by decide +kernel
  have hBridge15 : (q11EdgeS005G011082P05LogP5 * (q11EdgeS005G011082P05LogY ^ 2)) = N3.frac (33173922275241122476154810708138880870113383516605442747167862080930001547550980588998643324656945685550188090570504494004927536561) (3555789956456013180096556391881846088005542658433442226809624997171418354966507071524550497837406433914232262452258342992879603995274214448561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3555789956456013180096556391881846088005542658433442226809624997171418354966507071524550497837406433914232262452258342992879603995274214448561 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3555789956456013180096556391881846088005542658433442226809624997171418354966507071524550497837406433914232262452258342992879603995274214448561 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (33173922275241122476154810708138880870113383516605442747167862080930001547550980588998643324656945685550188090570504494004927536561 : Int) * 3555789956456013180096556391881846088005542658433442226809624997171418354966507071524550497837406433914232262452258342992879603995274214448561 = (33173922275241122476154810708138880870113383516605442747167862080930001547550980588998643324656945685550188090570504494004927536561 : Int) * 3555789956456013180096556391881846088005542658433442226809624997171418354966507071524550497837406433914232262452258342992879603995274214448561 := by decide +kernel
  have hBridge19 : (q11EdgeS005G011082P05LogP5 * (q11EdgeS005G011082P05LogY ^ 2)) = q11EdgeS005G011082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G011082P05LogY ^ 2) 5 q11EdgeS005G011082P05LogP5 q11EdgeS005G011082P05LogP6 q11EdgeS005G011082P05LogP5_exact hBridge19
def q11EdgeS005G011082P05LogPositive : QI := ⟨((266173794401 : Rat) / 1099511627776), ((33271724301 : Rat) / 137438953472)⟩
theorem q11EdgeS005G011082P05LogPositive_exact : logPos q11EdgeS005G011082P05LogArgument q11EdgeS005G011082P05LogK = q11EdgeS005G011082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G011082P05LogArgument q11EdgeS005G011082P05LogK q11EdgeS005G011082P05LogDown q11EdgeS005G011082P05LogUp q11EdgeS005G011082P05LogY q11EdgeS005G011082P05LogH0 q11EdgeS005G011082P05LogP6 q11EdgeS005G011082P05LogPositive
    q11EdgeS005G011082P05LogDown_exact q11EdgeS005G011082P05LogUp_exact q11EdgeS005G011082P05LogY_exact q11EdgeS005G011082P05LogH0_exact q11EdgeS005G011082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G011082P05LogDown = N3.frac (350167173875) (274877906944) := by simp only [q11EdgeS005G011082P05LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G011082P05LogUp = N3.frac (1400668695501) (1099511627776) := by simp only [q11EdgeS005G011082P05LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G011082P05LogY = N3.frac (75289266931) (625045080819) := by simp only [q11EdgeS005G011082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G011082P05LogH0 = N3.frac (391241920689855900043794448729687642141181949170080121351919669856671237592507572097995689684863395551182563120264275468) (389342340994489458599718968952325553563496589844941539508397719387519120823185470676388295047151778195668338721017619265) := by simp only [q11EdgeS005G011082P05LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G011082P05LogP6 = N3.frac (33173922275241122476154810708138880870113383516605442747167862080930001547550980588998643324656945685550188090570504494004927536561) (3555789956456013180096556391881846088005542658433442226809624997171418354966507071524550497837406433914232262452258342992879603995274214448561) := by simp only [q11EdgeS005G011082P05LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (274877906944 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 274877906944 < (350167173875 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G011082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (625045080819 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 625045080819 ≤ (75289266931 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G011082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (625045080819 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (389342340994489458599718968952325553563496589844941539508397719387519120823185470676388295047151778195668338721017619265 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (243356514993159320484104897519493677385094639447862379240356734043767172054835788327949676472772600618071078771597924927414896378035 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (75289266931 : Int) * (391241920689855900043794448729687642141181949170080121351919669856671237592507572097995689684863395551182563120264275468 : Int) * (243356514993159320484104897519493677385094639447862379240356734043767172054835788327949676472772600618071078771597924927414896378035 : Int) = (29456317401415692522322494840505446753419452158905036175121552613108315318212424401324725170771123457924021867474333290973566948708 : Int) * 625045080819 * 389342340994489458599718968952325553563496589844941539508397719387519120823185470676388295047151778195668338721017619265 := by decide +kernel
  have hBridge21 : (q11EdgeS005G011082P05LogY * q11EdgeS005G011082P05LogH0) = N3.frac (29456317401415692522322494840505446753419452158905036175121552613108315318212424401324725170771123457924021867474333290973566948708) (243356514993159320484104897519493677385094639447862379240356734043767172054835788327949676472772600618071078771597924927414896378035) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (243356514993159320484104897519493677385094639447862379240356734043767172054835788327949676472772600618071078771597924927414896378035 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (243356514993159320484104897519493677385094639447862379240356734043767172054835788327949676472772600618071078771597924927414896378035 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (29456317401415692522322494840505446753419452158905036175121552613108315318212424401324725170771123457924021867474333290973566948708 : Int) * (243356514993159320484104897519493677385094639447862379240356734043767172054835788327949676472772600618071078771597924927414896378035 : Int) = (58912634802831385044644989681010893506838904317810072350243105226216630636424848802649450341542246915848043734948666581947133897416 : Int) * 1 * 243356514993159320484104897519493677385094639447862379240356734043767172054835788327949676472772600618071078771597924927414896378035 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G011082P05LogY * q11EdgeS005G011082P05LogH0)) = N3.frac (58912634802831385044644989681010893506838904317810072350243105226216630636424848802649450341542246915848043734948666581947133897416) (243356514993159320484104897519493677385094639447862379240356734043767172054835788327949676472772600618071078771597924927414896378035) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (625045080819 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (3555789956456013180096556391881846088005542658433442226809624997171418354966507071524550497837406433914232262452258342992879603995274214448561 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (2222529020708437248971981292187379523576343397460483008588589384884091832076900442559197679463428389207271886998809035125051454420762886664067547763251459 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (75289266931 : Int) * (33173922275241122476154810708138880870113383516605442747167862080930001547550980588998643324656945685550188090570504494004927536561 : Int) * (2222529020708437248971981292187379523576343397460483008588589384884091832076900442559197679463428389207271886998809035125051454420762886664067547763251459 : Int) = (2497640289328875722495283225884845336049576071817282649998959112475732011239808866895918459266958077722556900748219916924472078529453390764291 : Int) * 625045080819 * 3555789956456013180096556391881846088005542658433442226809624997171418354966507071524550497837406433914232262452258342992879603995274214448561 := by decide +kernel
  have hBridge31 : (q11EdgeS005G011082P05LogY * q11EdgeS005G011082P05LogP6) = N3.frac (2497640289328875722495283225884845336049576071817282649998959112475732011239808866895918459266958077722556900748219916924472078529453390764291) (2222529020708437248971981292187379523576343397460483008588589384884091832076900442559197679463428389207271886998809035125051454420762886664067547763251459) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (625045080819 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (625045080819 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (390681353056030241710761 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (75289266931 : Int) * (75289266931 : Int) * (390681353056030241710761 : Int) = (5668473715007370158761 : Int) * 625045080819 * 625045080819 := by decide +kernel
  have hBridge36 : (q11EdgeS005G011082P05LogY * q11EdgeS005G011082P05LogY) = N3.frac (5668473715007370158761) (390681353056030241710761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G011082P05LogY ^ 2) = (q11EdgeS005G011082P05LogY * q11EdgeS005G011082P05LogY) := pow_two q11EdgeS005G011082P05LogY
  have hBridge38 : (q11EdgeS005G011082P05LogY ^ 2) = N3.frac (5668473715007370158761) (390681353056030241710761) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (390681353056030241710761 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (390681353056030241710761 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 390681353056030241710761 - (5668473715007370158761 : Int) * 1) * (390681353056030241710761 : Int) = (385012879341022871552000 : Int) * 1 * 390681353056030241710761 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G011082P05LogY ^ 2)) = N3.frac (385012879341022871552000) (390681353056030241710761) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (2222529020708437248971981292187379523576343397460483008588589384884091832076900442559197679463428389207271886998809035125051454420762886664067547763251459 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (390681353056030241710761 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (2190281903623941962473015327171232562315200133045079203777156705612905378968515832166393377776213213060195096709951554062242325773374783359291372863488000 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (385012879341022871552000 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (2497640289328875722495283225884845336049576071817282649998959112475732011239808866895918459266958077722556900748219916924472078529453390764291 : Int) * 390681353056030241710761 * (2190281903623941962473015327171232562315200133045079203777156705612905378968515832166393377776213213060195096709951554062242325773374783359291372863488000 : Int) = (2497640289328875722495283225884845336049576071817282649998959112475732011239808866895918459266958077722556900748219916924472078529453390764291 : Int) * 2222529020708437248971981292187379523576343397460483008588589384884091832076900442559197679463428389207271886998809035125051454420762886664067547763251459 * (385012879341022871552000 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G011082P05LogY * q11EdgeS005G011082P05LogP6) / ((1 : Rat) - (q11EdgeS005G011082P05LogY ^ 2))) = N3.frac (2497640289328875722495283225884845336049576071817282649998959112475732011239808866895918459266958077722556900748219916924472078529453390764291) (2190281903623941962473015327171232562315200133045079203777156705612905378968515832166393377776213213060195096709951554062242325773374783359291372863488000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (2190281903623941962473015327171232562315200133045079203777156705612905378968515832166393377776213213060195096709951554062242325773374783359291372863488000 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (1095140951811970981236507663585616281157600066522539601888578352806452689484257916083196688888106606530097548354975777031121162886687391679645686431744000 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (2497640289328875722495283225884845336049576071817282649998959112475732011239808866895918459266958077722556900748219916924472078529453390764291 : Int) * (1095140951811970981236507663585616281157600066522539601888578352806452689484257916083196688888106606530097548354975777031121162886687391679645686431744000 : Int) = (2497640289328875722495283225884845336049576071817282649998959112475732011239808866895918459266958077722556900748219916924472078529453390764291 : Int) * 1 * 2190281903623941962473015327171232562315200133045079203777156705612905378968515832166393377776213213060195096709951554062242325773374783359291372863488000 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G011082P05LogY * q11EdgeS005G011082P05LogP6) / ((1 : Rat) - (q11EdgeS005G011082P05LogY ^ 2)))) = N3.frac (2497640289328875722495283225884845336049576071817282649998959112475732011239808866895918459266958077722556900748219916924472078529453390764291) (1095140951811970981236507663585616281157600066522539601888578352806452689484257916083196688888106606530097548354975777031121162886687391679645686431744000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS005G011082P05LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS005G011082P05LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS005G011082P05LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G011082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((1400668695501 : Int) * 274877906944 - (350167173875 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := by decide +kernel
  have hBridge70 : (q11EdgeS005G011082P05LogUp - q11EdgeS005G011082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1400668695500 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (350167173875 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 274877906944 * (1400668695500 : Int) = (1 : Int) * 1099511627776 * (350167173875 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G011082P05LogUp - q11EdgeS005G011082P05LogDown) / q11EdgeS005G011082P05LogDown) = N3.frac (1) (1400668695500) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (243356514993159320484104897519493677385094639447862379240356734043767172054835788327949676472772600618071078771597924927414896378035 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (1095140951811970981236507663585616281157600066522539601888578352806452689484257916083196688888106606530097548354975777031121162886687391679645686431744000 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (84325853289521765555211090096092453649135205122235549345420533166096857090287859538406145044384208702817511223333134831396329542274929159332717855244288000 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((58912634802831385044644989681010893506838904317810072350243105226216630636424848802649450341542246915848043734948666581947133897416 : Int) * 1095140951811970981236507663585616281157600066522539601888578352806452689484257916083196688888106606530097548354975777031121162886687391679645686431744000 - (2497640289328875722495283225884845336049576071817282649998959112475732011239808866895918459266958077722556900748219916924472078529453390764291 : Int) * 243356514993159320484104897519493677385094639447862379240356734043767172054835788327949676472772600618071078771597924927414896378035) * (84325853289521765555211090096092453649135205122235549345420533166096857090287859538406145044384208702817511223333134831396329542274929159332717855244288000 : Int) = (20413910839311520016598623519572829248379243426575137930814990339817033370028273148524090953791506736312465448043056267372776680655307081188569630349818393 : Int) * 243356514993159320484104897519493677385094639447862379240356734043767172054835788327949676472772600618071078771597924927414896378035 * 1095140951811970981236507663585616281157600066522539601888578352806452689484257916083196688888106606530097548354975777031121162886687391679645686431744000 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G011082P05LogY * q11EdgeS005G011082P05LogH0)) - ((2 : Rat) * ((q11EdgeS005G011082P05LogY * q11EdgeS005G011082P05LogP6) / ((1 : Rat) - (q11EdgeS005G011082P05LogY ^ 2))))) = N3.frac (20413910839311520016598623519572829248379243426575137930814990339817033370028273148524090953791506736312465448043056267372776680655307081188569630349818393) (84325853289521765555211090096092453649135205122235549345420533166096857090287859538406145044384208702817511223333134831396329542274929159332717855244288000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G011082P05LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (84325853289521765555211090096092453649135205122235549345420533166096857090287859538406145044384208702817511223333134831396329542274929159332717855244288000 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (84325853289521765555211090096092453649135205122235549345420533166096857090287859538406145044384208702817511223333134831396329542274929159332717855244288000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((20413910839311520016598623519572829248379243426575137930814990339817033370028273148524090953791506736312465448043056267372776680655307081188569630349818393 : Int) * 1 + (0 : Int) * 84325853289521765555211090096092453649135205122235549345420533166096857090287859538406145044384208702817511223333134831396329542274929159332717855244288000) * (84325853289521765555211090096092453649135205122235549345420533166096857090287859538406145044384208702817511223333134831396329542274929159332717855244288000 : Int) = (20413910839311520016598623519572829248379243426575137930814990339817033370028273148524090953791506736312465448043056267372776680655307081188569630349818393 : Int) * 84325853289521765555211090096092453649135205122235549345420533166096857090287859538406145044384208702817511223333134831396329542274929159332717855244288000 * 1 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G011082P05LogY * q11EdgeS005G011082P05LogH0)) - ((2 : Rat) * ((q11EdgeS005G011082P05LogY * q11EdgeS005G011082P05LogP6) / ((1 : Rat) - (q11EdgeS005G011082P05LogY ^ 2))))) + ((q11EdgeS005G011082P05LogK : Rat) * L2.lo)) = N3.frac (20413910839311520016598623519572829248379243426575137930814990339817033370028273148524090953791506736312465448043056267372776680655307081188569630349818393) (84325853289521765555211090096092453649135205122235549345420533166096857090287859538406145044384208702817511223333134831396329542274929159332717855244288000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (243356514993159320484104897519493677385094639447862379240356734043767172054835788327949676472772600618071078771597924927414896378035 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1095140951811970981236507663585616281157600066522539601888578352806452689484257916083196688888106606530097548354975777031121162886687391679645686431744000 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (84325853289521765555211090096092453649135205122235549345420533166096857090287859538406145044384208702817511223333134831396329542274929159332717855244288000 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((58912634802831385044644989681010893506838904317810072350243105226216630636424848802649450341542246915848043734948666581947133897416 : Int) * 1095140951811970981236507663585616281157600066522539601888578352806452689484257916083196688888106606530097548354975777031121162886687391679645686431744000 + (2497640289328875722495283225884845336049576071817282649998959112475732011239808866895918459266958077722556900748219916924472078529453390764291 : Int) * 243356514993159320484104897519493677385094639447862379240356734043767172054835788327949676472772600618071078771597924927414896378035) * (84325853289521765555211090096092453649135205122235549345420533166096857090287859538406145044384208702817511223333134831396329542274929159332717855244288000 : Int) = (20413910839696156621155270380837102865165509608326772645874851867916873073349535878255021519293478179039576992012330030088002547861675781282105452527519207 : Int) * 243356514993159320484104897519493677385094639447862379240356734043767172054835788327949676472772600618071078771597924927414896378035 * 1095140951811970981236507663585616281157600066522539601888578352806452689484257916083196688888106606530097548354975777031121162886687391679645686431744000 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G011082P05LogY * q11EdgeS005G011082P05LogH0)) + ((2 : Rat) * ((q11EdgeS005G011082P05LogY * q11EdgeS005G011082P05LogP6) / ((1 : Rat) - (q11EdgeS005G011082P05LogY ^ 2))))) = N3.frac (20413910839696156621155270380837102865165509608326772645874851867916873073349535878255021519293478179039576992012330030088002547861675781282105452527519207) (84325853289521765555211090096092453649135205122235549345420533166096857090287859538406145044384208702817511223333134831396329542274929159332717855244288000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (84325853289521765555211090096092453649135205122235549345420533166096857090287859538406145044384208702817511223333134831396329542274929159332717855244288000 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1400668695500 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (84325853289521765555211090096092453649135205122235549345420533166096857090287859538406145044384208702817511223333134831396329542274929159332717855244288000 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((20413910839696156621155270380837102865165509608326772645874851867916873073349535878255021519293478179039576992012330030088002547861675781282105452527519207 : Int) * 1400668695500 + (1 : Int) * 84325853289521765555211090096092453649135205122235549345420533166096857090287859538406145044384208702817511223333134831396329542274929159332717855244288000) * (84325853289521765555211090096092453649135205122235549345420533166096857090287859538406145044384208702817511223333134831396329542274929159332717855244288000 : Int) = (20413910839756360617689525590480439318311857843857203407274156339875367367524397628843983589473768108310994915768460347075823837276219086139078269165536743 : Int) * 84325853289521765555211090096092453649135205122235549345420533166096857090287859538406145044384208702817511223333134831396329542274929159332717855244288000 * 1400668695500 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G011082P05LogY * q11EdgeS005G011082P05LogH0)) + ((2 : Rat) * ((q11EdgeS005G011082P05LogY * q11EdgeS005G011082P05LogP6) / ((1 : Rat) - (q11EdgeS005G011082P05LogY ^ 2))))) + ((q11EdgeS005G011082P05LogUp - q11EdgeS005G011082P05LogDown) / q11EdgeS005G011082P05LogDown)) = N3.frac (20413910839756360617689525590480439318311857843857203407274156339875367367524397628843983589473768108310994915768460347075823837276219086139078269165536743) (84325853289521765555211090096092453649135205122235549345420533166096857090287859538406145044384208702817511223333134831396329542274929159332717855244288000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G011082P05LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (84325853289521765555211090096092453649135205122235549345420533166096857090287859538406145044384208702817511223333134831396329542274929159332717855244288000 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (84325853289521765555211090096092453649135205122235549345420533166096857090287859538406145044384208702817511223333134831396329542274929159332717855244288000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((20413910839756360617689525590480439318311857843857203407274156339875367367524397628843983589473768108310994915768460347075823837276219086139078269165536743 : Int) * 1 + (0 : Int) * 84325853289521765555211090096092453649135205122235549345420533166096857090287859538406145044384208702817511223333134831396329542274929159332717855244288000) * (84325853289521765555211090096092453649135205122235549345420533166096857090287859538406145044384208702817511223333134831396329542274929159332717855244288000 : Int) = (20413910839756360617689525590480439318311857843857203407274156339875367367524397628843983589473768108310994915768460347075823837276219086139078269165536743 : Int) * 84325853289521765555211090096092453649135205122235549345420533166096857090287859538406145044384208702817511223333134831396329542274929159332717855244288000 * 1 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G011082P05LogY * q11EdgeS005G011082P05LogH0)) + ((2 : Rat) * ((q11EdgeS005G011082P05LogY * q11EdgeS005G011082P05LogP6) / ((1 : Rat) - (q11EdgeS005G011082P05LogY ^ 2))))) + ((q11EdgeS005G011082P05LogUp - q11EdgeS005G011082P05LogDown) / q11EdgeS005G011082P05LogDown)) + ((q11EdgeS005G011082P05LogK : Rat) * L2.hi)) = N3.frac (20413910839756360617689525590480439318311857843857203407274156339875367367524397628843983589473768108310994915768460347075823837276219086139078269165536743) (84325853289521765555211090096092453649135205122235549345420533166096857090287859538406145044384208702817511223333134831396329542274929159332717855244288000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (84325853289521765555211090096092453649135205122235549345420533166096857090287859538406145044384208702817511223333134831396329542274929159332717855244288000 : Nat) := by decide +kernel
  have hInt113 : (266173794401 : Int) * 84325853289521765555211090096092453649135205122235549345420533166096857090287859538406145044384208702817511223333134831396329542274929159332717855244288000 ≤ (20413910839311520016598623519572829248379243426575137930814990339817033370028273148524090953791506736312465448043056267372776680655307081188569630349818393 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (20413910839311520016598623519572829248379243426575137930814990339817033370028273148524090953791506736312465448043056267372776680655307081188569630349818393 : Int) * 1099511627776 < ((266173794401 : Int)+1) * 84325853289521765555211090096092453649135205122235549345420533166096857090287859538406145044384208702817511223333134831396329542274929159332717855244288000 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G011082P05LogY * q11EdgeS005G011082P05LogH0)) - ((2 : Rat) * ((q11EdgeS005G011082P05LogY * q11EdgeS005G011082P05LogP6) / ((1 : Rat) - (q11EdgeS005G011082P05LogY ^ 2))))) + ((q11EdgeS005G011082P05LogK : Rat) * L2.lo))) = N3.frac (266173794401) 1099511627776 := root129_rdn_cert (266173794401 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (84325853289521765555211090096092453649135205122235549345420533166096857090287859538406145044384208702817511223333134831396329542274929159332717855244288000 : Nat) := by decide +kernel
  have hInt117 : ((266173794408 : Int)-1) * 84325853289521765555211090096092453649135205122235549345420533166096857090287859538406145044384208702817511223333134831396329542274929159332717855244288000 < (20413910839756360617689525590480439318311857843857203407274156339875367367524397628843983589473768108310994915768460347075823837276219086139078269165536743 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (20413910839756360617689525590480439318311857843857203407274156339875367367524397628843983589473768108310994915768460347075823837276219086139078269165536743 : Int) * 1099511627776 ≤ (266173794408 : Int) * 84325853289521765555211090096092453649135205122235549345420533166096857090287859538406145044384208702817511223333134831396329542274929159332717855244288000 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G011082P05LogY * q11EdgeS005G011082P05LogH0)) + ((2 : Rat) * ((q11EdgeS005G011082P05LogY * q11EdgeS005G011082P05LogP6) / ((1 : Rat) - (q11EdgeS005G011082P05LogY ^ 2))))) + ((q11EdgeS005G011082P05LogUp - q11EdgeS005G011082P05LogDown) / q11EdgeS005G011082P05LogDown)) + ((q11EdgeS005G011082P05LogK : Rat) * L2.hi))) = N3.frac (266173794408) 1099511627776 := root129_rup_cert (266173794408 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G011082P05LogPositive.lo = N3.frac (266173794401) (1099511627776) := by simp only [q11EdgeS005G011082P05LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G011082P05LogPositive.hi = N3.frac (33271724301) (137438953472) := by simp only [q11EdgeS005G011082P05LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (266173794401 : Int) * 1099511627776 = (266173794401 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G011082P05LogY * q11EdgeS005G011082P05LogH0)) - ((2 : Rat) * ((q11EdgeS005G011082P05LogY * q11EdgeS005G011082P05LogP6) / ((1 : Rat) - (q11EdgeS005G011082P05LogY ^ 2))))) + ((q11EdgeS005G011082P05LogK : Rat) * L2.lo))) = q11EdgeS005G011082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (266173794408 : Int) * 137438953472 = (33271724301 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G011082P05LogY * q11EdgeS005G011082P05LogH0)) + ((2 : Rat) * ((q11EdgeS005G011082P05LogY * q11EdgeS005G011082P05LogP6) / ((1 : Rat) - (q11EdgeS005G011082P05LogY ^ 2))))) + ((q11EdgeS005G011082P05LogUp - q11EdgeS005G011082P05LogDown) / q11EdgeS005G011082P05LogDown)) + ((q11EdgeS005G011082P05LogK : Rat) * L2.hi))) = q11EdgeS005G011082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G011082P05LogValue : QI := ⟨((266173794401 : Rat) / 1099511627776), ((33271724301 : Rat) / 137438953472)⟩
theorem q11EdgeS005G011082P05LogValue_exact : logI q11EdgeS005G011082P05LogArgument = q11EdgeS005G011082P05LogValue := by
  refine q11LogI082_exact q11EdgeS005G011082P05LogArgument q11EdgeS005G011082P05LogK q11EdgeS005G011082P05LogPositive q11EdgeS005G011082P05LogValue q11EdgeS005G011082P05LogK_exact q11EdgeS005G011082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G011082P05LogArgument = N3.frac (181003364464055300519387721261838496806169) (142085922626888759653948331981242506250000) := by simp only [q11EdgeS005G011082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (142085922626888759653948331981242506250000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 142085922626888759653948331981242506250000 < (181003364464055300519387721261838496806169 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G011082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G011082P05LogPositive.lo = N3.frac (266173794401) (1099511627776) := by simp only [q11EdgeS005G011082P05LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G011082P05LogPositive.hi = N3.frac (33271724301) (137438953472) := by simp only [q11EdgeS005G011082P05LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G011082P05LogValue.lo = N3.frac (266173794401) (1099511627776) := by simp only [q11EdgeS005G011082P05LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G011082P05LogValue.hi = N3.frac (33271724301) (137438953472) := by simp only [q11EdgeS005G011082P05LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (266173794401 : Int) * 1099511627776 = (266173794401 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G011082P05LogPositive.lo = q11EdgeS005G011082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (33271724301 : Int) * 137438953472 = (33271724301 : Int) * 137438953472 := by decide +kernel
  have hBridge20 : q11EdgeS005G011082P05LogPositive.hi = q11EdgeS005G011082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G011082P05AtanMagnitude : Rat := ((1002071227271644249 : Rat) / 32711185831250000000)
def q11EdgeS005G011082P05AtanReduced : Rat := ((1002071227271644249 : Rat) / 32711185831250000000)
def q11EdgeS005G011082P05AtanRatio : Rat := ((1002071227271644249 : Rat) / 32711185831250000000)
def q11EdgeS005G011082P05AtanDown : Rat := ((33682330317 : Rat) / 1099511627776)
def q11EdgeS005G011082P05AtanUp : Rat := ((16841165159 : Rat) / 549755813888)
def q11EdgeS005G011082P05AtanIndex : Nat := 0
theorem q11EdgeS005G011082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G011082P05AtanArgument = q11EdgeS005G011082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS005G011082P05AtanArgument = N3.frac (1002071227271644249) (32711185831250000000) := by simp only [q11EdgeS005G011082P05AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (32711185831250000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 32711185831250000000 ≤ (1002071227271644249 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G011082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G011082P05AtanMagnitude = N3.frac (1002071227271644249) (32711185831250000000) := by simp only [q11EdgeS005G011082P05AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (32711185831250000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (32711185831250000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1002071227271644249 : Int) * 32711185831250000000 = (1002071227271644249 : Int) * 32711185831250000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G011082P05AtanArgument = q11EdgeS005G011082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G011082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS005G011082P05AtanMagnitude = q11EdgeS005G011082P05AtanReduced := by
  have hBridge1 : q11EdgeS005G011082P05AtanMagnitude = N3.frac (1002071227271644249) (32711185831250000000) := by simp only [q11EdgeS005G011082P05AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (32711185831250000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (1002071227271644249 : Int) * 1 ≤ (1 : Int) * 32711185831250000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G011082P05AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G011082P05AtanReduced = N3.frac (1002071227271644249) (32711185831250000000) := by simp only [q11EdgeS005G011082P05AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (32711185831250000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (32711185831250000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1002071227271644249 : Int) * 32711185831250000000 = (1002071227271644249 : Int) * 32711185831250000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G011082P05AtanMagnitude = q11EdgeS005G011082P05AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G011082P05AtanIndex_exact : atIdx q11EdgeS005G011082P05AtanReduced = q11EdgeS005G011082P05AtanIndex := by
  have hBridge1 : q11EdgeS005G011082P05AtanReduced = N3.frac (1002071227271644249) (32711185831250000000) := by simp only [q11EdgeS005G011082P05AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (32711185831250000000 : Int) := by decide +kernel
  have hInt11 : 0 < (8 : Int) := by decide +kernel
  have hInt12 : (1002071227271644249 : Int) * 8 < (1 : Int) * 32711185831250000000 := by decide +kernel
  have hBridge13 : q11EdgeS005G011082P05AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS005G011082P05AtanIndex]
theorem q11EdgeS005G011082P05AtanRatio_exact : (q11EdgeS005G011082P05AtanReduced - (q11EdgeS005G011082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS005G011082P05AtanReduced * ((q11EdgeS005G011082P05AtanIndex : Rat) / 4)) = q11EdgeS005G011082P05AtanRatio := by
  have hBridge1 : q11EdgeS005G011082P05AtanReduced = N3.frac (1002071227271644249) (32711185831250000000) := by simp only [q11EdgeS005G011082P05AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS005G011082P05AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS005G011082P05AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS005G011082P05AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G011082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (32711185831250000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (32711185831250000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((1002071227271644249 : Int) * 1 - (0 : Int) * 32711185831250000000) * (32711185831250000000 : Int) = (1002071227271644249 : Int) * 32711185831250000000 * 1 := by decide +kernel
  have hBridge16 : (q11EdgeS005G011082P05AtanReduced - ((q11EdgeS005G011082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (1002071227271644249) (32711185831250000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (32711185831250000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1002071227271644249 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 32711185831250000000 * 1 := by decide +kernel
  have hBridge22 : (q11EdgeS005G011082P05AtanReduced * ((q11EdgeS005G011082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G011082P05AtanReduced * ((q11EdgeS005G011082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (32711185831250000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (32711185831250000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1002071227271644249 : Int) * 1 * (32711185831250000000 : Int) = (1002071227271644249 : Int) * 32711185831250000000 * (1 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G011082P05AtanReduced - ((q11EdgeS005G011082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G011082P05AtanReduced * ((q11EdgeS005G011082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1002071227271644249) (32711185831250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G011082P05AtanRatio = N3.frac (1002071227271644249) (32711185831250000000) := by simp only [q11EdgeS005G011082P05AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (32711185831250000000 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (32711185831250000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (1002071227271644249 : Int) * 32711185831250000000 = (1002071227271644249 : Int) * 32711185831250000000 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G011082P05AtanReduced - ((q11EdgeS005G011082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G011082P05AtanReduced * ((q11EdgeS005G011082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G011082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G011082P05AtanDown_exact : rdn q11EdgeS005G011082P05AtanRatio = q11EdgeS005G011082P05AtanDown := by
  have hBridge1 : q11EdgeS005G011082P05AtanRatio = N3.frac (1002071227271644249) (32711185831250000000) := by simp only [q11EdgeS005G011082P05AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (32711185831250000000 : Nat) := by decide +kernel
  have hInt3 : (33682330317 : Int) * 32711185831250000000 ≤ (1002071227271644249 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (1002071227271644249 : Int) * 1099511627776 < ((33682330317 : Int)+1) * 32711185831250000000 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G011082P05AtanRatio) = N3.frac (33682330317) 1099511627776 := root129_rdn_cert (33682330317 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G011082P05AtanDown = N3.frac (33682330317) (1099511627776) := by simp only [q11EdgeS005G011082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (33682330317 : Int) * 1099511627776 = (33682330317 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G011082P05AtanRatio) = q11EdgeS005G011082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G011082P05AtanUp_exact : rup q11EdgeS005G011082P05AtanRatio = q11EdgeS005G011082P05AtanUp := by
  have hBridge1 : q11EdgeS005G011082P05AtanRatio = N3.frac (1002071227271644249) (32711185831250000000) := by simp only [q11EdgeS005G011082P05AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (32711185831250000000 : Nat) := by decide +kernel
  have hInt3 : ((33682330318 : Int)-1) * 32711185831250000000 < (1002071227271644249 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (1002071227271644249 : Int) * 1099511627776 ≤ (33682330318 : Int) * 32711185831250000000 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G011082P05AtanRatio) = N3.frac (33682330318) 1099511627776 := root129_rup_cert (33682330318 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G011082P05AtanUp = N3.frac (16841165159) (549755813888) := by simp only [q11EdgeS005G011082P05AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (33682330318 : Int) * 549755813888 = (16841165159 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G011082P05AtanRatio) = q11EdgeS005G011082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G011082P05AtanH0 : Rat := ((993855390969691722881215709702277586839838159164484373734798764539697909411945461894444120145039327420938083820019627529477 : Rat) / (385 * 2 ^ 400))
def q11EdgeS005G011082P05AtanH1 : Rat := ((821892282509790245027207484149692023754637141042611509617111778242891686623683548659556881211407241 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS005G011082P05AtanH2 : Rat := ((135956096500610424411243784362324247399602463731112565724278107605552232757 : Rat) / (385 * 2 ^ 240))
def q11EdgeS005G011082P05AtanH3 : Rat := ((16064792856902217110354395817203994005054631001591 : Rat) / (77 * 2 ^ 160))
def q11EdgeS005G011082P05AtanH4 : Rat := ((13287973521380669445883535 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G011082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G011082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G011082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G011082P05AtanP1 : Rat := ((1134499375583497320489 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G011082P05AtanP2 : Rat := ((1287088833199345316158359511767842779199121 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G011082P05AtanP3 : Rat := ((1460201477585149396993967724293358108414148300147888968884090169 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G011082P05AtanP4 : Rat := ((1656597664546452149716296529465721369068757054914469541001762079947892085034167172641 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G011082P05AtanP5 : Rat := ((1879409016021029920711734942824442863612467664454394759471343959848917497515791939367899482624708569541449 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G011082P05AtanP6 : Rat := ((2132188355141853556854901879009384626408008835983373531725810345150394850109748168910611768684549332193724790206326610922448561 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G011082P05AtanH6_exact : hsum (-q11EdgeS005G011082P05AtanDown ^ 2) 6 0 = q11EdgeS005G011082P05AtanH6 := by
  have hBridge1 : q11EdgeS005G011082P05AtanDown = N3.frac (33682330317) (1099511627776) := by simp only [q11EdgeS005G011082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (33682330317 : Int) * (33682330317 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1134499375583497320489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G011082P05AtanDown * q11EdgeS005G011082P05AtanDown) = N3.frac (1134499375583497320489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082P05AtanDown ^ 2) = (q11EdgeS005G011082P05AtanDown * q11EdgeS005G011082P05AtanDown) := pow_two q11EdgeS005G011082P05AtanDown
  have hBridge8 : (q11EdgeS005G011082P05AtanDown ^ 2) = N3.frac (1134499375583497320489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G011082P05AtanDown ^ 2)) = N3.frac (-1134499375583497320489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1134499375583497320489) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G011082P05AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G011082P05AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G011082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G011082P05AtanH5_exact : hsum (-q11EdgeS005G011082P05AtanDown ^ 2) 5 1 = q11EdgeS005G011082P05AtanH5 := by
  have hBridge1 : q11EdgeS005G011082P05AtanDown = N3.frac (33682330317) (1099511627776) := by simp only [q11EdgeS005G011082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (33682330317 : Int) * (33682330317 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1134499375583497320489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G011082P05AtanDown * q11EdgeS005G011082P05AtanDown) = N3.frac (1134499375583497320489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082P05AtanDown ^ 2) = (q11EdgeS005G011082P05AtanDown * q11EdgeS005G011082P05AtanDown) := pow_two q11EdgeS005G011082P05AtanDown
  have hBridge8 : (q11EdgeS005G011082P05AtanDown ^ 2) = N3.frac (1134499375583497320489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G011082P05AtanDown ^ 2)) = N3.frac (-1134499375583497320489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1134499375583497320489) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G011082P05AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G011082P05AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G011082P05AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G011082P05AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-1134499375583497320489 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G011082P05AtanDown ^ 2)) * q11EdgeS005G011082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G011082P05AtanDown ^ 2)) * q11EdgeS005G011082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G011082P05AtanDown ^ 2)) * q11EdgeS005G011082P05AtanH6)) = q11EdgeS005G011082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G011082P05AtanDown ^ 2) 5 0 q11EdgeS005G011082P05AtanH6 q11EdgeS005G011082P05AtanH5 q11EdgeS005G011082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_afd4aa6ccff1a995 : q11EdgeS005G011082P05AtanH4 = N3.frac (13287973521380669445883535) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G011082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082P05AtanH4_exact : hsum (-q11EdgeS005G011082P05AtanDown ^ 2) 4 2 = q11EdgeS005G011082P05AtanH4 := by
  have hBridge1 : q11EdgeS005G011082P05AtanDown = N3.frac (33682330317) (1099511627776) := by simp only [q11EdgeS005G011082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (33682330317 : Int) * (33682330317 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1134499375583497320489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G011082P05AtanDown * q11EdgeS005G011082P05AtanDown) = N3.frac (1134499375583497320489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082P05AtanDown ^ 2) = (q11EdgeS005G011082P05AtanDown * q11EdgeS005G011082P05AtanDown) := pow_two q11EdgeS005G011082P05AtanDown
  have hBridge8 : (q11EdgeS005G011082P05AtanDown ^ 2) = N3.frac (1134499375583497320489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G011082P05AtanDown ^ 2)) = N3.frac (-1134499375583497320489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1134499375583497320489) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G011082P05AtanH4 = N3.frac (13287973521380669445883535) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_afd4aa6ccff1a995
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G011082P05AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G011082P05AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1134499375583497320489 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-1134499375583497320489 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G011082P05AtanDown ^ 2)) * q11EdgeS005G011082P05AtanH5) = N3.frac (-1134499375583497320489) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-1134499375583497320489 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13287973521380669445883535 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G011082P05AtanDown ^ 2)) * q11EdgeS005G011082P05AtanH5)) = N3.frac (13287973521380669445883535) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13287973521380669445883535 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13287973521380669445883535 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G011082P05AtanDown ^ 2)) * q11EdgeS005G011082P05AtanH5)) = q11EdgeS005G011082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G011082P05AtanDown ^ 2) 4 1 q11EdgeS005G011082P05AtanH5 q11EdgeS005G011082P05AtanH4 q11EdgeS005G011082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_cc3009cf5dfd5e76 : q11EdgeS005G011082P05AtanH3 = N3.frac (16064792856902217110354395817203994005054631001591) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G011082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082P05AtanH3_exact : hsum (-q11EdgeS005G011082P05AtanDown ^ 2) 3 3 = q11EdgeS005G011082P05AtanH3 := by
  have hBridge1 : q11EdgeS005G011082P05AtanDown = N3.frac (33682330317) (1099511627776) := by simp only [q11EdgeS005G011082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (33682330317 : Int) * (33682330317 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1134499375583497320489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G011082P05AtanDown * q11EdgeS005G011082P05AtanDown) = N3.frac (1134499375583497320489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082P05AtanDown ^ 2) = (q11EdgeS005G011082P05AtanDown * q11EdgeS005G011082P05AtanDown) := pow_two q11EdgeS005G011082P05AtanDown
  have hBridge8 : (q11EdgeS005G011082P05AtanDown ^ 2) = N3.frac (1134499375583497320489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G011082P05AtanDown ^ 2)) = N3.frac (-1134499375583497320489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1134499375583497320489) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G011082P05AtanH3 = N3.frac (16064792856902217110354395817203994005054631001591) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_cc3009cf5dfd5e76
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G011082P05AtanH4 = N3.frac (13287973521380669445883535) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_afd4aa6ccff1a995
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1134499375583497320489 : Int) * (13287973521380669445883535 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-1675021962530712840876763239302744451518138735 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G011082P05AtanDown ^ 2)) * q11EdgeS005G011082P05AtanH4) = N3.frac (-1675021962530712840876763239302744451518138735) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-1675021962530712840876763239302744451518138735 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16064792856902217110354395817203994005054631001591 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G011082P05AtanDown ^ 2)) * q11EdgeS005G011082P05AtanH4)) = N3.frac (16064792856902217110354395817203994005054631001591) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16064792856902217110354395817203994005054631001591 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16064792856902217110354395817203994005054631001591 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G011082P05AtanDown ^ 2)) * q11EdgeS005G011082P05AtanH4)) = q11EdgeS005G011082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G011082P05AtanDown ^ 2) 3 2 q11EdgeS005G011082P05AtanH4 q11EdgeS005G011082P05AtanH3 q11EdgeS005G011082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_38d4d8eaee55ad83 : q11EdgeS005G011082P05AtanH2 = N3.frac (135956096500610424411243784362324247399602463731112565724278107605552232757) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G011082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082P05AtanH2_exact : hsum (-q11EdgeS005G011082P05AtanDown ^ 2) 2 4 = q11EdgeS005G011082P05AtanH2 := by
  have hBridge1 : q11EdgeS005G011082P05AtanDown = N3.frac (33682330317) (1099511627776) := by simp only [q11EdgeS005G011082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (33682330317 : Int) * (33682330317 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1134499375583497320489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G011082P05AtanDown * q11EdgeS005G011082P05AtanDown) = N3.frac (1134499375583497320489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082P05AtanDown ^ 2) = (q11EdgeS005G011082P05AtanDown * q11EdgeS005G011082P05AtanDown) := pow_two q11EdgeS005G011082P05AtanDown
  have hBridge8 : (q11EdgeS005G011082P05AtanDown ^ 2) = N3.frac (1134499375583497320489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G011082P05AtanDown ^ 2)) = N3.frac (-1134499375583497320489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1134499375583497320489) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G011082P05AtanH2 = N3.frac (135956096500610424411243784362324247399602463731112565724278107605552232757) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_38d4d8eaee55ad83
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G011082P05AtanH3 = N3.frac (16064792856902217110354395817203994005054631001591) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_cc3009cf5dfd5e76
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-1134499375583497320489 : Int) * (16064792856902217110354395817203994005054631001591 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-18225497465033793334024638976095663822759265662018810217113978795897999 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G011082P05AtanDown ^ 2)) * q11EdgeS005G011082P05AtanH3) = N3.frac (-18225497465033793334024638976095663822759265662018810217113978795897999) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-18225497465033793334024638976095663822759265662018810217113978795897999 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135956096500610424411243784362324247399602463731112565724278107605552232757 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G011082P05AtanDown ^ 2)) * q11EdgeS005G011082P05AtanH3)) = N3.frac (135956096500610424411243784362324247399602463731112565724278107605552232757) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135956096500610424411243784362324247399602463731112565724278107605552232757 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135956096500610424411243784362324247399602463731112565724278107605552232757 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G011082P05AtanDown ^ 2)) * q11EdgeS005G011082P05AtanH3)) = q11EdgeS005G011082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G011082P05AtanDown ^ 2) 2 3 q11EdgeS005G011082P05AtanH3 q11EdgeS005G011082P05AtanH2 q11EdgeS005G011082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_8a8d85f88ac3b92c : q11EdgeS005G011082P05AtanH1 = N3.frac (821892282509790245027207484149692023754637141042611509617111778242891686623683548659556881211407241) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G011082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082P05AtanH1_exact : hsum (-q11EdgeS005G011082P05AtanDown ^ 2) 1 5 = q11EdgeS005G011082P05AtanH1 := by
  have hBridge1 : q11EdgeS005G011082P05AtanDown = N3.frac (33682330317) (1099511627776) := by simp only [q11EdgeS005G011082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (33682330317 : Int) * (33682330317 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1134499375583497320489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G011082P05AtanDown * q11EdgeS005G011082P05AtanDown) = N3.frac (1134499375583497320489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082P05AtanDown ^ 2) = (q11EdgeS005G011082P05AtanDown * q11EdgeS005G011082P05AtanDown) := pow_two q11EdgeS005G011082P05AtanDown
  have hBridge8 : (q11EdgeS005G011082P05AtanDown ^ 2) = N3.frac (1134499375583497320489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G011082P05AtanDown ^ 2)) = N3.frac (-1134499375583497320489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1134499375583497320489) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G011082P05AtanH1 = N3.frac (821892282509790245027207484149692023754637141042611509617111778242891686623683548659556881211407241) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8a8d85f88ac3b92c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G011082P05AtanH2 = N3.frac (135956096500610424411243784362324247399602463731112565724278107605552232757) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_38d4d8eaee55ad83
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-1134499375583497320489 : Int) * (135956096500610424411243784362324247399602463731112565724278107605552232757 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-154242106586712231625290908528513455801366688233268937499746922887635933954354366427840753058173 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G011082P05AtanDown ^ 2)) * q11EdgeS005G011082P05AtanH2) = N3.frac (-154242106586712231625290908528513455801366688233268937499746922887635933954354366427840753058173) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-154242106586712231625290908528513455801366688233268937499746922887635933954354366427840753058173 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (821892282509790245027207484149692023754637141042611509617111778242891686623683548659556881211407241 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G011082P05AtanDown ^ 2)) * q11EdgeS005G011082P05AtanH2)) = N3.frac (821892282509790245027207484149692023754637141042611509617111778242891686623683548659556881211407241) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (821892282509790245027207484149692023754637141042611509617111778242891686623683548659556881211407241 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (821892282509790245027207484149692023754637141042611509617111778242891686623683548659556881211407241 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G011082P05AtanDown ^ 2)) * q11EdgeS005G011082P05AtanH2)) = q11EdgeS005G011082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G011082P05AtanDown ^ 2) 1 4 q11EdgeS005G011082P05AtanH2 q11EdgeS005G011082P05AtanH1 q11EdgeS005G011082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_f672cbae39a0f3c9 : q11EdgeS005G011082P05AtanH0 = N3.frac (993855390969691722881215709702277586839838159164484373734798764539697909411945461894444120145039327420938083820019627529477) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G011082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082P05AtanH0_exact : hsum (-q11EdgeS005G011082P05AtanDown ^ 2) 0 6 = q11EdgeS005G011082P05AtanH0 := by
  have hBridge1 : q11EdgeS005G011082P05AtanDown = N3.frac (33682330317) (1099511627776) := by simp only [q11EdgeS005G011082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (33682330317 : Int) * (33682330317 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1134499375583497320489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G011082P05AtanDown * q11EdgeS005G011082P05AtanDown) = N3.frac (1134499375583497320489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082P05AtanDown ^ 2) = (q11EdgeS005G011082P05AtanDown * q11EdgeS005G011082P05AtanDown) := pow_two q11EdgeS005G011082P05AtanDown
  have hBridge8 : (q11EdgeS005G011082P05AtanDown ^ 2) = N3.frac (1134499375583497320489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G011082P05AtanDown ^ 2)) = N3.frac (-1134499375583497320489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1134499375583497320489) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G011082P05AtanH0 = N3.frac (993855390969691722881215709702277586839838159164484373734798764539697909411945461894444120145039327420938083820019627529477) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f672cbae39a0f3c9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G011082P05AtanH1 = N3.frac (821892282509790245027207484149692023754637141042611509617111778242891686623683548659556881211407241) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8a8d85f88ac3b92c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-1134499375583497320489 : Int) * (821892282509790245027207484149692023754637141042611509617111778242891686623683548659556881211407241 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-310812093768084136313171518881984777098571074766678705005087728451425064538398037969340867813737681884637389488157420283 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G011082P05AtanDown ^ 2)) * q11EdgeS005G011082P05AtanH1) = N3.frac (-310812093768084136313171518881984777098571074766678705005087728451425064538398037969340867813737681884637389488157420283) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-310812093768084136313171518881984777098571074766678705005087728451425064538398037969340867813737681884637389488157420283 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (993855390969691722881215709702277586839838159164484373734798764539697909411945461894444120145039327420938083820019627529477 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G011082P05AtanDown ^ 2)) * q11EdgeS005G011082P05AtanH1)) = N3.frac (993855390969691722881215709702277586839838159164484373734798764539697909411945461894444120145039327420938083820019627529477) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (993855390969691722881215709702277586839838159164484373734798764539697909411945461894444120145039327420938083820019627529477 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (993855390969691722881215709702277586839838159164484373734798764539697909411945461894444120145039327420938083820019627529477 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G011082P05AtanDown ^ 2)) * q11EdgeS005G011082P05AtanH1)) = q11EdgeS005G011082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G011082P05AtanDown ^ 2) 0 5 q11EdgeS005G011082P05AtanH1 q11EdgeS005G011082P05AtanH0 q11EdgeS005G011082P05AtanH1_exact hBridge33
theorem q11EdgeS005G011082P05AtanP0_exact : (q11EdgeS005G011082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G011082P05AtanP0 := by
  have hBridge1 : q11EdgeS005G011082P05AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G011082P05AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G011082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_fd01afd29657ba29 : q11EdgeS005G011082P05AtanP1 = N3.frac (1134499375583497320489) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G011082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082P05AtanP1_exact : (q11EdgeS005G011082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G011082P05AtanP1 := by
  have hBridge1 : q11EdgeS005G011082P05AtanP1 = N3.frac (1134499375583497320489) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_fd01afd29657ba29
  have hBridge2 : q11EdgeS005G011082P05AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G011082P05AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G011082P05AtanDown = N3.frac (33682330317) (1099511627776) := by simp only [q11EdgeS005G011082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (33682330317 : Int) * (33682330317 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1134499375583497320489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G011082P05AtanDown * q11EdgeS005G011082P05AtanDown) = N3.frac (1134499375583497320489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G011082P05AtanDown ^ 2) = (q11EdgeS005G011082P05AtanDown * q11EdgeS005G011082P05AtanDown) := pow_two q11EdgeS005G011082P05AtanDown
  have hBridge10 : (q11EdgeS005G011082P05AtanDown ^ 2) = N3.frac (1134499375583497320489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1134499375583497320489 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1134499375583497320489 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G011082P05AtanP0 * (q11EdgeS005G011082P05AtanDown ^ 2)) = N3.frac (1134499375583497320489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1134499375583497320489 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1134499375583497320489 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G011082P05AtanP0 * (q11EdgeS005G011082P05AtanDown ^ 2)) = q11EdgeS005G011082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G011082P05AtanDown ^ 2) 0 q11EdgeS005G011082P05AtanP0 q11EdgeS005G011082P05AtanP1 q11EdgeS005G011082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_60d665b594b0490d : q11EdgeS005G011082P05AtanP2 = N3.frac (1287088833199345316158359511767842779199121) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G011082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082P05AtanP2_exact : (q11EdgeS005G011082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G011082P05AtanP2 := by
  have hBridge1 : q11EdgeS005G011082P05AtanP2 = N3.frac (1287088833199345316158359511767842779199121) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_60d665b594b0490d
  have hBridge2 : q11EdgeS005G011082P05AtanP1 = N3.frac (1134499375583497320489) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_fd01afd29657ba29
  have hBridge3 : q11EdgeS005G011082P05AtanDown = N3.frac (33682330317) (1099511627776) := by simp only [q11EdgeS005G011082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (33682330317 : Int) * (33682330317 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1134499375583497320489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G011082P05AtanDown * q11EdgeS005G011082P05AtanDown) = N3.frac (1134499375583497320489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G011082P05AtanDown ^ 2) = (q11EdgeS005G011082P05AtanDown * q11EdgeS005G011082P05AtanDown) := pow_two q11EdgeS005G011082P05AtanDown
  have hBridge10 : (q11EdgeS005G011082P05AtanDown ^ 2) = N3.frac (1134499375583497320489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1134499375583497320489 : Int) * (1134499375583497320489 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (1287088833199345316158359511767842779199121 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G011082P05AtanP1 * (q11EdgeS005G011082P05AtanDown ^ 2)) = N3.frac (1287088833199345316158359511767842779199121) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1287088833199345316158359511767842779199121 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (1287088833199345316158359511767842779199121 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G011082P05AtanP1 * (q11EdgeS005G011082P05AtanDown ^ 2)) = q11EdgeS005G011082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G011082P05AtanDown ^ 2) 1 q11EdgeS005G011082P05AtanP1 q11EdgeS005G011082P05AtanP2 q11EdgeS005G011082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_67cb15852b030db2 : q11EdgeS005G011082P05AtanP3 = N3.frac (1460201477585149396993967724293358108414148300147888968884090169) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G011082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082P05AtanP3_exact : (q11EdgeS005G011082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G011082P05AtanP3 := by
  have hBridge1 : q11EdgeS005G011082P05AtanP3 = N3.frac (1460201477585149396993967724293358108414148300147888968884090169) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_67cb15852b030db2
  have hBridge2 : q11EdgeS005G011082P05AtanP2 = N3.frac (1287088833199345316158359511767842779199121) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_60d665b594b0490d
  have hBridge3 : q11EdgeS005G011082P05AtanDown = N3.frac (33682330317) (1099511627776) := by simp only [q11EdgeS005G011082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (33682330317 : Int) * (33682330317 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1134499375583497320489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G011082P05AtanDown * q11EdgeS005G011082P05AtanDown) = N3.frac (1134499375583497320489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G011082P05AtanDown ^ 2) = (q11EdgeS005G011082P05AtanDown * q11EdgeS005G011082P05AtanDown) := pow_two q11EdgeS005G011082P05AtanDown
  have hBridge10 : (q11EdgeS005G011082P05AtanDown ^ 2) = N3.frac (1134499375583497320489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1287088833199345316158359511767842779199121 : Int) * (1134499375583497320489 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1460201477585149396993967724293358108414148300147888968884090169 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G011082P05AtanP2 * (q11EdgeS005G011082P05AtanDown ^ 2)) = N3.frac (1460201477585149396993967724293358108414148300147888968884090169) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1460201477585149396993967724293358108414148300147888968884090169 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1460201477585149396993967724293358108414148300147888968884090169 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G011082P05AtanP2 * (q11EdgeS005G011082P05AtanDown ^ 2)) = q11EdgeS005G011082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G011082P05AtanDown ^ 2) 2 q11EdgeS005G011082P05AtanP2 q11EdgeS005G011082P05AtanP3 q11EdgeS005G011082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_6672c746e6551f98 : q11EdgeS005G011082P05AtanP4 = N3.frac (1656597664546452149716296529465721369068757054914469541001762079947892085034167172641) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G011082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082P05AtanP4_exact : (q11EdgeS005G011082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G011082P05AtanP4 := by
  have hBridge1 : q11EdgeS005G011082P05AtanP4 = N3.frac (1656597664546452149716296529465721369068757054914469541001762079947892085034167172641) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6672c746e6551f98
  have hBridge2 : q11EdgeS005G011082P05AtanP3 = N3.frac (1460201477585149396993967724293358108414148300147888968884090169) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_67cb15852b030db2
  have hBridge3 : q11EdgeS005G011082P05AtanDown = N3.frac (33682330317) (1099511627776) := by simp only [q11EdgeS005G011082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (33682330317 : Int) * (33682330317 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1134499375583497320489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G011082P05AtanDown * q11EdgeS005G011082P05AtanDown) = N3.frac (1134499375583497320489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G011082P05AtanDown ^ 2) = (q11EdgeS005G011082P05AtanDown * q11EdgeS005G011082P05AtanDown) := pow_two q11EdgeS005G011082P05AtanDown
  have hBridge10 : (q11EdgeS005G011082P05AtanDown ^ 2) = N3.frac (1134499375583497320489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1460201477585149396993967724293358108414148300147888968884090169 : Int) * (1134499375583497320489 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (1656597664546452149716296529465721369068757054914469541001762079947892085034167172641 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G011082P05AtanP3 * (q11EdgeS005G011082P05AtanDown ^ 2)) = N3.frac (1656597664546452149716296529465721369068757054914469541001762079947892085034167172641) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1656597664546452149716296529465721369068757054914469541001762079947892085034167172641 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (1656597664546452149716296529465721369068757054914469541001762079947892085034167172641 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G011082P05AtanP3 * (q11EdgeS005G011082P05AtanDown ^ 2)) = q11EdgeS005G011082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G011082P05AtanDown ^ 2) 3 q11EdgeS005G011082P05AtanP3 q11EdgeS005G011082P05AtanP4 q11EdgeS005G011082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_9e784cedbd3f898b : q11EdgeS005G011082P05AtanP5 = N3.frac (1879409016021029920711734942824442863612467664454394759471343959848917497515791939367899482624708569541449) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G011082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082P05AtanP5_exact : (q11EdgeS005G011082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G011082P05AtanP5 := by
  have hBridge1 : q11EdgeS005G011082P05AtanP5 = N3.frac (1879409016021029920711734942824442863612467664454394759471343959848917497515791939367899482624708569541449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9e784cedbd3f898b
  have hBridge2 : q11EdgeS005G011082P05AtanP4 = N3.frac (1656597664546452149716296529465721369068757054914469541001762079947892085034167172641) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6672c746e6551f98
  have hBridge3 : q11EdgeS005G011082P05AtanDown = N3.frac (33682330317) (1099511627776) := by simp only [q11EdgeS005G011082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (33682330317 : Int) * (33682330317 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1134499375583497320489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G011082P05AtanDown * q11EdgeS005G011082P05AtanDown) = N3.frac (1134499375583497320489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G011082P05AtanDown ^ 2) = (q11EdgeS005G011082P05AtanDown * q11EdgeS005G011082P05AtanDown) := pow_two q11EdgeS005G011082P05AtanDown
  have hBridge10 : (q11EdgeS005G011082P05AtanDown ^ 2) = N3.frac (1134499375583497320489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1656597664546452149716296529465721369068757054914469541001762079947892085034167172641 : Int) * (1134499375583497320489 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1879409016021029920711734942824442863612467664454394759471343959848917497515791939367899482624708569541449 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G011082P05AtanP4 * (q11EdgeS005G011082P05AtanDown ^ 2)) = N3.frac (1879409016021029920711734942824442863612467664454394759471343959848917497515791939367899482624708569541449) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1879409016021029920711734942824442863612467664454394759471343959848917497515791939367899482624708569541449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1879409016021029920711734942824442863612467664454394759471343959848917497515791939367899482624708569541449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G011082P05AtanP4 * (q11EdgeS005G011082P05AtanDown ^ 2)) = q11EdgeS005G011082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G011082P05AtanDown ^ 2) 4 q11EdgeS005G011082P05AtanP4 q11EdgeS005G011082P05AtanP5 q11EdgeS005G011082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_ad0b52f7d50d3798 : q11EdgeS005G011082P05AtanP6 = N3.frac (2132188355141853556854901879009384626408008835983373531725810345150394850109748168910611768684549332193724790206326610922448561) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G011082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082P05AtanP6_exact : (q11EdgeS005G011082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G011082P05AtanP6 := by
  have hBridge1 : q11EdgeS005G011082P05AtanP6 = N3.frac (2132188355141853556854901879009384626408008835983373531725810345150394850109748168910611768684549332193724790206326610922448561) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_ad0b52f7d50d3798
  have hBridge2 : q11EdgeS005G011082P05AtanP5 = N3.frac (1879409016021029920711734942824442863612467664454394759471343959848917497515791939367899482624708569541449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9e784cedbd3f898b
  have hBridge3 : q11EdgeS005G011082P05AtanDown = N3.frac (33682330317) (1099511627776) := by simp only [q11EdgeS005G011082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (33682330317 : Int) * (33682330317 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1134499375583497320489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G011082P05AtanDown * q11EdgeS005G011082P05AtanDown) = N3.frac (1134499375583497320489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G011082P05AtanDown ^ 2) = (q11EdgeS005G011082P05AtanDown * q11EdgeS005G011082P05AtanDown) := pow_two q11EdgeS005G011082P05AtanDown
  have hBridge10 : (q11EdgeS005G011082P05AtanDown ^ 2) = N3.frac (1134499375583497320489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1879409016021029920711734942824442863612467664454394759471343959848917497515791939367899482624708569541449 : Int) * (1134499375583497320489 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (2132188355141853556854901879009384626408008835983373531725810345150394850109748168910611768684549332193724790206326610922448561 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G011082P05AtanP5 * (q11EdgeS005G011082P05AtanDown ^ 2)) = N3.frac (2132188355141853556854901879009384626408008835983373531725810345150394850109748168910611768684549332193724790206326610922448561) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2132188355141853556854901879009384626408008835983373531725810345150394850109748168910611768684549332193724790206326610922448561 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (2132188355141853556854901879009384626408008835983373531725810345150394850109748168910611768684549332193724790206326610922448561 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G011082P05AtanP5 * (q11EdgeS005G011082P05AtanDown ^ 2)) = q11EdgeS005G011082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G011082P05AtanDown ^ 2) 5 q11EdgeS005G011082P05AtanP5 q11EdgeS005G011082P05AtanP6 q11EdgeS005G011082P05AtanP5_exact hBridge19
def q11EdgeS005G011082P05AtanSeries : QI := ⟨((526100038798651727665553277871070248392415274270306401932590659681609061807557474979280463795309720315022065916470739749656344211483513024725023662779574154947 : Rat) / (5005 * 2 ^ 520)), ((526100038814276079215183964795615731535623743072230043168402510309101072758481850334358952079978478336593357674448725669466700835182415152053191957310915840317 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS005G011082P05AtanShifted : QI := ⟨((526100038798651727665553277871070248392415274270306401932590659681609061807557474979280463795309720315022065916470739749656344211483513024725023662779574154947 : Rat) / (5005 * 2 ^ 520)), ((526100038814276079215183964795615731535623743072230043168402510309101072758481850334358952079978478336593357674448725669466700835182415152053191957310915840317 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS005G011082P05AtanPositive : QI := ⟨((526100038798651727665553277871070248392415274270306401932590659681609061807557474979280463795309720315022065916470739749656344211483513024725023662779574154947 : Rat) / (5005 * 2 ^ 520)), ((526100038814276079215183964795615731535623743072230043168402510309101072758481850334358952079978478336593357674448725669466700835182415152053191957310915840317 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS005G011082P05AtanValue : QI := ⟨((33671800009 : Rat) / 1099511627776), ((33671800011 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_cd8a062dad0e49c9 : q11EdgeS005G011082P05AtanSeries.lo = N3.frac (526100038798651727665553277871070248392415274270306401932590659681609061807557474979280463795309720315022065916470739749656344211483513024725023662779574154947) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G011082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6b5597a58c2d8cf2 : q11EdgeS005G011082P05AtanSeries.hi = N3.frac (526100038814276079215183964795615731535623743072230043168402510309101072758481850334358952079978478336593357674448725669466700835182415152053191957310915840317) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G011082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082P05AtanSeries_exact : atser q11EdgeS005G011082P05AtanRatio = q11EdgeS005G011082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G011082P05AtanRatio q11EdgeS005G011082P05AtanDown q11EdgeS005G011082P05AtanUp q11EdgeS005G011082P05AtanH0 q11EdgeS005G011082P05AtanP6 q11EdgeS005G011082P05AtanSeries
    q11EdgeS005G011082P05AtanDown_exact q11EdgeS005G011082P05AtanUp_exact q11EdgeS005G011082P05AtanH0_exact q11EdgeS005G011082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G011082P05AtanDown = N3.frac (33682330317) (1099511627776) := by simp only [q11EdgeS005G011082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G011082P05AtanUp = N3.frac (16841165159) (549755813888) := by simp only [q11EdgeS005G011082P05AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G011082P05AtanH0 = N3.frac (993855390969691722881215709702277586839838159164484373734798764539697909411945461894444120145039327420938083820019627529477) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f672cbae39a0f3c9
  have hBridge7 : q11EdgeS005G011082P05AtanP6 = N3.frac (2132188355141853556854901879009384626408008835983373531725810345150394850109748168910611768684549332193724790206326610922448561) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_ad0b52f7d50d3798
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1099511627776 ≤ (33682330317 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G011082P05AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (33682330317 : Int) * (993855390969691722881215709702277586839838159164484373734798764539697909411945461894444120145039327420938083820019627529477 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (33475365565972335545745934488721695407165081051799383411120370944749611444207490273117803441823648575147552241230934271871150968254209 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G011082P05AtanDown * q11EdgeS005G011082P05AtanH0) = N3.frac (33475365565972335545745934488721695407165081051799383411120370944749611444207490273117803441823648575147552241230934271871150968254209) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (33682330317 : Int) * (2132188355141853556854901879009384626408008835983373531725810345150394850109748168910611768684549332193724790206326610922448561 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (71817072475948816893628144729418061729576194827846662815583623119851378384372241526933135639380587181230800618321019492277052502043323837 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G011082P05AtanDown * q11EdgeS005G011082P05AtanP6) = N3.frac (71817072475948816893628144729418061729576194827846662815583623119851378384372241526933135639380587181230800618321019492277052502043323837) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (71817072475948816893628144729418061729576194827846662815583623119851378384372241526933135639380587181230800618321019492277052502043323837 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (71817072475948816893628144729418061729576194827846662815583623119851378384372241526933135639380587181230800618321019492277052502043323837 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G011082P05AtanDown * q11EdgeS005G011082P05AtanP6) / (13 : Rat)) = N3.frac (71817072475948816893628144729418061729576194827846662815583623119851378384372241526933135639380587181230800618321019492277052502043323837) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((33475365565972335545745934488721695407165081051799383411120370944749611444207490273117803441823648575147552241230934271871150968254209 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (71817072475948816893628144729418061729576194827846662815583623119851378384372241526933135639380587181230800618321019492277052502043323837 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (526100038798651727665553277871070248392415274270306401932590659681609061807557474979280463795309720315022065916470739749656344211483513024725023662779574154947 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G011082P05AtanDown * q11EdgeS005G011082P05AtanH0) - ((q11EdgeS005G011082P05AtanDown * q11EdgeS005G011082P05AtanP6) / (13 : Rat))) = N3.frac (526100038798651727665553277871070248392415274270306401932590659681609061807557474979280463795309720315022065916470739749656344211483513024725023662779574154947) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((33475365565972335545745934488721695407165081051799383411120370944749611444207490273117803441823648575147552241230934271871150968254209 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (71817072475948816893628144729418061729576194827846662815583623119851378384372241526933135639380587181230800618321019492277052502043323837 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (526100038798651727720852423677550837400508945711958309464364329699050992175556864781566025151276346290760580358793791879204060687590698033778354089352933509437 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G011082P05AtanDown * q11EdgeS005G011082P05AtanH0) + ((q11EdgeS005G011082P05AtanDown * q11EdgeS005G011082P05AtanP6) / (13 : Rat))) = N3.frac (526100038798651727720852423677550837400508945711958309464364329699050992175556864781566025151276346290760580358793791879204060687590698033778354089352933509437) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((16841165159 : Int) * 1099511627776 - (33682330317 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge43 : (q11EdgeS005G011082P05AtanUp - q11EdgeS005G011082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((526100038798651727720852423677550837400508945711958309464364329699050992175556864781566025151276346290760580358793791879204060687590698033778354089352933509437 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (526100038814276079215183964795615731535623743072230043168402510309101072758481850334358952079978478336593357674448725669466700835182415152053191957310915840317 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G011082P05AtanDown * q11EdgeS005G011082P05AtanH0) + ((q11EdgeS005G011082P05AtanDown * q11EdgeS005G011082P05AtanP6) / (13 : Rat))) + (q11EdgeS005G011082P05AtanUp - q11EdgeS005G011082P05AtanDown)) = N3.frac (526100038814276079215183964795615731535623743072230043168402510309101072758481850334358952079978478336593357674448725669466700835182415152053191957310915840317) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G011082P05AtanSeries.lo = N3.frac (526100038798651727665553277871070248392415274270306401932590659681609061807557474979280463795309720315022065916470739749656344211483513024725023662779574154947) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cd8a062dad0e49c9
  have hBridge52 : q11EdgeS005G011082P05AtanSeries.hi = N3.frac (526100038814276079215183964795615731535623743072230043168402510309101072758481850334358952079978478336593357674448725669466700835182415152053191957310915840317) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6b5597a58c2d8cf2
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (526100038798651727665553277871070248392415274270306401932590659681609061807557474979280463795309720315022065916470739749656344211483513024725023662779574154947 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (526100038798651727665553277871070248392415274270306401932590659681609061807557474979280463795309720315022065916470739749656344211483513024725023662779574154947 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G011082P05AtanDown * q11EdgeS005G011082P05AtanH0) - ((q11EdgeS005G011082P05AtanDown * q11EdgeS005G011082P05AtanP6) / (13 : Rat))) = q11EdgeS005G011082P05AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (526100038814276079215183964795615731535623743072230043168402510309101072758481850334358952079978478336593357674448725669466700835182415152053191957310915840317 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (526100038814276079215183964795615731535623743072230043168402510309101072758481850334358952079978478336593357674448725669466700835182415152053191957310915840317 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G011082P05AtanDown * q11EdgeS005G011082P05AtanH0) + ((q11EdgeS005G011082P05AtanDown * q11EdgeS005G011082P05AtanP6) / (13 : Rat))) + (q11EdgeS005G011082P05AtanUp - q11EdgeS005G011082P05AtanDown)) = q11EdgeS005G011082P05AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_08ec07953f0f773b : q11EdgeS005G011082P05AtanShifted.lo = N3.frac (526100038798651727665553277871070248392415274270306401932590659681609061807557474979280463795309720315022065916470739749656344211483513024725023662779574154947) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G011082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e5e6ab51e0055d37 : q11EdgeS005G011082P05AtanShifted.hi = N3.frac (526100038814276079215183964795615731535623743072230043168402510309101072758481850334358952079978478336593357674448725669466700835182415152053191957310915840317) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G011082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082P05AtanShifted_exact : atanS q11EdgeS005G011082P05AtanReduced = q11EdgeS005G011082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G011082P05AtanReduced q11EdgeS005G011082P05AtanRatio q11EdgeS005G011082P05AtanIndex q11EdgeS005G011082P05AtanSeries q11EdgeS005G011082P05AtanShifted
    q11EdgeS005G011082P05AtanIndex_exact q11EdgeS005G011082P05AtanRatio_exact q11EdgeS005G011082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G011082P05AtanSeries.lo = N3.frac (526100038798651727665553277871070248392415274270306401932590659681609061807557474979280463795309720315022065916470739749656344211483513024725023662779574154947) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cd8a062dad0e49c9
  have hBridge5 : q11EdgeS005G011082P05AtanSeries.hi = N3.frac (526100038814276079215183964795615731535623743072230043168402510309101072758481850334358952079978478336593357674448725669466700835182415152053191957310915840317) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6b5597a58c2d8cf2
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (526100038798651727665553277871070248392415274270306401932590659681609061807557474979280463795309720315022065916470739749656344211483513024725023662779574154947 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (526100038798651727665553277871070248392415274270306401932590659681609061807557474979280463795309720315022065916470739749656344211483513024725023662779574154947 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS005G011082P05AtanSeries.lo) = N3.frac (526100038798651727665553277871070248392415274270306401932590659681609061807557474979280463795309720315022065916470739749656344211483513024725023662779574154947) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (526100038814276079215183964795615731535623743072230043168402510309101072758481850334358952079978478336593357674448725669466700835182415152053191957310915840317 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (526100038814276079215183964795615731535623743072230043168402510309101072758481850334358952079978478336593357674448725669466700835182415152053191957310915840317 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS005G011082P05AtanSeries.hi) = N3.frac (526100038814276079215183964795615731535623743072230043168402510309101072758481850334358952079978478336593357674448725669466700835182415152053191957310915840317) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS005G011082P05AtanShifted.lo = N3.frac (526100038798651727665553277871070248392415274270306401932590659681609061807557474979280463795309720315022065916470739749656344211483513024725023662779574154947) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_08ec07953f0f773b
  have hBridge17 : q11EdgeS005G011082P05AtanShifted.hi = N3.frac (526100038814276079215183964795615731535623743072230043168402510309101072758481850334358952079978478336593357674448725669466700835182415152053191957310915840317) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e5e6ab51e0055d37
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (526100038798651727665553277871070248392415274270306401932590659681609061807557474979280463795309720315022065916470739749656344211483513024725023662779574154947 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (526100038798651727665553277871070248392415274270306401932590659681609061807557474979280463795309720315022065916470739749656344211483513024725023662779574154947 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS005G011082P05AtanSeries.lo) = q11EdgeS005G011082P05AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (526100038814276079215183964795615731535623743072230043168402510309101072758481850334358952079978478336593357674448725669466700835182415152053191957310915840317 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (526100038814276079215183964795615731535623743072230043168402510309101072758481850334358952079978478336593357674448725669466700835182415152053191957310915840317 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS005G011082P05AtanSeries.hi) = q11EdgeS005G011082P05AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS005G011082P05AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_234280b6175f13e2 : q11EdgeS005G011082P05AtanPositive.lo = N3.frac (526100038798651727665553277871070248392415274270306401932590659681609061807557474979280463795309720315022065916470739749656344211483513024725023662779574154947) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G011082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c83e8c5432ff7720 : q11EdgeS005G011082P05AtanPositive.hi = N3.frac (526100038814276079215183964795615731535623743072230043168402510309101072758481850334358952079978478336593357674448725669466700835182415152053191957310915840317) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G011082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082P05AtanPositive_exact : atanP q11EdgeS005G011082P05AtanMagnitude = q11EdgeS005G011082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G011082P05AtanMagnitude q11EdgeS005G011082P05AtanReduced q11EdgeS005G011082P05AtanShifted q11EdgeS005G011082P05AtanPositive
    q11EdgeS005G011082P05AtanReduced_exact q11EdgeS005G011082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G011082P05AtanMagnitude = N3.frac (1002071227271644249) (32711185831250000000) := by simp only [q11EdgeS005G011082P05AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (32711185831250000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (1002071227271644249 : Int) * 1 ≤ (1 : Int) * 32711185831250000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G011082P05AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G011082P05AtanShifted.lo = N3.frac (526100038798651727665553277871070248392415274270306401932590659681609061807557474979280463795309720315022065916470739749656344211483513024725023662779574154947) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_08ec07953f0f773b
  have hBridge10 : q11EdgeS005G011082P05AtanShifted.hi = N3.frac (526100038814276079215183964795615731535623743072230043168402510309101072758481850334358952079978478336593357674448725669466700835182415152053191957310915840317) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e5e6ab51e0055d37
  have hBridge11 : q11EdgeS005G011082P05AtanPositive.lo = N3.frac (526100038798651727665553277871070248392415274270306401932590659681609061807557474979280463795309720315022065916470739749656344211483513024725023662779574154947) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_234280b6175f13e2
  have hBridge12 : q11EdgeS005G011082P05AtanPositive.hi = N3.frac (526100038814276079215183964795615731535623743072230043168402510309101072758481850334358952079978478336593357674448725669466700835182415152053191957310915840317) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c83e8c5432ff7720
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt15 : (526100038798651727665553277871070248392415274270306401932590659681609061807557474979280463795309720315022065916470739749656344211483513024725023662779574154947 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (526100038798651727665553277871070248392415274270306401932590659681609061807557474979280463795309720315022065916470739749656344211483513024725023662779574154947 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G011082P05AtanShifted.lo = q11EdgeS005G011082P05AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (526100038814276079215183964795615731535623743072230043168402510309101072758481850334358952079978478336593357674448725669466700835182415152053191957310915840317 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (526100038814276079215183964795615731535623743072230043168402510309101072758481850334358952079978478336593357674448725669466700835182415152053191957310915840317 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G011082P05AtanShifted.hi = q11EdgeS005G011082P05AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G011082P05AtanValue_exact : atanI q11EdgeS005G011082P05AtanArgument = q11EdgeS005G011082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G011082P05AtanArgument q11EdgeS005G011082P05AtanMagnitude q11EdgeS005G011082P05AtanPositive q11EdgeS005G011082P05AtanValue
    q11EdgeS005G011082P05AtanMagnitude_exact q11EdgeS005G011082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G011082P05AtanArgument = N3.frac (1002071227271644249) (32711185831250000000) := by simp only [q11EdgeS005G011082P05AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (32711185831250000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 32711185831250000000 ≤ (1002071227271644249 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G011082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G011082P05AtanPositive.lo = N3.frac (526100038798651727665553277871070248392415274270306401932590659681609061807557474979280463795309720315022065916470739749656344211483513024725023662779574154947) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_234280b6175f13e2
  have hBridge10 : q11EdgeS005G011082P05AtanPositive.hi = N3.frac (526100038814276079215183964795615731535623743072230043168402510309101072758481850334358952079978478336593357674448725669466700835182415152053191957310915840317) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c83e8c5432ff7720
  have hInt11 : 0 < ((5005 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (33671800009 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) ≤ (526100038798651727665553277871070248392415274270306401932590659681609061807557474979280463795309720315022065916470739749656344211483513024725023662779574154947 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 12314286136554242535404615448412925411897434975867514368860888340163505197780685906554901326425570827077014085879839836221543257840294002047736858122925954301952 rfl
  have hInt13 : (526100038798651727665553277871070248392415274270306401932590659681609061807557474979280463795309720315022065916470739749656344211483513024725023662779574154947 : Int) * 1099511627776 < ((33671800009 : Int)+1) * ((5005 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 4864870007922608276337591301288261114319326862741107418148756466448316618671948363881804174329719196753669933377341011016354517128996899093229647675589476220927 rfl
  have hBridge14 : (rdn q11EdgeS005G011082P05AtanPositive.lo) = N3.frac (33671800009) 1099511627776 := root129_rdn_cert (33671800009 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((5005 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt16 : ((33671800011 : Int)-1) * ((5005 * 2 ^ 520 : Nat) : Int) < (526100038814276079215183964795615731535623743072230043168402510309101072758481850334358952079978478336593357674448725669466700835182415152053191957310915840317 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 12314286197356296355710452158449251337392248432503416730155951510638160979866418278235688022940389125291717999687352805529888858993706636163399647854822468616191 rfl
  have hInt17 : (526100038814276079215183964795615731535623743072230043168402510309101072758481850334358952079978478336593357674448725669466700835182415152053191957310915840317 : Int) * 1099511627776 ≤ (33671800011 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 4864869947120554456031754591251935188824513406105205056853693295973660836586215992201017477814900898538966019569828041708008915975584264977566857943692961906688 rfl
  have hBridge18 : (rup q11EdgeS005G011082P05AtanPositive.hi) = N3.frac (33671800011) 1099511627776 := root129_rup_cert (33671800011 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G011082P05AtanValue.lo = N3.frac (33671800009) (1099511627776) := by simp only [q11EdgeS005G011082P05AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G011082P05AtanValue.hi = N3.frac (33671800011) (1099511627776) := by simp only [q11EdgeS005G011082P05AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (33671800009 : Int) * 1099511627776 = (33671800009 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G011082P05AtanPositive.lo) = q11EdgeS005G011082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (33671800011 : Int) * 1099511627776 = (33671800011 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G011082P05AtanPositive.hi) = q11EdgeS005G011082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G011082P05 : EV := ⟨⟨((4587526003 : Rat) / 1099511627776), ((4587526007 : Rat) / 1099511627776)⟩, ⟨((266173794401 : Rat) / 2199023255552), ((33271724301 : Rat) / 274877906944)⟩, ⟨((33671800009 : Rat) / 1099511627776), ((33671800011 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G011082P05AtU_exact : edge q11EdgeS005G011082P05U q11EdgeS005G011082Y = q11EdgeS005G011082P05 := by
  refine q11Edge082_exact q11EdgeS005G011082P05U q11EdgeS005G011082Y q11EdgeS005G011082P05LogArgument q11EdgeS005G011082P05AtanArgument q11EdgeS005G011082P05LogValue q11EdgeS005G011082P05AtanValue q11EdgeS005G011082P05
    q11EdgeS005G011082P05LogArgument_exact q11EdgeS005G011082P05AtanArgument_exact q11EdgeS005G011082P05LogValue_exact q11EdgeS005G011082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G011082P05U = N3.frac (13026925954531375237) (376942863875798502500) := by simp only [q11EdgeS005G011082P05U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 376942863875798502500 ≤ (13026925954531375237 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G011082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (150777145550319401 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 150777145550319401 ≤ (170098166322500000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G011082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G011082P05LogValue.lo = N3.frac (266173794401) (1099511627776) := by simp only [q11EdgeS005G011082P05LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G011082P05LogValue.hi = N3.frac (33271724301) (137438953472) := by simp only [q11EdgeS005G011082P05LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (266173794401 : Int) * (2199023255552 : Int) = (266173794401 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082P05LogValue.lo) = N3.frac (266173794401) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (33271724301 : Int) * (274877906944 : Int) = (33271724301 : Int) * 2 * 137438953472 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082P05LogValue.hi) = N3.frac (33271724301) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G011082P05AtanValue.lo = N3.frac (33671800009) (1099511627776) := by simp only [q11EdgeS005G011082P05AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G011082P05AtanValue.hi = N3.frac (33671800011) (1099511627776) := by simp only [q11EdgeS005G011082P05AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((266173794401 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1932849461151 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082P05LogValue.lo) - (1 : Rat)) = N3.frac (-1932849461151) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (376942863875798502500 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (828906123677252799551116410880000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (13026925954531375237 : Int) * (-1932849461151 : Int) * (828906123677252799551116410880000 : Int) = (-25179086811669944953558434917787 : Int) * 376942863875798502500 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G011082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082P05LogValue.lo) - (1 : Rat))) = N3.frac (-25179086811669944953558434917787) (828906123677252799551116410880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (150777145550319401 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (5180663272982829997194477568 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (170098166322500000 : Int) * (33671800009 : Int) * (5180663272982829997194477568 : Int) = (178984732447151218653203125 : Int) * 150777145550319401 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G011082Y * q11EdgeS005G011082P05AtanValue.lo) = N3.frac (178984732447151218653203125) (5180663272982829997194477568) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (828906123677252799551116410880000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (5180663272982829997194477568 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (828906123677252799551116410880000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-25179086811669944953558434917787 : Int) * 5180663272982829997194477568 + (178984732447151218653203125 : Int) * 828906123677252799551116410880000) * (828906123677252799551116410880000 : Int) = (3458470379874250030954065082213 : Int) * 828906123677252799551116410880000 * 5180663272982829997194477568 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G011082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS005G011082Y * q11EdgeS005G011082P05AtanValue.lo)) = N3.frac (3458470379874250030954065082213) (828906123677252799551116410880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((33271724301 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-241606182643 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082P05LogValue.hi) - (1 : Rat)) = N3.frac (-241606182643) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (376942863875798502500 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (103613265459656599943889551360000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (13026925954531375237 : Int) * (-241606182643 : Int) * (103613265459656599943889551360000 : Int) = (-3147385851447344558984589411391 : Int) * 376942863875798502500 * 274877906944 := by decide +kernel
  have hBridge67 : (q11EdgeS005G011082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082P05LogValue.hi) - (1 : Rat))) = N3.frac (-3147385851447344558984589411391) (103613265459656599943889551360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (150777145550319401 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (5180663272982829997194477568 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (170098166322500000 : Int) * (33671800011 : Int) * (5180663272982829997194477568 : Int) = (178984732457782354048359375 : Int) * 150777145550319401 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G011082Y * q11EdgeS005G011082P05AtanValue.hi) = N3.frac (178984732457782354048359375) (5180663272982829997194477568) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (103613265459656599943889551360000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (5180663272982829997194477568 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (103613265459656599943889551360000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-3147385851447344558984589411391 : Int) * 5180663272982829997194477568 + (178984732457782354048359375 : Int) * 103613265459656599943889551360000) * (103613265459656599943889551360000 : Int) = (432308797708302521982598088609 : Int) * 103613265459656599943889551360000 * 5180663272982829997194477568 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G011082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS005G011082Y * q11EdgeS005G011082P05AtanValue.hi)) = N3.frac (432308797708302521982598088609) (103613265459656599943889551360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (828906123677252799551116410880000 : Nat) := by decide +kernel
  have hInt79 : (4587526003 : Int) * 828906123677252799551116410880000 ≤ (3458470379874250030954065082213 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (3458470379874250030954065082213 : Int) * 1099511627776 < ((4587526003 : Int)+1) * 828906123677252799551116410880000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G011082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS005G011082Y * q11EdgeS005G011082P05AtanValue.lo))) = N3.frac (4587526003) 1099511627776 := root129_rdn_cert (4587526003 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (103613265459656599943889551360000 : Nat) := by decide +kernel
  have hInt83 : ((4587526007 : Int)-1) * 103613265459656599943889551360000 < (432308797708302521982598088609 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (432308797708302521982598088609 : Int) * 1099511627776 ≤ (4587526007 : Int) * 103613265459656599943889551360000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G011082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS005G011082Y * q11EdgeS005G011082P05AtanValue.hi))) = N3.frac (4587526007) 1099511627776 := root129_rup_cert (4587526007 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G011082P05.g.lo = N3.frac (4587526003) (1099511627776) := by simp only [q11EdgeS005G011082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (4587526003 : Int) * 1099511627776 = (4587526003 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G011082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS005G011082Y * q11EdgeS005G011082P05AtanValue.lo))) = q11EdgeS005G011082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G011082P05.g.hi = N3.frac (4587526007) (1099511627776) := by simp only [q11EdgeS005G011082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (4587526007 : Int) * 1099511627776 = (4587526007 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G011082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS005G011082Y * q11EdgeS005G011082P05AtanValue.hi))) = q11EdgeS005G011082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G011082P05.l.lo = N3.frac (266173794401) (2199023255552) := by simp only [q11EdgeS005G011082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (266173794401 : Int) * 2199023255552 = (266173794401 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082P05LogValue.lo) = q11EdgeS005G011082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G011082P05.l.hi = N3.frac (33271724301) (274877906944) := by simp only [q11EdgeS005G011082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (33271724301 : Int) * 274877906944 = (33271724301 : Int) * 274877906944 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082P05LogValue.hi) = q11EdgeS005G011082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G011082P05.a.lo = N3.frac (33671800009) (1099511627776) := by simp only [q11EdgeS005G011082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (33671800009 : Int) * 1099511627776 = (33671800009 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G011082P05AtanValue.lo = q11EdgeS005G011082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G011082P05.a.hi = N3.frac (33671800011) (1099511627776) := by simp only [q11EdgeS005G011082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (33671800011 : Int) * 1099511627776 = (33671800011 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G011082P05AtanValue.hi = q11EdgeS005G011082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G011082P05_exact : edge (q11EdgeS005G011082X - pinnedEdge 5) q11EdgeS005G011082Y = q11EdgeS005G011082P05 := by
  rw [q11EdgeS005G011082P05U_exact]
  exact q11EdgeS005G011082P05AtU_exact

end Li2Lean.P0.Q11Data
end
