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

def q11EdgeS005G011082P07U : Rat := ((-20302197503604562597 : Rat) / 94235715968949625625)
def q11EdgeS005G011082P07LogArgument : Rat := ((11714283202489770917099998092765691384409 : Rat) / 8880370164180547478371770748827656640625)
def q11EdgeS005G011082P07AtanArgument : Rat := ((-20302197503604562597 : Rat) / 106311353951562500000)
theorem q11EdgeS005G011082P07U_exact : q11EdgeS005G011082X - pinnedEdge 7 = q11EdgeS005G011082P07U := by
  have hBridge1 : q11EdgeS005G011082X = N3.frac (685703863691710129849) (753885727751597005000) := by simp only [q11EdgeS005G011082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (753885727751597005000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (94235715968949625625 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((685703863691710129849 : Int) * 32 - (36 : Int) * 753885727751597005000) * (94235715968949625625 : Int) = (-20302197503604562597 : Int) * 753885727751597005000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G011082X - pinnedEdge 7) = N3.frac (-20302197503604562597) (94235715968949625625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G011082P07U = N3.frac (-20302197503604562597) (94235715968949625625) := by simp only [q11EdgeS005G011082P07U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (94235715968949625625 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (94235715968949625625 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-20302197503604562597 : Int) * 94235715968949625625 = (-20302197503604562597 : Int) * 94235715968949625625 := by decide +kernel
  have hBridge12 : (q11EdgeS005G011082X - pinnedEdge 7) = q11EdgeS005G011082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G011082P07LogArgument_exact : q11EdgeS005G011082P07U ^ 2 + q11EdgeS005G011082Y ^ 2 = q11EdgeS005G011082P07LogArgument := by
  have hBridge1 : q11EdgeS005G011082P07U = N3.frac (-20302197503604562597) (94235715968949625625) := by simp only [q11EdgeS005G011082P07U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (94235715968949625625 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (94235715968949625625 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (8880370164180547478371770748827656640625 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-20302197503604562597 : Int) * (-20302197503604562597 : Int) * (8880370164180547478371770748827656640625 : Int) = (412179223475367333503806686515691384409 : Int) * 94235715968949625625 * 94235715968949625625 := by decide +kernel
  have hBridge6 : (q11EdgeS005G011082P07U * q11EdgeS005G011082P07U) = N3.frac (412179223475367333503806686515691384409) (8880370164180547478371770748827656640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082P07U ^ 2) = (q11EdgeS005G011082P07U * q11EdgeS005G011082P07U) := pow_two q11EdgeS005G011082P07U
  have hBridge8 : (q11EdgeS005G011082P07U ^ 2) = N3.frac (412179223475367333503806686515691384409) (8880370164180547478371770748827656640625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G011082Y = N3.frac (170098166322500000) (150777145550319401) := by simp only [q11EdgeS005G011082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (150777145550319401 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (150777145550319401 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (22733747620302201544631733116998801 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (170098166322500000 : Int) * (170098166322500000 : Int) * (22733747620302201544631733116998801 : Int) = (28933386186276873174006250000000000 : Int) * 150777145550319401 * 150777145550319401 := by decide +kernel
  have hBridge14 : (q11EdgeS005G011082Y * q11EdgeS005G011082Y) = N3.frac (28933386186276873174006250000000000) (22733747620302201544631733116998801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G011082Y ^ 2) = (q11EdgeS005G011082Y * q11EdgeS005G011082Y) := pow_two q11EdgeS005G011082Y
  have hBridge16 : (q11EdgeS005G011082Y ^ 2) = N3.frac (28933386186276873174006250000000000) (22733747620302201544631733116998801) := hBridge15.trans hBridge14
  have hInt17 : (8880370164180547478371770748827656640625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (22733747620302201544631733116998801 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8880370164180547478371770748827656640625 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((412179223475367333503806686515691384409 : Int) * 22733747620302201544631733116998801 + (28933386186276873174006250000000000 : Int) * 8880370164180547478371770748827656640625) * (8880370164180547478371770748827656640625 : Int) = (11714283202489770917099998092765691384409 : Int) * 8880370164180547478371770748827656640625 * 22733747620302201544631733116998801 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G011082P07U ^ 2) + (q11EdgeS005G011082Y ^ 2)) = N3.frac (11714283202489770917099998092765691384409) (8880370164180547478371770748827656640625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G011082P07LogArgument = N3.frac (11714283202489770917099998092765691384409) (8880370164180547478371770748827656640625) := by simp only [q11EdgeS005G011082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (8880370164180547478371770748827656640625 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (8880370164180547478371770748827656640625 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (11714283202489770917099998092765691384409 : Int) * 8880370164180547478371770748827656640625 = (11714283202489770917099998092765691384409 : Int) * 8880370164180547478371770748827656640625 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G011082P07U ^ 2) + (q11EdgeS005G011082Y ^ 2)) = q11EdgeS005G011082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G011082P07AtanArgument_exact : q11EdgeS005G011082P07U / q11EdgeS005G011082Y = q11EdgeS005G011082P07AtanArgument := by
  have hBridge1 : q11EdgeS005G011082P07U = N3.frac (-20302197503604562597) (94235715968949625625) := by simp only [q11EdgeS005G011082P07U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G011082Y = N3.frac (170098166322500000) (150777145550319401) := by simp only [q11EdgeS005G011082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (94235715968949625625 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (150777145550319401 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (106311353951562500000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (170098166322500000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-20302197503604562597 : Int) * 150777145550319401 * (106311353951562500000 : Int) = (-20302197503604562597 : Int) * 94235715968949625625 * (170098166322500000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G011082P07U / q11EdgeS005G011082Y) = N3.frac (-20302197503604562597) (106311353951562500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G011082P07AtanArgument = N3.frac (-20302197503604562597) (106311353951562500000) := by simp only [q11EdgeS005G011082P07AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (106311353951562500000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (106311353951562500000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-20302197503604562597 : Int) * 106311353951562500000 = (-20302197503604562597 : Int) * 106311353951562500000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G011082P07U / q11EdgeS005G011082Y) = q11EdgeS005G011082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G011082P07LogK : Int := 0
def q11EdgeS005G011082P07LogDown : Rat := ((1450388931325 : Rat) / 1099511627776)
def q11EdgeS005G011082P07LogUp : Rat := ((725194465663 : Rat) / 549755813888)
def q11EdgeS005G011082P07LogY : Rat := ((350877303549 : Rat) / 2549900559101)
theorem q11EdgeS005G011082P07LogK_exact : logRed q11EdgeS005G011082P07LogArgument = q11EdgeS005G011082P07LogK := by
  have hBridge1 : q11EdgeS005G011082P07LogArgument = N3.frac (11714283202489770917099998092765691384409) (8880370164180547478371770748827656640625) := by simp only [q11EdgeS005G011082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (8880370164180547478371770748827656640625 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (3363604469836945339393723044534436642739 : Int) * 11714283202489770917099998092765691384409 + (-4437001455160214275268888238329512893402 : Int) * 8880370164180547478371770748827656640625 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G011082P07LogArgument.num = (11714283202489770917099998092765691384409 : Int) ∧ q11EdgeS005G011082P07LogArgument.den = (8880370164180547478371770748827656640625 : Nat) := N3.canonical hInt2 (3363604469836945339393723044534436642739) (-4437001455160214275268888238329512893402) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 133 ≤ 11714283202489770917099998092765691384409 := by decide +kernel
  have hInt6 : (11714283202489770917099998092765691384409 : Nat) < 2 ^ (133 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 11714283202489770917099998092765691384409 = 133 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 132 ≤ 8880370164180547478371770748827656640625 := by decide +kernel
  have hInt9 : (8880370164180547478371770748827656640625 : Nat) < 2 ^ (132 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 8880370164180547478371770748827656640625 = 132 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (8880370164180547478371770748827656640625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (17760740328361094956743541497655313281250 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (11714283202489770917099998092765691384409 : Int) * 1 * (17760740328361094956743541497655313281250 : Int) = (11714283202489770917099998092765691384409 : Int) * 8880370164180547478371770748827656640625 * (2 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G011082P07LogArgument / pow2z (1 : Int)) = N3.frac (11714283202489770917099998092765691384409) (17760740328361094956743541497655313281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (17760740328361094956743541497655313281250 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (11714283202489770917099998092765691384409 : Int) * 3 ≤ (4 : Int) * 17760740328361094956743541497655313281250 := by decide +kernel
  have hBridge42 : (q11EdgeS005G011082P07LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (17760740328361094956743541497655313281250 : Int) := by decide +kernel
  have hInt44 : 0 < (3 : Int) := by decide +kernel
  have hInt45 : (11714283202489770917099998092765691384409 : Int) * 3 < (2 : Int) * 17760740328361094956743541497655313281250 := by decide +kernel
  have hBridge46 : (q11EdgeS005G011082P07LogArgument / pow2z (1 : Int)) < ((2 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge38] using N3.lt hInt43 hInt44 hInt45
  have hInt47 : (133 : Int) - 132 = 1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G011082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G011082P07LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 11714283202489770917099998092765691384409 : Int) - (Nat.log2 8880370164180547478371770748827656640625 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_lower q11EdgeS005G011082P07LogArgument 1 he hBridge42 hBridge46
theorem q11EdgeS005G011082P07LogDown_exact : rdn (q11EdgeS005G011082P07LogArgument / pow2z q11EdgeS005G011082P07LogK) = q11EdgeS005G011082P07LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G011082P07LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G011082P07LogK]
  have hBridge8 : pow2z q11EdgeS005G011082P07LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G011082P07LogArgument = N3.frac (11714283202489770917099998092765691384409) (8880370164180547478371770748827656640625) := by simp only [q11EdgeS005G011082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (8880370164180547478371770748827656640625 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (8880370164180547478371770748827656640625 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11714283202489770917099998092765691384409 : Int) * 1 * (8880370164180547478371770748827656640625 : Int) = (11714283202489770917099998092765691384409 : Int) * 8880370164180547478371770748827656640625 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G011082P07LogArgument / pow2z q11EdgeS005G011082P07LogK) = N3.frac (11714283202489770917099998092765691384409) (8880370164180547478371770748827656640625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (8880370164180547478371770748827656640625 : Nat) := by decide +kernel
  have hInt17 : (1450388931325 : Int) * 8880370164180547478371770748827656640625 ≤ (11714283202489770917099998092765691384409 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (11714283202489770917099998092765691384409 : Int) * 1099511627776 < ((1450388931325 : Int)+1) * 8880370164180547478371770748827656640625 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G011082P07LogArgument / pow2z q11EdgeS005G011082P07LogK)) = N3.frac (1450388931325) 1099511627776 := root129_rdn_cert (1450388931325 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G011082P07LogDown = N3.frac (1450388931325) (1099511627776) := by simp only [q11EdgeS005G011082P07LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1450388931325 : Int) * 1099511627776 = (1450388931325 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G011082P07LogArgument / pow2z q11EdgeS005G011082P07LogK)) = q11EdgeS005G011082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G011082P07LogUp_exact : rup (q11EdgeS005G011082P07LogArgument / pow2z q11EdgeS005G011082P07LogK) = q11EdgeS005G011082P07LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G011082P07LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G011082P07LogK]
  have hBridge8 : pow2z q11EdgeS005G011082P07LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G011082P07LogArgument = N3.frac (11714283202489770917099998092765691384409) (8880370164180547478371770748827656640625) := by simp only [q11EdgeS005G011082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (8880370164180547478371770748827656640625 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (8880370164180547478371770748827656640625 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11714283202489770917099998092765691384409 : Int) * 1 * (8880370164180547478371770748827656640625 : Int) = (11714283202489770917099998092765691384409 : Int) * 8880370164180547478371770748827656640625 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G011082P07LogArgument / pow2z q11EdgeS005G011082P07LogK) = N3.frac (11714283202489770917099998092765691384409) (8880370164180547478371770748827656640625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (8880370164180547478371770748827656640625 : Nat) := by decide +kernel
  have hInt17 : ((1450388931326 : Int)-1) * 8880370164180547478371770748827656640625 < (11714283202489770917099998092765691384409 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (11714283202489770917099998092765691384409 : Int) * 1099511627776 ≤ (1450388931326 : Int) * 8880370164180547478371770748827656640625 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G011082P07LogArgument / pow2z q11EdgeS005G011082P07LogK)) = N3.frac (1450388931326) 1099511627776 := root129_rup_cert (1450388931326 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G011082P07LogUp = N3.frac (725194465663) (549755813888) := by simp only [q11EdgeS005G011082P07LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1450388931326 : Int) * 549755813888 = (725194465663 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G011082P07LogArgument / pow2z q11EdgeS005G011082P07LogK)) = q11EdgeS005G011082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G011082P07LogY_exact : logCoordinate q11EdgeS005G011082P07LogDown = q11EdgeS005G011082P07LogY := by
  have hBridge1 : q11EdgeS005G011082P07LogDown = N3.frac (1450388931325) (1099511627776) := by simp only [q11EdgeS005G011082P07LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1450388931325 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (350877303549 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G011082P07LogDown - (1 : Rat)) = N3.frac (350877303549) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((1450388931325 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2549900559101 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G011082P07LogDown + (1 : Rat)) = N3.frac (2549900559101) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2549900559101 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2549900559101 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (350877303549 : Int) * 1099511627776 * (2549900559101 : Int) = (350877303549 : Int) * 1099511627776 * (2549900559101 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G011082P07LogDown - (1 : Rat)) / (q11EdgeS005G011082P07LogDown + (1 : Rat))) = N3.frac (350877303549) (2549900559101) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G011082P07LogDown = ((q11EdgeS005G011082P07LogDown - (1 : Rat)) / (q11EdgeS005G011082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G011082P07LogDown = N3.frac (350877303549) (2549900559101) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G011082P07LogY = N3.frac (350877303549) (2549900559101) := by simp only [q11EdgeS005G011082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2549900559101 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2549900559101 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (350877303549 : Int) * 2549900559101 = (350877303549 : Int) * 2549900559101 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G011082P07LogDown = q11EdgeS005G011082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G011082P07LogH0 : Rat := ((643219202353675604606664969055605282506118461682765033635455655402238210882981708711396421449620757617063311385339916619764916 : Rat) / 639138723848324675152916664494481069041491882168114483180676593529599973014357911877428773873623807647090659831444636112255055)
def q11EdgeS005G011082P07LogH1 : Rat := ((99430997314801064231390696979273885544330782161978780114766895938299639933840998115256088795718891383 : Rat) / 294896689745142067675598506123107491456345676475960362317632150037665208112540164733263978258560212165)
def q11EdgeS005G011082P07LogH2 : Rat := ((3065160803078713655511100189083037077810958932884692020713820506000437225376 : Rat) / 15118271994227621802943655108574941933497279350795122094362123844516852753055)
def q11EdgeS005G011082P07LogH3 : Rat := ((67427111182268232852088018153155361822164703598753 : Rat) / 465035022852871641247465230026768957729526974060411)
def q11EdgeS005G011082P07LogH4 : Rat := ((72629955413651870125168820 : Rat) / 643697293269055646998891899)
def q11EdgeS005G011082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G011082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G011082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G011082P07LogP1 : Rat := ((123114882145817087995401 : Rat) / 6501992861303592393928201)
def q11EdgeS005G011082P07LogP2 : Rat := ((15157274205778431185537444466822518424597150801 : Rat) / 42275911168442876477042293638797177975411543096401)
def q11EdgeS005G011082P07LogP3 : Rat := ((1866086027496244860186977886725490132878589660799507822663965191466201 : Rat) / 274877672622320396417157365610453489699950533650820401715674978991215504601)
def q11EdgeS005G011082P07LogP4 : Rat := ((229742961349156171883434507267795104952216801663789904008934348883531613379814304327134941601 : Rat) / 1787252665122073137427869734079439342159670766520971892834134242652516412803273725656145322779152801)
def q11EdgeS005G011082P07LogP5 : Rat := ((28284777610332372512374673479027862800382590261116941180463433084073389293361001207618305681078856663707384291577001 : Rat) / 11620704069969539548234848445354201255299852403056626966921392609629090418442871125044159524974978320856193815117175202041001)
def q11EdgeS005G011082P07LogP6 : Rat := ((3482277062016715928377235044814845073859553055937026858387968727252174892505692523372410616465170576202187288830080471727192953236125372401 : Rat) / 75557734906263547997813390830116518322045424992554184200624318091752067391212264735578937475264310287834750442317380583757083881667324117415052169201)
theorem q11EdgeS005G011082P07LogH6_exact : hsum (q11EdgeS005G011082P07LogY ^ 2) 6 0 = q11EdgeS005G011082P07LogH6 := by
  have hBridge1 : q11EdgeS005G011082P07LogY = N3.frac (350877303549) (2549900559101) := by simp only [q11EdgeS005G011082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2549900559101 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2549900559101 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6501992861303592393928201 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (350877303549 : Int) * (350877303549 : Int) * (6501992861303592393928201 : Int) = (123114882145817087995401 : Int) * 2549900559101 * 2549900559101 := by decide +kernel
  have hBridge6 : (q11EdgeS005G011082P07LogY * q11EdgeS005G011082P07LogY) = N3.frac (123114882145817087995401) (6501992861303592393928201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082P07LogY ^ 2) = (q11EdgeS005G011082P07LogY * q11EdgeS005G011082P07LogY) := pow_two q11EdgeS005G011082P07LogY
  have hBridge8 : (q11EdgeS005G011082P07LogY ^ 2) = N3.frac (123114882145817087995401) (6501992861303592393928201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G011082P07LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G011082P07LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G011082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G011082P07LogH5_exact : hsum (q11EdgeS005G011082P07LogY ^ 2) 5 1 = q11EdgeS005G011082P07LogH5 := by
  have hBridge1 : q11EdgeS005G011082P07LogY = N3.frac (350877303549) (2549900559101) := by simp only [q11EdgeS005G011082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2549900559101 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2549900559101 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6501992861303592393928201 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (350877303549 : Int) * (350877303549 : Int) * (6501992861303592393928201 : Int) = (123114882145817087995401 : Int) * 2549900559101 * 2549900559101 := by decide +kernel
  have hBridge6 : (q11EdgeS005G011082P07LogY * q11EdgeS005G011082P07LogY) = N3.frac (123114882145817087995401) (6501992861303592393928201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082P07LogY ^ 2) = (q11EdgeS005G011082P07LogY * q11EdgeS005G011082P07LogY) := pow_two q11EdgeS005G011082P07LogY
  have hBridge8 : (q11EdgeS005G011082P07LogY ^ 2) = N3.frac (123114882145817087995401) (6501992861303592393928201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G011082P07LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G011082P07LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G011082P07LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G011082P07LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6501992861303592393928201 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (123114882145817087995401 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 6501992861303592393928201 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G011082P07LogY ^ 2) * q11EdgeS005G011082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G011082P07LogY ^ 2) * q11EdgeS005G011082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G011082P07LogY ^ 2) * q11EdgeS005G011082P07LogH6)) = q11EdgeS005G011082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G011082P07LogY ^ 2) 5 0 q11EdgeS005G011082P07LogH6 q11EdgeS005G011082P07LogH5 q11EdgeS005G011082P07LogH6_exact hBridge32
theorem q11EdgeS005G011082P07LogH4_exact : hsum (q11EdgeS005G011082P07LogY ^ 2) 4 2 = q11EdgeS005G011082P07LogH4 := by
  have hBridge1 : q11EdgeS005G011082P07LogY = N3.frac (350877303549) (2549900559101) := by simp only [q11EdgeS005G011082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2549900559101 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2549900559101 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6501992861303592393928201 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (350877303549 : Int) * (350877303549 : Int) * (6501992861303592393928201 : Int) = (123114882145817087995401 : Int) * 2549900559101 * 2549900559101 := by decide +kernel
  have hBridge6 : (q11EdgeS005G011082P07LogY * q11EdgeS005G011082P07LogY) = N3.frac (123114882145817087995401) (6501992861303592393928201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082P07LogY ^ 2) = (q11EdgeS005G011082P07LogY * q11EdgeS005G011082P07LogY) := pow_two q11EdgeS005G011082P07LogY
  have hBridge8 : (q11EdgeS005G011082P07LogY ^ 2) = N3.frac (123114882145817087995401) (6501992861303592393928201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G011082P07LogH4 = N3.frac (72629955413651870125168820) (643697293269055646998891899) := by simp only [q11EdgeS005G011082P07LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G011082P07LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G011082P07LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6501992861303592393928201 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (71521921474339516333210211 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (123114882145817087995401 : Int) * (1 : Int) * (71521921474339516333210211 : Int) = (123114882145817087995401 : Int) * 6501992861303592393928201 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G011082P07LogY ^ 2) * q11EdgeS005G011082P07LogH5) = N3.frac (123114882145817087995401) (71521921474339516333210211) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (71521921474339516333210211 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (643697293269055646998891899 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 71521921474339516333210211 + (123114882145817087995401 : Int) * 9) * (643697293269055646998891899 : Int) = (72629955413651870125168820 : Int) * 9 * 71521921474339516333210211 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G011082P07LogY ^ 2) * q11EdgeS005G011082P07LogH5)) = N3.frac (72629955413651870125168820) (643697293269055646998891899) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (643697293269055646998891899 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (643697293269055646998891899 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (72629955413651870125168820 : Int) * 643697293269055646998891899 = (72629955413651870125168820 : Int) * 643697293269055646998891899 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G011082P07LogY ^ 2) * q11EdgeS005G011082P07LogH5)) = q11EdgeS005G011082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G011082P07LogY ^ 2) 4 1 q11EdgeS005G011082P07LogH5 q11EdgeS005G011082P07LogH4 q11EdgeS005G011082P07LogH5_exact hBridge32
theorem q11EdgeS005G011082P07LogH3_exact : hsum (q11EdgeS005G011082P07LogY ^ 2) 3 3 = q11EdgeS005G011082P07LogH3 := by
  have hBridge1 : q11EdgeS005G011082P07LogY = N3.frac (350877303549) (2549900559101) := by simp only [q11EdgeS005G011082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2549900559101 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2549900559101 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6501992861303592393928201 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (350877303549 : Int) * (350877303549 : Int) * (6501992861303592393928201 : Int) = (123114882145817087995401 : Int) * 2549900559101 * 2549900559101 := by decide +kernel
  have hBridge6 : (q11EdgeS005G011082P07LogY * q11EdgeS005G011082P07LogY) = N3.frac (123114882145817087995401) (6501992861303592393928201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082P07LogY ^ 2) = (q11EdgeS005G011082P07LogY * q11EdgeS005G011082P07LogY) := pow_two q11EdgeS005G011082P07LogY
  have hBridge8 : (q11EdgeS005G011082P07LogY ^ 2) = N3.frac (123114882145817087995401) (6501992861303592393928201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G011082P07LogH3 = N3.frac (67427111182268232852088018153155361822164703598753) (465035022852871641247465230026768957729526974060411) := by simp only [q11EdgeS005G011082P07LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G011082P07LogH4 = N3.frac (72629955413651870125168820) (643697293269055646998891899) := by simp only [q11EdgeS005G011082P07LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6501992861303592393928201 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (643697293269055646998891899 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (465035022852871641247465230026768957729526974060411 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (123114882145817087995401 : Int) * (72629955413651870125168820 : Int) * (465035022852871641247465230026768957729526974060411 : Int) = (993536489000855531021556720759796432232278732980 : Int) * 6501992861303592393928201 * 643697293269055646998891899 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G011082P07LogY ^ 2) * q11EdgeS005G011082P07LogH4) = N3.frac (993536489000855531021556720759796432232278732980) (465035022852871641247465230026768957729526974060411) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (465035022852871641247465230026768957729526974060411 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (465035022852871641247465230026768957729526974060411 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 465035022852871641247465230026768957729526974060411 + (993536489000855531021556720759796432232278732980 : Int) * 7) * (465035022852871641247465230026768957729526974060411 : Int) = (67427111182268232852088018153155361822164703598753 : Int) * 7 * 465035022852871641247465230026768957729526974060411 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G011082P07LogY ^ 2) * q11EdgeS005G011082P07LogH4)) = N3.frac (67427111182268232852088018153155361822164703598753) (465035022852871641247465230026768957729526974060411) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (465035022852871641247465230026768957729526974060411 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (465035022852871641247465230026768957729526974060411 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (67427111182268232852088018153155361822164703598753 : Int) * 465035022852871641247465230026768957729526974060411 = (67427111182268232852088018153155361822164703598753 : Int) * 465035022852871641247465230026768957729526974060411 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G011082P07LogY ^ 2) * q11EdgeS005G011082P07LogH4)) = q11EdgeS005G011082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G011082P07LogY ^ 2) 3 2 q11EdgeS005G011082P07LogH4 q11EdgeS005G011082P07LogH3 q11EdgeS005G011082P07LogH4_exact hBridge32
theorem q11EdgeS005G011082P07LogH2_exact : hsum (q11EdgeS005G011082P07LogY ^ 2) 2 4 = q11EdgeS005G011082P07LogH2 := by
  have hBridge1 : q11EdgeS005G011082P07LogY = N3.frac (350877303549) (2549900559101) := by simp only [q11EdgeS005G011082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2549900559101 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2549900559101 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6501992861303592393928201 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (350877303549 : Int) * (350877303549 : Int) * (6501992861303592393928201 : Int) = (123114882145817087995401 : Int) * 2549900559101 * 2549900559101 := by decide +kernel
  have hBridge6 : (q11EdgeS005G011082P07LogY * q11EdgeS005G011082P07LogY) = N3.frac (123114882145817087995401) (6501992861303592393928201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082P07LogY ^ 2) = (q11EdgeS005G011082P07LogY * q11EdgeS005G011082P07LogY) := pow_two q11EdgeS005G011082P07LogY
  have hBridge8 : (q11EdgeS005G011082P07LogY ^ 2) = N3.frac (123114882145817087995401) (6501992861303592393928201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G011082P07LogH2 = N3.frac (3065160803078713655511100189083037077810958932884692020713820506000437225376) (15118271994227621802943655108574941933497279350795122094362123844516852753055) := by simp only [q11EdgeS005G011082P07LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G011082P07LogH3 = N3.frac (67427111182268232852088018153155361822164703598753) (465035022852871641247465230026768957729526974060411) := by simp only [q11EdgeS005G011082P07LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6501992861303592393928201 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (465035022852871641247465230026768957729526974060411 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3023654398845524360588731021714988386699455870159024418872424768903370550611 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (123114882145817087995401 : Int) * (67427111182268232852088018153155361822164703598753 : Int) * (3023654398845524360588731021714988386699455870159024418872424768903370550611 : Int) = (8301280846637858984473833473609738222300612545133520368279147419413334953 : Int) * 6501992861303592393928201 * 465035022852871641247465230026768957729526974060411 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G011082P07LogY ^ 2) * q11EdgeS005G011082P07LogH3) = N3.frac (8301280846637858984473833473609738222300612545133520368279147419413334953) (3023654398845524360588731021714988386699455870159024418872424768903370550611) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (3023654398845524360588731021714988386699455870159024418872424768903370550611 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (15118271994227621802943655108574941933497279350795122094362123844516852753055 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 3023654398845524360588731021714988386699455870159024418872424768903370550611 + (8301280846637858984473833473609738222300612545133520368279147419413334953 : Int) * 5) * (15118271994227621802943655108574941933497279350795122094362123844516852753055 : Int) = (3065160803078713655511100189083037077810958932884692020713820506000437225376 : Int) * 5 * 3023654398845524360588731021714988386699455870159024418872424768903370550611 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G011082P07LogY ^ 2) * q11EdgeS005G011082P07LogH3)) = N3.frac (3065160803078713655511100189083037077810958932884692020713820506000437225376) (15118271994227621802943655108574941933497279350795122094362123844516852753055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (15118271994227621802943655108574941933497279350795122094362123844516852753055 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (15118271994227621802943655108574941933497279350795122094362123844516852753055 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (3065160803078713655511100189083037077810958932884692020713820506000437225376 : Int) * 15118271994227621802943655108574941933497279350795122094362123844516852753055 = (3065160803078713655511100189083037077810958932884692020713820506000437225376 : Int) * 15118271994227621802943655108574941933497279350795122094362123844516852753055 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G011082P07LogY ^ 2) * q11EdgeS005G011082P07LogH3)) = q11EdgeS005G011082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G011082P07LogY ^ 2) 2 3 q11EdgeS005G011082P07LogH3 q11EdgeS005G011082P07LogH2 q11EdgeS005G011082P07LogH3_exact hBridge32
theorem q11EdgeS005G011082P07LogH1_exact : hsum (q11EdgeS005G011082P07LogY ^ 2) 1 5 = q11EdgeS005G011082P07LogH1 := by
  have hBridge1 : q11EdgeS005G011082P07LogY = N3.frac (350877303549) (2549900559101) := by simp only [q11EdgeS005G011082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2549900559101 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2549900559101 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6501992861303592393928201 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (350877303549 : Int) * (350877303549 : Int) * (6501992861303592393928201 : Int) = (123114882145817087995401 : Int) * 2549900559101 * 2549900559101 := by decide +kernel
  have hBridge6 : (q11EdgeS005G011082P07LogY * q11EdgeS005G011082P07LogY) = N3.frac (123114882145817087995401) (6501992861303592393928201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082P07LogY ^ 2) = (q11EdgeS005G011082P07LogY * q11EdgeS005G011082P07LogY) := pow_two q11EdgeS005G011082P07LogY
  have hBridge8 : (q11EdgeS005G011082P07LogY ^ 2) = N3.frac (123114882145817087995401) (6501992861303592393928201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G011082P07LogH1 = N3.frac (99430997314801064231390696979273885544330782161978780114766895938299639933840998115256088795718891383) (294896689745142067675598506123107491456345676475960362317632150037665208112540164733263978258560212165) := by simp only [q11EdgeS005G011082P07LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G011082P07LogH2 = N3.frac (3065160803078713655511100189083037077810958932884692020713820506000437225376) (15118271994227621802943655108574941933497279350795122094362123844516852753055) := by simp only [q11EdgeS005G011082P07LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6501992861303592393928201 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (15118271994227621802943655108574941933497279350795122094362123844516852753055 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (98298896581714022558532835374369163818781892158653454105877383345888402704180054911087992752853404055 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (123114882145817087995401 : Int) * (3065160803078713655511100189083037077810958932884692020713820506000437225376 : Int) * (98298896581714022558532835374369163818781892158653454105877383345888402704180054911087992752853404055 : Int) = (377366911029013890952620534968240575182963334441775336296504197470412409886981068056032014288495776 : Int) * 6501992861303592393928201 * 15118271994227621802943655108574941933497279350795122094362123844516852753055 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G011082P07LogY ^ 2) * q11EdgeS005G011082P07LogH2) = N3.frac (377366911029013890952620534968240575182963334441775336296504197470412409886981068056032014288495776) (98298896581714022558532835374369163818781892158653454105877383345888402704180054911087992752853404055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (98298896581714022558532835374369163818781892158653454105877383345888402704180054911087992752853404055 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (294896689745142067675598506123107491456345676475960362317632150037665208112540164733263978258560212165 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 98298896581714022558532835374369163818781892158653454105877383345888402704180054911087992752853404055 + (377366911029013890952620534968240575182963334441775336296504197470412409886981068056032014288495776 : Int) * 3) * (294896689745142067675598506123107491456345676475960362317632150037665208112540164733263978258560212165 : Int) = (99430997314801064231390696979273885544330782161978780114766895938299639933840998115256088795718891383 : Int) * 3 * 98298896581714022558532835374369163818781892158653454105877383345888402704180054911087992752853404055 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G011082P07LogY ^ 2) * q11EdgeS005G011082P07LogH2)) = N3.frac (99430997314801064231390696979273885544330782161978780114766895938299639933840998115256088795718891383) (294896689745142067675598506123107491456345676475960362317632150037665208112540164733263978258560212165) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (294896689745142067675598506123107491456345676475960362317632150037665208112540164733263978258560212165 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (294896689745142067675598506123107491456345676475960362317632150037665208112540164733263978258560212165 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (99430997314801064231390696979273885544330782161978780114766895938299639933840998115256088795718891383 : Int) * 294896689745142067675598506123107491456345676475960362317632150037665208112540164733263978258560212165 = (99430997314801064231390696979273885544330782161978780114766895938299639933840998115256088795718891383 : Int) * 294896689745142067675598506123107491456345676475960362317632150037665208112540164733263978258560212165 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G011082P07LogY ^ 2) * q11EdgeS005G011082P07LogH2)) = q11EdgeS005G011082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G011082P07LogY ^ 2) 1 4 q11EdgeS005G011082P07LogH2 q11EdgeS005G011082P07LogH1 q11EdgeS005G011082P07LogH2_exact hBridge32
theorem q11EdgeS005G011082P07LogH0_exact : hsum (q11EdgeS005G011082P07LogY ^ 2) 0 6 = q11EdgeS005G011082P07LogH0 := by
  have hBridge1 : q11EdgeS005G011082P07LogY = N3.frac (350877303549) (2549900559101) := by simp only [q11EdgeS005G011082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2549900559101 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2549900559101 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6501992861303592393928201 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (350877303549 : Int) * (350877303549 : Int) * (6501992861303592393928201 : Int) = (123114882145817087995401 : Int) * 2549900559101 * 2549900559101 := by decide +kernel
  have hBridge6 : (q11EdgeS005G011082P07LogY * q11EdgeS005G011082P07LogY) = N3.frac (123114882145817087995401) (6501992861303592393928201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082P07LogY ^ 2) = (q11EdgeS005G011082P07LogY * q11EdgeS005G011082P07LogY) := pow_two q11EdgeS005G011082P07LogY
  have hBridge8 : (q11EdgeS005G011082P07LogY ^ 2) = N3.frac (123114882145817087995401) (6501992861303592393928201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G011082P07LogH0 = N3.frac (643219202353675604606664969055605282506118461682765033635455655402238210882981708711396421449620757617063311385339916619764916) (639138723848324675152916664494481069041491882168114483180676593529599973014357911877428773873623807647090659831444636112255055) := by simp only [q11EdgeS005G011082P07LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G011082P07LogH1 = N3.frac (99430997314801064231390696979273885544330782161978780114766895938299639933840998115256088795718891383) (294896689745142067675598506123107491456345676475960362317632150037665208112540164733263978258560212165) := by simp only [q11EdgeS005G011082P07LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6501992861303592393928201 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (294896689745142067675598506123107491456345676475960362317632150037665208112540164733263978258560212165 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (639138723848324675152916664494481069041491882168114483180676593529599973014357911877428773873623807647090659831444636112255055 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (123114882145817087995401 : Int) * (99430997314801064231390696979273885544330782161978780114766895938299639933840998115256088795718891383 : Int) * (639138723848324675152916664494481069041491882168114483180676593529599973014357911877428773873623807647090659831444636112255055 : Int) = (4080478505350929453748304561124213464626579514650550454779061872638237868623796833967647575996949969972651553895280507509861 : Int) * 6501992861303592393928201 * 294896689745142067675598506123107491456345676475960362317632150037665208112540164733263978258560212165 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G011082P07LogY ^ 2) * q11EdgeS005G011082P07LogH1) = N3.frac (4080478505350929453748304561124213464626579514650550454779061872638237868623796833967647575996949969972651553895280507509861) (639138723848324675152916664494481069041491882168114483180676593529599973014357911877428773873623807647090659831444636112255055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (639138723848324675152916664494481069041491882168114483180676593529599973014357911877428773873623807647090659831444636112255055 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (639138723848324675152916664494481069041491882168114483180676593529599973014357911877428773873623807647090659831444636112255055 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 639138723848324675152916664494481069041491882168114483180676593529599973014357911877428773873623807647090659831444636112255055 + (4080478505350929453748304561124213464626579514650550454779061872638237868623796833967647575996949969972651553895280507509861 : Int) * 1) * (639138723848324675152916664494481069041491882168114483180676593529599973014357911877428773873623807647090659831444636112255055 : Int) = (643219202353675604606664969055605282506118461682765033635455655402238210882981708711396421449620757617063311385339916619764916 : Int) * 1 * 639138723848324675152916664494481069041491882168114483180676593529599973014357911877428773873623807647090659831444636112255055 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G011082P07LogY ^ 2) * q11EdgeS005G011082P07LogH1)) = N3.frac (643219202353675604606664969055605282506118461682765033635455655402238210882981708711396421449620757617063311385339916619764916) (639138723848324675152916664494481069041491882168114483180676593529599973014357911877428773873623807647090659831444636112255055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (639138723848324675152916664494481069041491882168114483180676593529599973014357911877428773873623807647090659831444636112255055 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (639138723848324675152916664494481069041491882168114483180676593529599973014357911877428773873623807647090659831444636112255055 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (643219202353675604606664969055605282506118461682765033635455655402238210882981708711396421449620757617063311385339916619764916 : Int) * 639138723848324675152916664494481069041491882168114483180676593529599973014357911877428773873623807647090659831444636112255055 = (643219202353675604606664969055605282506118461682765033635455655402238210882981708711396421449620757617063311385339916619764916 : Int) * 639138723848324675152916664494481069041491882168114483180676593529599973014357911877428773873623807647090659831444636112255055 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G011082P07LogY ^ 2) * q11EdgeS005G011082P07LogH1)) = q11EdgeS005G011082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G011082P07LogY ^ 2) 0 5 q11EdgeS005G011082P07LogH1 q11EdgeS005G011082P07LogH0 q11EdgeS005G011082P07LogH1_exact hBridge32
theorem q11EdgeS005G011082P07LogP0_exact : (q11EdgeS005G011082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G011082P07LogP0 := by
  have hBridge1 : q11EdgeS005G011082P07LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G011082P07LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G011082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G011082P07LogP1_exact : (q11EdgeS005G011082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G011082P07LogP1 := by
  have hBridge1 : q11EdgeS005G011082P07LogP1 = N3.frac (123114882145817087995401) (6501992861303592393928201) := by simp only [q11EdgeS005G011082P07LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G011082P07LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G011082P07LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G011082P07LogY = N3.frac (350877303549) (2549900559101) := by simp only [q11EdgeS005G011082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2549900559101 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2549900559101 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6501992861303592393928201 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (350877303549 : Int) * (350877303549 : Int) * (6501992861303592393928201 : Int) = (123114882145817087995401 : Int) * 2549900559101 * 2549900559101 := by decide +kernel
  have hBridge8 : (q11EdgeS005G011082P07LogY * q11EdgeS005G011082P07LogY) = N3.frac (123114882145817087995401) (6501992861303592393928201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G011082P07LogY ^ 2) = (q11EdgeS005G011082P07LogY * q11EdgeS005G011082P07LogY) := pow_two q11EdgeS005G011082P07LogY
  have hBridge10 : (q11EdgeS005G011082P07LogY ^ 2) = N3.frac (123114882145817087995401) (6501992861303592393928201) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6501992861303592393928201 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (6501992861303592393928201 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (123114882145817087995401 : Int) * (6501992861303592393928201 : Int) = (123114882145817087995401 : Int) * 1 * 6501992861303592393928201 := by decide +kernel
  have hBridge15 : (q11EdgeS005G011082P07LogP0 * (q11EdgeS005G011082P07LogY ^ 2)) = N3.frac (123114882145817087995401) (6501992861303592393928201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6501992861303592393928201 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (6501992861303592393928201 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (123114882145817087995401 : Int) * 6501992861303592393928201 = (123114882145817087995401 : Int) * 6501992861303592393928201 := by decide +kernel
  have hBridge19 : (q11EdgeS005G011082P07LogP0 * (q11EdgeS005G011082P07LogY ^ 2)) = q11EdgeS005G011082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G011082P07LogY ^ 2) 0 q11EdgeS005G011082P07LogP0 q11EdgeS005G011082P07LogP1 q11EdgeS005G011082P07LogP0_exact hBridge19
theorem q11EdgeS005G011082P07LogP2_exact : (q11EdgeS005G011082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G011082P07LogP2 := by
  have hBridge1 : q11EdgeS005G011082P07LogP2 = N3.frac (15157274205778431185537444466822518424597150801) (42275911168442876477042293638797177975411543096401) := by simp only [q11EdgeS005G011082P07LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G011082P07LogP1 = N3.frac (123114882145817087995401) (6501992861303592393928201) := by simp only [q11EdgeS005G011082P07LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G011082P07LogY = N3.frac (350877303549) (2549900559101) := by simp only [q11EdgeS005G011082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2549900559101 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2549900559101 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6501992861303592393928201 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (350877303549 : Int) * (350877303549 : Int) * (6501992861303592393928201 : Int) = (123114882145817087995401 : Int) * 2549900559101 * 2549900559101 := by decide +kernel
  have hBridge8 : (q11EdgeS005G011082P07LogY * q11EdgeS005G011082P07LogY) = N3.frac (123114882145817087995401) (6501992861303592393928201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G011082P07LogY ^ 2) = (q11EdgeS005G011082P07LogY * q11EdgeS005G011082P07LogY) := pow_two q11EdgeS005G011082P07LogY
  have hBridge10 : (q11EdgeS005G011082P07LogY ^ 2) = N3.frac (123114882145817087995401) (6501992861303592393928201) := hBridge9.trans hBridge8
  have hInt11 : (6501992861303592393928201 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6501992861303592393928201 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (42275911168442876477042293638797177975411543096401 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (123114882145817087995401 : Int) * (123114882145817087995401 : Int) * (42275911168442876477042293638797177975411543096401 : Int) = (15157274205778431185537444466822518424597150801 : Int) * 6501992861303592393928201 * 6501992861303592393928201 := by decide +kernel
  have hBridge15 : (q11EdgeS005G011082P07LogP1 * (q11EdgeS005G011082P07LogY ^ 2)) = N3.frac (15157274205778431185537444466822518424597150801) (42275911168442876477042293638797177975411543096401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (42275911168442876477042293638797177975411543096401 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (42275911168442876477042293638797177975411543096401 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (15157274205778431185537444466822518424597150801 : Int) * 42275911168442876477042293638797177975411543096401 = (15157274205778431185537444466822518424597150801 : Int) * 42275911168442876477042293638797177975411543096401 := by decide +kernel
  have hBridge19 : (q11EdgeS005G011082P07LogP1 * (q11EdgeS005G011082P07LogY ^ 2)) = q11EdgeS005G011082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G011082P07LogY ^ 2) 1 q11EdgeS005G011082P07LogP1 q11EdgeS005G011082P07LogP2 q11EdgeS005G011082P07LogP1_exact hBridge19
theorem q11EdgeS005G011082P07LogP3_exact : (q11EdgeS005G011082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G011082P07LogP3 := by
  have hBridge1 : q11EdgeS005G011082P07LogP3 = N3.frac (1866086027496244860186977886725490132878589660799507822663965191466201) (274877672622320396417157365610453489699950533650820401715674978991215504601) := by simp only [q11EdgeS005G011082P07LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G011082P07LogP2 = N3.frac (15157274205778431185537444466822518424597150801) (42275911168442876477042293638797177975411543096401) := by simp only [q11EdgeS005G011082P07LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G011082P07LogY = N3.frac (350877303549) (2549900559101) := by simp only [q11EdgeS005G011082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2549900559101 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2549900559101 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6501992861303592393928201 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (350877303549 : Int) * (350877303549 : Int) * (6501992861303592393928201 : Int) = (123114882145817087995401 : Int) * 2549900559101 * 2549900559101 := by decide +kernel
  have hBridge8 : (q11EdgeS005G011082P07LogY * q11EdgeS005G011082P07LogY) = N3.frac (123114882145817087995401) (6501992861303592393928201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G011082P07LogY ^ 2) = (q11EdgeS005G011082P07LogY * q11EdgeS005G011082P07LogY) := pow_two q11EdgeS005G011082P07LogY
  have hBridge10 : (q11EdgeS005G011082P07LogY ^ 2) = N3.frac (123114882145817087995401) (6501992861303592393928201) := hBridge9.trans hBridge8
  have hInt11 : (42275911168442876477042293638797177975411543096401 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6501992861303592393928201 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (274877672622320396417157365610453489699950533650820401715674978991215504601 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (15157274205778431185537444466822518424597150801 : Int) * (123114882145817087995401 : Int) * (274877672622320396417157365610453489699950533650820401715674978991215504601 : Int) = (1866086027496244860186977886725490132878589660799507822663965191466201 : Int) * 42275911168442876477042293638797177975411543096401 * 6501992861303592393928201 := by decide +kernel
  have hBridge15 : (q11EdgeS005G011082P07LogP2 * (q11EdgeS005G011082P07LogY ^ 2)) = N3.frac (1866086027496244860186977886725490132878589660799507822663965191466201) (274877672622320396417157365610453489699950533650820401715674978991215504601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (274877672622320396417157365610453489699950533650820401715674978991215504601 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (274877672622320396417157365610453489699950533650820401715674978991215504601 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1866086027496244860186977886725490132878589660799507822663965191466201 : Int) * 274877672622320396417157365610453489699950533650820401715674978991215504601 = (1866086027496244860186977886725490132878589660799507822663965191466201 : Int) * 274877672622320396417157365610453489699950533650820401715674978991215504601 := by decide +kernel
  have hBridge19 : (q11EdgeS005G011082P07LogP2 * (q11EdgeS005G011082P07LogY ^ 2)) = q11EdgeS005G011082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G011082P07LogY ^ 2) 2 q11EdgeS005G011082P07LogP2 q11EdgeS005G011082P07LogP3 q11EdgeS005G011082P07LogP2_exact hBridge19
theorem q11EdgeS005G011082P07LogP4_exact : (q11EdgeS005G011082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G011082P07LogP4 := by
  have hBridge1 : q11EdgeS005G011082P07LogP4 = N3.frac (229742961349156171883434507267795104952216801663789904008934348883531613379814304327134941601) (1787252665122073137427869734079439342159670766520971892834134242652516412803273725656145322779152801) := by simp only [q11EdgeS005G011082P07LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G011082P07LogP3 = N3.frac (1866086027496244860186977886725490132878589660799507822663965191466201) (274877672622320396417157365610453489699950533650820401715674978991215504601) := by simp only [q11EdgeS005G011082P07LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G011082P07LogY = N3.frac (350877303549) (2549900559101) := by simp only [q11EdgeS005G011082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2549900559101 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2549900559101 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6501992861303592393928201 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (350877303549 : Int) * (350877303549 : Int) * (6501992861303592393928201 : Int) = (123114882145817087995401 : Int) * 2549900559101 * 2549900559101 := by decide +kernel
  have hBridge8 : (q11EdgeS005G011082P07LogY * q11EdgeS005G011082P07LogY) = N3.frac (123114882145817087995401) (6501992861303592393928201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G011082P07LogY ^ 2) = (q11EdgeS005G011082P07LogY * q11EdgeS005G011082P07LogY) := pow_two q11EdgeS005G011082P07LogY
  have hBridge10 : (q11EdgeS005G011082P07LogY ^ 2) = N3.frac (123114882145817087995401) (6501992861303592393928201) := hBridge9.trans hBridge8
  have hInt11 : (274877672622320396417157365610453489699950533650820401715674978991215504601 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6501992861303592393928201 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1787252665122073137427869734079439342159670766520971892834134242652516412803273725656145322779152801 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1866086027496244860186977886725490132878589660799507822663965191466201 : Int) * (123114882145817087995401 : Int) * (1787252665122073137427869734079439342159670766520971892834134242652516412803273725656145322779152801 : Int) = (229742961349156171883434507267795104952216801663789904008934348883531613379814304327134941601 : Int) * 274877672622320396417157365610453489699950533650820401715674978991215504601 * 6501992861303592393928201 := by decide +kernel
  have hBridge15 : (q11EdgeS005G011082P07LogP3 * (q11EdgeS005G011082P07LogY ^ 2)) = N3.frac (229742961349156171883434507267795104952216801663789904008934348883531613379814304327134941601) (1787252665122073137427869734079439342159670766520971892834134242652516412803273725656145322779152801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1787252665122073137427869734079439342159670766520971892834134242652516412803273725656145322779152801 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1787252665122073137427869734079439342159670766520971892834134242652516412803273725656145322779152801 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (229742961349156171883434507267795104952216801663789904008934348883531613379814304327134941601 : Int) * 1787252665122073137427869734079439342159670766520971892834134242652516412803273725656145322779152801 = (229742961349156171883434507267795104952216801663789904008934348883531613379814304327134941601 : Int) * 1787252665122073137427869734079439342159670766520971892834134242652516412803273725656145322779152801 := by decide +kernel
  have hBridge19 : (q11EdgeS005G011082P07LogP3 * (q11EdgeS005G011082P07LogY ^ 2)) = q11EdgeS005G011082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G011082P07LogY ^ 2) 3 q11EdgeS005G011082P07LogP3 q11EdgeS005G011082P07LogP4 q11EdgeS005G011082P07LogP3_exact hBridge19
theorem q11EdgeS005G011082P07LogP5_exact : (q11EdgeS005G011082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G011082P07LogP5 := by
  have hBridge1 : q11EdgeS005G011082P07LogP5 = N3.frac (28284777610332372512374673479027862800382590261116941180463433084073389293361001207618305681078856663707384291577001) (11620704069969539548234848445354201255299852403056626966921392609629090418442871125044159524974978320856193815117175202041001) := by simp only [q11EdgeS005G011082P07LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G011082P07LogP4 = N3.frac (229742961349156171883434507267795104952216801663789904008934348883531613379814304327134941601) (1787252665122073137427869734079439342159670766520971892834134242652516412803273725656145322779152801) := by simp only [q11EdgeS005G011082P07LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G011082P07LogY = N3.frac (350877303549) (2549900559101) := by simp only [q11EdgeS005G011082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2549900559101 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2549900559101 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6501992861303592393928201 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (350877303549 : Int) * (350877303549 : Int) * (6501992861303592393928201 : Int) = (123114882145817087995401 : Int) * 2549900559101 * 2549900559101 := by decide +kernel
  have hBridge8 : (q11EdgeS005G011082P07LogY * q11EdgeS005G011082P07LogY) = N3.frac (123114882145817087995401) (6501992861303592393928201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G011082P07LogY ^ 2) = (q11EdgeS005G011082P07LogY * q11EdgeS005G011082P07LogY) := pow_two q11EdgeS005G011082P07LogY
  have hBridge10 : (q11EdgeS005G011082P07LogY ^ 2) = N3.frac (123114882145817087995401) (6501992861303592393928201) := hBridge9.trans hBridge8
  have hInt11 : (1787252665122073137427869734079439342159670766520971892834134242652516412803273725656145322779152801 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6501992861303592393928201 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (11620704069969539548234848445354201255299852403056626966921392609629090418442871125044159524974978320856193815117175202041001 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (229742961349156171883434507267795104952216801663789904008934348883531613379814304327134941601 : Int) * (123114882145817087995401 : Int) * (11620704069969539548234848445354201255299852403056626966921392609629090418442871125044159524974978320856193815117175202041001 : Int) = (28284777610332372512374673479027862800382590261116941180463433084073389293361001207618305681078856663707384291577001 : Int) * 1787252665122073137427869734079439342159670766520971892834134242652516412803273725656145322779152801 * 6501992861303592393928201 := by decide +kernel
  have hBridge15 : (q11EdgeS005G011082P07LogP4 * (q11EdgeS005G011082P07LogY ^ 2)) = N3.frac (28284777610332372512374673479027862800382590261116941180463433084073389293361001207618305681078856663707384291577001) (11620704069969539548234848445354201255299852403056626966921392609629090418442871125044159524974978320856193815117175202041001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11620704069969539548234848445354201255299852403056626966921392609629090418442871125044159524974978320856193815117175202041001 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (11620704069969539548234848445354201255299852403056626966921392609629090418442871125044159524974978320856193815117175202041001 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (28284777610332372512374673479027862800382590261116941180463433084073389293361001207618305681078856663707384291577001 : Int) * 11620704069969539548234848445354201255299852403056626966921392609629090418442871125044159524974978320856193815117175202041001 = (28284777610332372512374673479027862800382590261116941180463433084073389293361001207618305681078856663707384291577001 : Int) * 11620704069969539548234848445354201255299852403056626966921392609629090418442871125044159524974978320856193815117175202041001 := by decide +kernel
  have hBridge19 : (q11EdgeS005G011082P07LogP4 * (q11EdgeS005G011082P07LogY ^ 2)) = q11EdgeS005G011082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G011082P07LogY ^ 2) 4 q11EdgeS005G011082P07LogP4 q11EdgeS005G011082P07LogP5 q11EdgeS005G011082P07LogP4_exact hBridge19
theorem q11EdgeS005G011082P07LogP6_exact : (q11EdgeS005G011082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G011082P07LogP6 := by
  have hBridge1 : q11EdgeS005G011082P07LogP6 = N3.frac (3482277062016715928377235044814845073859553055937026858387968727252174892505692523372410616465170576202187288830080471727192953236125372401) (75557734906263547997813390830116518322045424992554184200624318091752067391212264735578937475264310287834750442317380583757083881667324117415052169201) := by simp only [q11EdgeS005G011082P07LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G011082P07LogP5 = N3.frac (28284777610332372512374673479027862800382590261116941180463433084073389293361001207618305681078856663707384291577001) (11620704069969539548234848445354201255299852403056626966921392609629090418442871125044159524974978320856193815117175202041001) := by simp only [q11EdgeS005G011082P07LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G011082P07LogY = N3.frac (350877303549) (2549900559101) := by simp only [q11EdgeS005G011082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2549900559101 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2549900559101 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6501992861303592393928201 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (350877303549 : Int) * (350877303549 : Int) * (6501992861303592393928201 : Int) = (123114882145817087995401 : Int) * 2549900559101 * 2549900559101 := by decide +kernel
  have hBridge8 : (q11EdgeS005G011082P07LogY * q11EdgeS005G011082P07LogY) = N3.frac (123114882145817087995401) (6501992861303592393928201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G011082P07LogY ^ 2) = (q11EdgeS005G011082P07LogY * q11EdgeS005G011082P07LogY) := pow_two q11EdgeS005G011082P07LogY
  have hBridge10 : (q11EdgeS005G011082P07LogY ^ 2) = N3.frac (123114882145817087995401) (6501992861303592393928201) := hBridge9.trans hBridge8
  have hInt11 : (11620704069969539548234848445354201255299852403056626966921392609629090418442871125044159524974978320856193815117175202041001 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6501992861303592393928201 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (75557734906263547997813390830116518322045424992554184200624318091752067391212264735578937475264310287834750442317380583757083881667324117415052169201 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (28284777610332372512374673479027862800382590261116941180463433084073389293361001207618305681078856663707384291577001 : Int) * (123114882145817087995401 : Int) * (75557734906263547997813390830116518322045424992554184200624318091752067391212264735578937475264310287834750442317380583757083881667324117415052169201 : Int) = (3482277062016715928377235044814845073859553055937026858387968727252174892505692523372410616465170576202187288830080471727192953236125372401 : Int) * 11620704069969539548234848445354201255299852403056626966921392609629090418442871125044159524974978320856193815117175202041001 * 6501992861303592393928201 := by decide +kernel
  have hBridge15 : (q11EdgeS005G011082P07LogP5 * (q11EdgeS005G011082P07LogY ^ 2)) = N3.frac (3482277062016715928377235044814845073859553055937026858387968727252174892505692523372410616465170576202187288830080471727192953236125372401) (75557734906263547997813390830116518322045424992554184200624318091752067391212264735578937475264310287834750442317380583757083881667324117415052169201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (75557734906263547997813390830116518322045424992554184200624318091752067391212264735578937475264310287834750442317380583757083881667324117415052169201 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (75557734906263547997813390830116518322045424992554184200624318091752067391212264735578937475264310287834750442317380583757083881667324117415052169201 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3482277062016715928377235044814845073859553055937026858387968727252174892505692523372410616465170576202187288830080471727192953236125372401 : Int) * 75557734906263547997813390830116518322045424992554184200624318091752067391212264735578937475264310287834750442317380583757083881667324117415052169201 = (3482277062016715928377235044814845073859553055937026858387968727252174892505692523372410616465170576202187288830080471727192953236125372401 : Int) * 75557734906263547997813390830116518322045424992554184200624318091752067391212264735578937475264310287834750442317380583757083881667324117415052169201 := by decide +kernel
  have hBridge19 : (q11EdgeS005G011082P07LogP5 * (q11EdgeS005G011082P07LogY ^ 2)) = q11EdgeS005G011082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G011082P07LogY ^ 2) 5 q11EdgeS005G011082P07LogP5 q11EdgeS005G011082P07LogP6 q11EdgeS005G011082P07LogP5_exact hBridge19
def q11EdgeS005G011082P07LogPositive : QI := ⟨((304526944403 : Rat) / 1099511627776), ((152263472217 : Rat) / 549755813888)⟩
theorem q11EdgeS005G011082P07LogPositive_exact : logPos q11EdgeS005G011082P07LogArgument q11EdgeS005G011082P07LogK = q11EdgeS005G011082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G011082P07LogArgument q11EdgeS005G011082P07LogK q11EdgeS005G011082P07LogDown q11EdgeS005G011082P07LogUp q11EdgeS005G011082P07LogY q11EdgeS005G011082P07LogH0 q11EdgeS005G011082P07LogP6 q11EdgeS005G011082P07LogPositive
    q11EdgeS005G011082P07LogDown_exact q11EdgeS005G011082P07LogUp_exact q11EdgeS005G011082P07LogY_exact q11EdgeS005G011082P07LogH0_exact q11EdgeS005G011082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G011082P07LogDown = N3.frac (1450388931325) (1099511627776) := by simp only [q11EdgeS005G011082P07LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G011082P07LogUp = N3.frac (725194465663) (549755813888) := by simp only [q11EdgeS005G011082P07LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G011082P07LogY = N3.frac (350877303549) (2549900559101) := by simp only [q11EdgeS005G011082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G011082P07LogH0 = N3.frac (643219202353675604606664969055605282506118461682765033635455655402238210882981708711396421449620757617063311385339916619764916) (639138723848324675152916664494481069041491882168114483180676593529599973014357911877428773873623807647090659831444636112255055) := by simp only [q11EdgeS005G011082P07LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G011082P07LogP6 = N3.frac (3482277062016715928377235044814845073859553055937026858387968727252174892505692523372410616465170576202187288830080471727192953236125372401) (75557734906263547997813390830116518322045424992554184200624318091752067391212264735578937475264310287834750442317380583757083881667324117415052169201) := by simp only [q11EdgeS005G011082P07LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (1450388931325 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G011082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (2549900559101 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 2549900559101 ≤ (350877303549 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G011082P07LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2549900559101 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (639138723848324675152916664494481069041491882168114483180676593529599973014357911877428773873623807647090659831444636112255055 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1629740189283942731494596405465337313477760332507627932737382906640591090182185751796778519082658248636260952800235680043166659742413505555 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (350877303549 : Int) * (643219202353675604606664969055605282506118461682765033635455655402238210882981708711396421449620757617063311385339916619764916 : Int) * (1629740189283942731494596405465337313477760332507627932737382906640591090182185751796778519082658248636260952800235680043166659742413505555 : Int) = (225691019312796290373448887095868306569827226929616472048550969009499878413994648325743339804650917181333677410905021632339604444352486884 : Int) * 2549900559101 * 639138723848324675152916664494481069041491882168114483180676593529599973014357911877428773873623807647090659831444636112255055 := by decide +kernel
  have hBridge21 : (q11EdgeS005G011082P07LogY * q11EdgeS005G011082P07LogH0) = N3.frac (225691019312796290373448887095868306569827226929616472048550969009499878413994648325743339804650917181333677410905021632339604444352486884) (1629740189283942731494596405465337313477760332507627932737382906640591090182185751796778519082658248636260952800235680043166659742413505555) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1629740189283942731494596405465337313477760332507627932737382906640591090182185751796778519082658248636260952800235680043166659742413505555 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1629740189283942731494596405465337313477760332507627932737382906640591090182185751796778519082658248636260952800235680043166659742413505555 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (225691019312796290373448887095868306569827226929616472048550969009499878413994648325743339804650917181333677410905021632339604444352486884 : Int) * (1629740189283942731494596405465337313477760332507627932737382906640591090182185751796778519082658248636260952800235680043166659742413505555 : Int) = (451382038625592580746897774191736613139654453859232944097101938018999756827989296651486679609301834362667354821810043264679208888704973768 : Int) * 1 * 1629740189283942731494596405465337313477760332507627932737382906640591090182185751796778519082658248636260952800235680043166659742413505555 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G011082P07LogY * q11EdgeS005G011082P07LogH0)) = N3.frac (451382038625592580746897774191736613139654453859232944097101938018999756827989296651486679609301834362667354821810043264679208888704973768) (1629740189283942731494596405465337313477760332507627932737382906640591090182185751796778519082658248636260952800235680043166659742413505555) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2549900559101 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (75557734906263547997813390830116518322045424992554184200624318091752067391212264735578937475264310287834750442317380583757083881667324117415052169201 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (192664710481886564866480314403178736578359139562433073055208889455415466057524784343421158595095986160700976391561895800611989949032865091079222897118712752448301 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (350877303549 : Int) * (3482277062016715928377235044814845073859553055937026858387968727252174892505692523372410616465170576202187288830080471727192953236125372401 : Int) * (192664710481886564866480314403178736578359139562433073055208889455415466057524784343421158595095986160700976391561895800611989949032865091079222897118712752448301 : Int) = (1221851985730959132913322443800819013482025722601486749619161139921580558428156320733801097045319873652158104940581482760319394170325724164566343951149 : Int) * 2549900559101 * 75557734906263547997813390830116518322045424992554184200624318091752067391212264735578937475264310287834750442317380583757083881667324117415052169201 := by decide +kernel
  have hBridge31 : (q11EdgeS005G011082P07LogY * q11EdgeS005G011082P07LogP6) = N3.frac (1221851985730959132913322443800819013482025722601486749619161139921580558428156320733801097045319873652158104940581482760319394170325724164566343951149) (192664710481886564866480314403178736578359139562433073055208889455415466057524784343421158595095986160700976391561895800611989949032865091079222897118712752448301) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2549900559101 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2549900559101 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (6501992861303592393928201 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (350877303549 : Int) * (350877303549 : Int) * (6501992861303592393928201 : Int) = (123114882145817087995401 : Int) * 2549900559101 * 2549900559101 := by decide +kernel
  have hBridge36 : (q11EdgeS005G011082P07LogY * q11EdgeS005G011082P07LogY) = N3.frac (123114882145817087995401) (6501992861303592393928201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G011082P07LogY ^ 2) = (q11EdgeS005G011082P07LogY * q11EdgeS005G011082P07LogY) := pow_two q11EdgeS005G011082P07LogY
  have hBridge38 : (q11EdgeS005G011082P07LogY ^ 2) = N3.frac (123114882145817087995401) (6501992861303592393928201) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (6501992861303592393928201 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (6501992861303592393928201 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 6501992861303592393928201 - (123114882145817087995401 : Int) * 1) * (6501992861303592393928201 : Int) = (6378877979157775305932800 : Int) * 1 * 6501992861303592393928201 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G011082P07LogY ^ 2)) = N3.frac (6378877979157775305932800) (6501992861303592393928201) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (192664710481886564866480314403178736578359139562433073055208889455415466057524784343421158595095986160700976391561895800611989949032865091079222897118712752448301 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (6501992861303592393928201 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (189016614639486669548786258417155459462048401451864119324620586606144632388385170003130007454453343293641845467357041557327228736738549057235273560505138859212800 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (6378877979157775305932800 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (1221851985730959132913322443800819013482025722601486749619161139921580558428156320733801097045319873652158104940581482760319394170325724164566343951149 : Int) * 6501992861303592393928201 * (189016614639486669548786258417155459462048401451864119324620586606144632388385170003130007454453343293641845467357041557327228736738549057235273560505138859212800 : Int) = (1221851985730959132913322443800819013482025722601486749619161139921580558428156320733801097045319873652158104940581482760319394170325724164566343951149 : Int) * 192664710481886564866480314403178736578359139562433073055208889455415466057524784343421158595095986160700976391561895800611989949032865091079222897118712752448301 * (6378877979157775305932800 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G011082P07LogY * q11EdgeS005G011082P07LogP6) / ((1 : Rat) - (q11EdgeS005G011082P07LogY ^ 2))) = N3.frac (1221851985730959132913322443800819013482025722601486749619161139921580558428156320733801097045319873652158104940581482760319394170325724164566343951149) (189016614639486669548786258417155459462048401451864119324620586606144632388385170003130007454453343293641845467357041557327228736738549057235273560505138859212800) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (189016614639486669548786258417155459462048401451864119324620586606144632388385170003130007454453343293641845467357041557327228736738549057235273560505138859212800 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (94508307319743334774393129208577729731024200725932059662310293303072316194192585001565003727226671646820922733678520778663614368369274528617636780252569429606400 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (1221851985730959132913322443800819013482025722601486749619161139921580558428156320733801097045319873652158104940581482760319394170325724164566343951149 : Int) * (94508307319743334774393129208577729731024200725932059662310293303072316194192585001565003727226671646820922733678520778663614368369274528617636780252569429606400 : Int) = (1221851985730959132913322443800819013482025722601486749619161139921580558428156320733801097045319873652158104940581482760319394170325724164566343951149 : Int) * 1 * 189016614639486669548786258417155459462048401451864119324620586606144632388385170003130007454453343293641845467357041557327228736738549057235273560505138859212800 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G011082P07LogY * q11EdgeS005G011082P07LogP6) / ((1 : Rat) - (q11EdgeS005G011082P07LogY ^ 2)))) = N3.frac (1221851985730959132913322443800819013482025722601486749619161139921580558428156320733801097045319873652158104940581482760319394170325724164566343951149) (94508307319743334774393129208577729731024200725932059662310293303072316194192585001565003727226671646820922733678520778663614368369274528617636780252569429606400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS005G011082P07LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS005G011082P07LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS005G011082P07LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G011082P07LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((725194465663 : Int) * 1099511627776 - (1450388931325 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge70 : (q11EdgeS005G011082P07LogUp - q11EdgeS005G011082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1450388931325 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1450388931325 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 1099511627776 * (1450388931325 : Int) = (1 : Int) * 1099511627776 * (1450388931325 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G011082P07LogUp - q11EdgeS005G011082P07LogDown) / q11EdgeS005G011082P07LogDown) = N3.frac (1) (1450388931325) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (1629740189283942731494596405465337313477760332507627932737382906640591090182185751796778519082658248636260952800235680043166659742413505555 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (94508307319743334774393129208577729731024200725932059662310293303072316194192585001565003727226671646820922733678520778663614368369274528617636780252569429606400 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (1039591380517176682518324421294355027041266207985252656285413226333795478136118435017215040999493388115030150070463728565299758052062019814794004582778263725670400 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((451382038625592580746897774191736613139654453859232944097101938018999756827989296651486679609301834362667354821810043264679208888704973768 : Int) * 94508307319743334774393129208577729731024200725932059662310293303072316194192585001565003727226671646820922733678520778663614368369274528617636780252569429606400 - (1221851985730959132913322443800819013482025722601486749619161139921580558428156320733801097045319873652158104940581482760319394170325724164566343951149 : Int) * 1629740189283942731494596405465337313477760332507627932737382906640591090182185751796778519082658248636260952800235680043166659742413505555) * (1039591380517176682518324421294355027041266207985252656285413226333795478136118435017215040999493388115030150070463728565299758052062019814794004582778263725670400 : Int) = (287931094624173315995848389559834941995412237229273766523509662707037340518585742404335443987595787960064075576647223597268591978159845190459892955654490093616401 : Int) * 1629740189283942731494596405465337313477760332507627932737382906640591090182185751796778519082658248636260952800235680043166659742413505555 * 94508307319743334774393129208577729731024200725932059662310293303072316194192585001565003727226671646820922733678520778663614368369274528617636780252569429606400 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G011082P07LogY * q11EdgeS005G011082P07LogH0)) - ((2 : Rat) * ((q11EdgeS005G011082P07LogY * q11EdgeS005G011082P07LogP6) / ((1 : Rat) - (q11EdgeS005G011082P07LogY ^ 2))))) = N3.frac (287931094624173315995848389559834941995412237229273766523509662707037340518585742404335443987595787960064075576647223597268591978159845190459892955654490093616401) (1039591380517176682518324421294355027041266207985252656285413226333795478136118435017215040999493388115030150070463728565299758052062019814794004582778263725670400) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G011082P07LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (1039591380517176682518324421294355027041266207985252656285413226333795478136118435017215040999493388115030150070463728565299758052062019814794004582778263725670400 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1039591380517176682518324421294355027041266207985252656285413226333795478136118435017215040999493388115030150070463728565299758052062019814794004582778263725670400 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((287931094624173315995848389559834941995412237229273766523509662707037340518585742404335443987595787960064075576647223597268591978159845190459892955654490093616401 : Int) * 1 + (0 : Int) * 1039591380517176682518324421294355027041266207985252656285413226333795478136118435017215040999493388115030150070463728565299758052062019814794004582778263725670400) * (1039591380517176682518324421294355027041266207985252656285413226333795478136118435017215040999493388115030150070463728565299758052062019814794004582778263725670400 : Int) = (287931094624173315995848389559834941995412237229273766523509662707037340518585742404335443987595787960064075576647223597268591978159845190459892955654490093616401 : Int) * 1039591380517176682518324421294355027041266207985252656285413226333795478136118435017215040999493388115030150070463728565299758052062019814794004582778263725670400 * 1 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G011082P07LogY * q11EdgeS005G011082P07LogH0)) - ((2 : Rat) * ((q11EdgeS005G011082P07LogY * q11EdgeS005G011082P07LogP6) / ((1 : Rat) - (q11EdgeS005G011082P07LogY ^ 2))))) + ((q11EdgeS005G011082P07LogK : Rat) * L2.lo)) = N3.frac (287931094624173315995848389559834941995412237229273766523509662707037340518585742404335443987595787960064075576647223597268591978159845190459892955654490093616401) (1039591380517176682518324421294355027041266207985252656285413226333795478136118435017215040999493388115030150070463728565299758052062019814794004582778263725670400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (1629740189283942731494596405465337313477760332507627932737382906640591090182185751796778519082658248636260952800235680043166659742413505555 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (94508307319743334774393129208577729731024200725932059662310293303072316194192585001565003727226671646820922733678520778663614368369274528617636780252569429606400 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (1039591380517176682518324421294355027041266207985252656285413226333795478136118435017215040999493388115030150070463728565299758052062019814794004582778263725670400 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((451382038625592580746897774191736613139654453859232944097101938018999756827989296651486679609301834362667354821810043264679208888704973768 : Int) * 94508307319743334774393129208577729731024200725932059662310293303072316194192585001565003727226671646820922733678520778663614368369274528617636780252569429606400 + (1221851985730959132913322443800819013482025722601486749619161139921580558428156320733801097045319873652158104940581482760319394170325724164566343951149 : Int) * 1629740189283942731494596405465337313477760332507627932737382906640591090182185751796778519082658248636260952800235680043166659742413505555) * (1039591380517176682518324421294355027041266207985252656285413226333795478136118435017215040999493388115030150070463728565299758052062019814794004582778263725670400 : Int) = (287931094651054059681929490483928035759030255525878332420742371198658885596860514689754883043739412095061112796994701905961384598886871862207058887274949660541679 : Int) * 1629740189283942731494596405465337313477760332507627932737382906640591090182185751796778519082658248636260952800235680043166659742413505555 * 94508307319743334774393129208577729731024200725932059662310293303072316194192585001565003727226671646820922733678520778663614368369274528617636780252569429606400 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G011082P07LogY * q11EdgeS005G011082P07LogH0)) + ((2 : Rat) * ((q11EdgeS005G011082P07LogY * q11EdgeS005G011082P07LogP6) / ((1 : Rat) - (q11EdgeS005G011082P07LogY ^ 2))))) = N3.frac (287931094651054059681929490483928035759030255525878332420742371198658885596860514689754883043739412095061112796994701905961384598886871862207058887274949660541679) (1039591380517176682518324421294355027041266207985252656285413226333795478136118435017215040999493388115030150070463728565299758052062019814794004582778263725670400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (1039591380517176682518324421294355027041266207985252656285413226333795478136118435017215040999493388115030150070463728565299758052062019814794004582778263725670400 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1450388931325 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (1039591380517176682518324421294355027041266207985252656285413226333795478136118435017215040999493388115030150070463728565299758052062019814794004582778263725670400 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((287931094651054059681929490483928035759030255525878332420742371198658885596860514689754883043739412095061112796994701905961384598886871862207058887274949660541679 : Int) * 1450388931325 + (1 : Int) * 1039591380517176682518324421294355027041266207985252656285413226333795478136118435017215040999493388115030150070463728565299758052062019814794004582778263725670400) * (1039591380517176682518324421294355027041266207985252656285413226333795478136118435017215040999493388115030150070463728565299758052062019814794004582778263725670400 : Int) = (287931094651770826997278112173753950717078796138793069639450477197163143884543152509499290031081680201568922496695169350902062934055150459006672408218815447859951 : Int) * 1039591380517176682518324421294355027041266207985252656285413226333795478136118435017215040999493388115030150070463728565299758052062019814794004582778263725670400 * 1450388931325 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G011082P07LogY * q11EdgeS005G011082P07LogH0)) + ((2 : Rat) * ((q11EdgeS005G011082P07LogY * q11EdgeS005G011082P07LogP6) / ((1 : Rat) - (q11EdgeS005G011082P07LogY ^ 2))))) + ((q11EdgeS005G011082P07LogUp - q11EdgeS005G011082P07LogDown) / q11EdgeS005G011082P07LogDown)) = N3.frac (287931094651770826997278112173753950717078796138793069639450477197163143884543152509499290031081680201568922496695169350902062934055150459006672408218815447859951) (1039591380517176682518324421294355027041266207985252656285413226333795478136118435017215040999493388115030150070463728565299758052062019814794004582778263725670400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G011082P07LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (1039591380517176682518324421294355027041266207985252656285413226333795478136118435017215040999493388115030150070463728565299758052062019814794004582778263725670400 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1039591380517176682518324421294355027041266207985252656285413226333795478136118435017215040999493388115030150070463728565299758052062019814794004582778263725670400 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((287931094651770826997278112173753950717078796138793069639450477197163143884543152509499290031081680201568922496695169350902062934055150459006672408218815447859951 : Int) * 1 + (0 : Int) * 1039591380517176682518324421294355027041266207985252656285413226333795478136118435017215040999493388115030150070463728565299758052062019814794004582778263725670400) * (1039591380517176682518324421294355027041266207985252656285413226333795478136118435017215040999493388115030150070463728565299758052062019814794004582778263725670400 : Int) = (287931094651770826997278112173753950717078796138793069639450477197163143884543152509499290031081680201568922496695169350902062934055150459006672408218815447859951 : Int) * 1039591380517176682518324421294355027041266207985252656285413226333795478136118435017215040999493388115030150070463728565299758052062019814794004582778263725670400 * 1 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G011082P07LogY * q11EdgeS005G011082P07LogH0)) + ((2 : Rat) * ((q11EdgeS005G011082P07LogY * q11EdgeS005G011082P07LogP6) / ((1 : Rat) - (q11EdgeS005G011082P07LogY ^ 2))))) + ((q11EdgeS005G011082P07LogUp - q11EdgeS005G011082P07LogDown) / q11EdgeS005G011082P07LogDown)) + ((q11EdgeS005G011082P07LogK : Rat) * L2.hi)) = N3.frac (287931094651770826997278112173753950717078796138793069639450477197163143884543152509499290031081680201568922496695169350902062934055150459006672408218815447859951) (1039591380517176682518324421294355027041266207985252656285413226333795478136118435017215040999493388115030150070463728565299758052062019814794004582778263725670400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (1039591380517176682518324421294355027041266207985252656285413226333795478136118435017215040999493388115030150070463728565299758052062019814794004582778263725670400 : Nat) := by decide +kernel
  have hInt113 : (304526944403 : Int) * 1039591380517176682518324421294355027041266207985252656285413226333795478136118435017215040999493388115030150070463728565299758052062019814794004582778263725670400 ≤ (287931094624173315995848389559834941995412237229273766523509662707037340518585742404335443987595787960064075576647223597268591978159845190459892955654490093616401 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (287931094624173315995848389559834941995412237229273766523509662707037340518585742404335443987595787960064075576647223597268591978159845190459892955654490093616401 : Int) * 1099511627776 < ((304526944403 : Int)+1) * 1039591380517176682518324421294355027041266207985252656285413226333795478136118435017215040999493388115030150070463728565299758052062019814794004582778263725670400 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G011082P07LogY * q11EdgeS005G011082P07LogH0)) - ((2 : Rat) * ((q11EdgeS005G011082P07LogY * q11EdgeS005G011082P07LogP6) / ((1 : Rat) - (q11EdgeS005G011082P07LogY ^ 2))))) + ((q11EdgeS005G011082P07LogK : Rat) * L2.lo))) = N3.frac (304526944403) 1099511627776 := root129_rdn_cert (304526944403 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (1039591380517176682518324421294355027041266207985252656285413226333795478136118435017215040999493388115030150070463728565299758052062019814794004582778263725670400 : Nat) := by decide +kernel
  have hInt117 : ((304526944434 : Int)-1) * 1039591380517176682518324421294355027041266207985252656285413226333795478136118435017215040999493388115030150070463728565299758052062019814794004582778263725670400 < (287931094651770826997278112173753950717078796138793069639450477197163143884543152509499290031081680201568922496695169350902062934055150459006672408218815447859951 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (287931094651770826997278112173753950717078796138793069639450477197163143884543152509499290031081680201568922496695169350902062934055150459006672408218815447859951 : Int) * 1099511627776 ≤ (304526944434 : Int) * 1039591380517176682518324421294355027041266207985252656285413226333795478136118435017215040999493388115030150070463728565299758052062019814794004582778263725670400 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G011082P07LogY * q11EdgeS005G011082P07LogH0)) + ((2 : Rat) * ((q11EdgeS005G011082P07LogY * q11EdgeS005G011082P07LogP6) / ((1 : Rat) - (q11EdgeS005G011082P07LogY ^ 2))))) + ((q11EdgeS005G011082P07LogUp - q11EdgeS005G011082P07LogDown) / q11EdgeS005G011082P07LogDown)) + ((q11EdgeS005G011082P07LogK : Rat) * L2.hi))) = N3.frac (304526944434) 1099511627776 := root129_rup_cert (304526944434 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G011082P07LogPositive.lo = N3.frac (304526944403) (1099511627776) := by simp only [q11EdgeS005G011082P07LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G011082P07LogPositive.hi = N3.frac (152263472217) (549755813888) := by simp only [q11EdgeS005G011082P07LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (304526944403 : Int) * 1099511627776 = (304526944403 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G011082P07LogY * q11EdgeS005G011082P07LogH0)) - ((2 : Rat) * ((q11EdgeS005G011082P07LogY * q11EdgeS005G011082P07LogP6) / ((1 : Rat) - (q11EdgeS005G011082P07LogY ^ 2))))) + ((q11EdgeS005G011082P07LogK : Rat) * L2.lo))) = q11EdgeS005G011082P07LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (304526944434 : Int) * 549755813888 = (152263472217 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G011082P07LogY * q11EdgeS005G011082P07LogH0)) + ((2 : Rat) * ((q11EdgeS005G011082P07LogY * q11EdgeS005G011082P07LogP6) / ((1 : Rat) - (q11EdgeS005G011082P07LogY ^ 2))))) + ((q11EdgeS005G011082P07LogUp - q11EdgeS005G011082P07LogDown) / q11EdgeS005G011082P07LogDown)) + ((q11EdgeS005G011082P07LogK : Rat) * L2.hi))) = q11EdgeS005G011082P07LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G011082P07LogValue : QI := ⟨((304526944403 : Rat) / 1099511627776), ((152263472217 : Rat) / 549755813888)⟩
theorem q11EdgeS005G011082P07LogValue_exact : logI q11EdgeS005G011082P07LogArgument = q11EdgeS005G011082P07LogValue := by
  refine q11LogI082_exact q11EdgeS005G011082P07LogArgument q11EdgeS005G011082P07LogK q11EdgeS005G011082P07LogPositive q11EdgeS005G011082P07LogValue q11EdgeS005G011082P07LogK_exact q11EdgeS005G011082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G011082P07LogArgument = N3.frac (11714283202489770917099998092765691384409) (8880370164180547478371770748827656640625) := by simp only [q11EdgeS005G011082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (8880370164180547478371770748827656640625 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 8880370164180547478371770748827656640625 < (11714283202489770917099998092765691384409 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G011082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G011082P07LogPositive.lo = N3.frac (304526944403) (1099511627776) := by simp only [q11EdgeS005G011082P07LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G011082P07LogPositive.hi = N3.frac (152263472217) (549755813888) := by simp only [q11EdgeS005G011082P07LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G011082P07LogValue.lo = N3.frac (304526944403) (1099511627776) := by simp only [q11EdgeS005G011082P07LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G011082P07LogValue.hi = N3.frac (152263472217) (549755813888) := by simp only [q11EdgeS005G011082P07LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (304526944403 : Int) * 1099511627776 = (304526944403 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G011082P07LogPositive.lo = q11EdgeS005G011082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (152263472217 : Int) * 549755813888 = (152263472217 : Int) * 549755813888 := by decide +kernel
  have hBridge20 : q11EdgeS005G011082P07LogPositive.hi = q11EdgeS005G011082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G011082P07AtanMagnitude : Rat := ((20302197503604562597 : Rat) / 106311353951562500000)
def q11EdgeS005G011082P07AtanReduced : Rat := ((20302197503604562597 : Rat) / 106311353951562500000)
def q11EdgeS005G011082P07AtanRatio : Rat := ((-25102563937144249612 : Rat) / 445547613309854562597)
def q11EdgeS005G011082P07AtanDown : Rat := ((-7743437545 : Rat) / 137438953472)
def q11EdgeS005G011082P07AtanUp : Rat := ((-61947500359 : Rat) / 1099511627776)
def q11EdgeS005G011082P07AtanIndex : Nat := 1
theorem q11EdgeS005G011082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G011082P07AtanArgument = q11EdgeS005G011082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS005G011082P07AtanArgument = N3.frac (-20302197503604562597) (106311353951562500000) := by simp only [q11EdgeS005G011082P07AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (106311353951562500000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-20302197503604562597 : Int) * 1 < (0 : Int) * 106311353951562500000 := by decide +kernel
  have hBridge6 : q11EdgeS005G011082P07AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G011082P07AtanArgument) = N3.frac (20302197503604562597) (106311353951562500000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-20302197503604562597) (106311353951562500000))
  have hBridge8 : q11EdgeS005G011082P07AtanMagnitude = N3.frac (20302197503604562597) (106311353951562500000) := by simp only [q11EdgeS005G011082P07AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (106311353951562500000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (106311353951562500000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (20302197503604562597 : Int) * 106311353951562500000 = (20302197503604562597 : Int) * 106311353951562500000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G011082P07AtanArgument) = q11EdgeS005G011082P07AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G011082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS005G011082P07AtanMagnitude = q11EdgeS005G011082P07AtanReduced := by
  have hBridge1 : q11EdgeS005G011082P07AtanMagnitude = N3.frac (20302197503604562597) (106311353951562500000) := by simp only [q11EdgeS005G011082P07AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (106311353951562500000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (20302197503604562597 : Int) * 1 ≤ (1 : Int) * 106311353951562500000 := by decide +kernel
  have hBridge6 : q11EdgeS005G011082P07AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G011082P07AtanReduced = N3.frac (20302197503604562597) (106311353951562500000) := by simp only [q11EdgeS005G011082P07AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (106311353951562500000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (106311353951562500000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (20302197503604562597 : Int) * 106311353951562500000 = (20302197503604562597 : Int) * 106311353951562500000 := by decide +kernel
  have hBridge11 : q11EdgeS005G011082P07AtanMagnitude = q11EdgeS005G011082P07AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G011082P07AtanIndex_exact : atIdx q11EdgeS005G011082P07AtanReduced = q11EdgeS005G011082P07AtanIndex := by
  have hBridge1 : q11EdgeS005G011082P07AtanReduced = N3.frac (20302197503604562597) (106311353951562500000) := by simp only [q11EdgeS005G011082P07AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (106311353951562500000 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 106311353951562500000 ≤ (20302197503604562597 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G011082P07AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (106311353951562500000 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (20302197503604562597 : Int) * 8 < (3 : Int) * 106311353951562500000 := by decide +kernel
  have hBridge25 : q11EdgeS005G011082P07AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G011082P07AtanIndex]
theorem q11EdgeS005G011082P07AtanRatio_exact : (q11EdgeS005G011082P07AtanReduced - (q11EdgeS005G011082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS005G011082P07AtanReduced * ((q11EdgeS005G011082P07AtanIndex : Rat) / 4)) = q11EdgeS005G011082P07AtanRatio := by
  have hBridge1 : q11EdgeS005G011082P07AtanReduced = N3.frac (20302197503604562597) (106311353951562500000) := by simp only [q11EdgeS005G011082P07AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G011082P07AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G011082P07AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G011082P07AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G011082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (106311353951562500000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (106311353951562500000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((20302197503604562597 : Int) * 4 - (1 : Int) * 106311353951562500000) * (106311353951562500000 : Int) = (-6275640984286062403 : Int) * 106311353951562500000 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G011082P07AtanReduced - ((q11EdgeS005G011082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (-6275640984286062403) (106311353951562500000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (106311353951562500000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (425245415806250000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (20302197503604562597 : Int) * (1 : Int) * (425245415806250000000 : Int) = (20302197503604562597 : Int) * 106311353951562500000 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G011082P07AtanReduced * ((q11EdgeS005G011082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (20302197503604562597) (425245415806250000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (425245415806250000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (425245415806250000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 425245415806250000000 + (20302197503604562597 : Int) * 1) * (425245415806250000000 : Int) = (445547613309854562597 : Int) * 1 * 425245415806250000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G011082P07AtanReduced * ((q11EdgeS005G011082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (445547613309854562597) (425245415806250000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (106311353951562500000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (425245415806250000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (445547613309854562597 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (445547613309854562597 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-6275640984286062403 : Int) * 425245415806250000000 * (445547613309854562597 : Int) = (-25102563937144249612 : Int) * 106311353951562500000 * (445547613309854562597 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G011082P07AtanReduced - ((q11EdgeS005G011082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G011082P07AtanReduced * ((q11EdgeS005G011082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-25102563937144249612) (445547613309854562597) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G011082P07AtanRatio = N3.frac (-25102563937144249612) (445547613309854562597) := by simp only [q11EdgeS005G011082P07AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (445547613309854562597 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (445547613309854562597 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-25102563937144249612 : Int) * 445547613309854562597 = (-25102563937144249612 : Int) * 445547613309854562597 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G011082P07AtanReduced - ((q11EdgeS005G011082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G011082P07AtanReduced * ((q11EdgeS005G011082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G011082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G011082P07AtanDown_exact : rdn q11EdgeS005G011082P07AtanRatio = q11EdgeS005G011082P07AtanDown := by
  have hBridge1 : q11EdgeS005G011082P07AtanRatio = N3.frac (-25102563937144249612) (445547613309854562597) := by simp only [q11EdgeS005G011082P07AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (445547613309854562597 : Nat) := by decide +kernel
  have hInt3 : (-61947500360 : Int) * 445547613309854562597 ≤ (-25102563937144249612 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-25102563937144249612 : Int) * 1099511627776 < ((-61947500360 : Int)+1) * 445547613309854562597 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G011082P07AtanRatio) = N3.frac (-61947500360) 1099511627776 := root129_rdn_cert (-61947500360 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G011082P07AtanDown = N3.frac (-7743437545) (137438953472) := by simp only [q11EdgeS005G011082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-61947500360 : Int) * 137438953472 = (-7743437545 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G011082P07AtanRatio) = q11EdgeS005G011082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G011082P07AtanUp_exact : rup q11EdgeS005G011082P07AtanRatio = q11EdgeS005G011082P07AtanUp := by
  have hBridge1 : q11EdgeS005G011082P07AtanRatio = N3.frac (-25102563937144249612) (445547613309854562597) := by simp only [q11EdgeS005G011082P07AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (445547613309854562597 : Nat) := by decide +kernel
  have hInt3 : ((-61947500359 : Int)-1) * 445547613309854562597 < (-25102563937144249612 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-25102563937144249612 : Int) * 1099511627776 ≤ (-61947500359 : Int) * 445547613309854562597 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G011082P07AtanRatio) = N3.frac (-61947500359) 1099511627776 := root129_rup_cert (-61947500359 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G011082P07AtanUp = N3.frac (-61947500359) (1099511627776) := by simp only [q11EdgeS005G011082P07AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-61947500359 : Int) * 1099511627776 = (-61947500359 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G011082P07AtanRatio) = q11EdgeS005G011082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G011082P07AtanH0 : Rat := ((1664840890806645344149041988782512657690554300744243014852901045105284428570148453678685060773417527036769825431057 : Rat) / (693 * 2 ^ 370))
def q11EdgeS005G011082P07AtanH1 : Rat := ((29353820464021509036411410823510754382151021041433708149355904894247204177530870103431096831 : Rat) / (693 * 2 ^ 296))
def q11EdgeS005G011082P07AtanH2 : Rat := ((4660246443842543309829027535180207126417202504028486147902815463471797 : Rat) / (3465 * 2 ^ 222))
def q11EdgeS005G011082P07AtanH3 : Rat := ((35237394545385239717889912991776535040642873119 : Rat) / (693 * 2 ^ 148))
def q11EdgeS005G011082P07AtanH4 : Rat := ((207244477821144548759399 : Rat) / (99 * 2 ^ 74))
def q11EdgeS005G011082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G011082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G011082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G011082P07AtanP1 : Rat := ((59960825013315627025 : Rat) / (1 * 2 ^ 74))
def q11EdgeS005G011082P07AtanP2 : Rat := ((3595300536277456963799897173068910350625 : Rat) / (1 * 2 ^ 148))
def q11EdgeS005G011082P07AtanP3 : Rat := ((215577186326012429435290068257828003964451750477084475640625 : Rat) / (1 * 2 ^ 222))
def q11EdgeS005G011082P07AtanP4 : Rat := ((12926185946156969637410388172920133747419826868690989622065501202673260437890625 : Rat) / (1 * 2 ^ 296))
def q11EdgeS005G011082P07AtanP5 : Rat := ((775064773607097749873900678214540094376710146497636378479048523936350825430269203697264740244140625 : Rat) / (1 * 2 ^ 370))
def q11EdgeS005G011082P07AtanP6 : Rat := ((46473523264240280383650908163840953267404759998497709960911630770154589903843153856761393930225901584790109004150390625 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS005G011082P07AtanH6_exact : hsum (-q11EdgeS005G011082P07AtanDown ^ 2) 6 0 = q11EdgeS005G011082P07AtanH6 := by
  have hBridge1 : q11EdgeS005G011082P07AtanDown = N3.frac (-7743437545) (137438953472) := by simp only [q11EdgeS005G011082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-7743437545 : Int) * (-7743437545 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (59960825013315627025 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G011082P07AtanDown * q11EdgeS005G011082P07AtanDown) = N3.frac (59960825013315627025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082P07AtanDown ^ 2) = (q11EdgeS005G011082P07AtanDown * q11EdgeS005G011082P07AtanDown) := pow_two q11EdgeS005G011082P07AtanDown
  have hBridge8 : (q11EdgeS005G011082P07AtanDown ^ 2) = N3.frac (59960825013315627025) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G011082P07AtanDown ^ 2)) = N3.frac (-59960825013315627025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (59960825013315627025) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G011082P07AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G011082P07AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G011082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G011082P07AtanH5_exact : hsum (-q11EdgeS005G011082P07AtanDown ^ 2) 5 1 = q11EdgeS005G011082P07AtanH5 := by
  have hBridge1 : q11EdgeS005G011082P07AtanDown = N3.frac (-7743437545) (137438953472) := by simp only [q11EdgeS005G011082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-7743437545 : Int) * (-7743437545 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (59960825013315627025 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G011082P07AtanDown * q11EdgeS005G011082P07AtanDown) = N3.frac (59960825013315627025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082P07AtanDown ^ 2) = (q11EdgeS005G011082P07AtanDown * q11EdgeS005G011082P07AtanDown) := pow_two q11EdgeS005G011082P07AtanDown
  have hBridge8 : (q11EdgeS005G011082P07AtanDown ^ 2) = N3.frac (59960825013315627025) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G011082P07AtanDown ^ 2)) = N3.frac (-59960825013315627025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (59960825013315627025) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G011082P07AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G011082P07AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G011082P07AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G011082P07AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-59960825013315627025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G011082P07AtanDown ^ 2)) * q11EdgeS005G011082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G011082P07AtanDown ^ 2)) * q11EdgeS005G011082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G011082P07AtanDown ^ 2)) * q11EdgeS005G011082P07AtanH6)) = q11EdgeS005G011082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G011082P07AtanDown ^ 2) 5 0 q11EdgeS005G011082P07AtanH6 q11EdgeS005G011082P07AtanH5 q11EdgeS005G011082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_52b42d065234224b : q11EdgeS005G011082P07AtanH4 = N3.frac (207244477821144548759399) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS005G011082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082P07AtanH4_exact : hsum (-q11EdgeS005G011082P07AtanDown ^ 2) 4 2 = q11EdgeS005G011082P07AtanH4 := by
  have hBridge1 : q11EdgeS005G011082P07AtanDown = N3.frac (-7743437545) (137438953472) := by simp only [q11EdgeS005G011082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-7743437545 : Int) * (-7743437545 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (59960825013315627025 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G011082P07AtanDown * q11EdgeS005G011082P07AtanDown) = N3.frac (59960825013315627025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082P07AtanDown ^ 2) = (q11EdgeS005G011082P07AtanDown * q11EdgeS005G011082P07AtanDown) := pow_two q11EdgeS005G011082P07AtanDown
  have hBridge8 : (q11EdgeS005G011082P07AtanDown ^ 2) = N3.frac (59960825013315627025) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G011082P07AtanDown ^ 2)) = N3.frac (-59960825013315627025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (59960825013315627025) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G011082P07AtanH4 = N3.frac (207244477821144548759399) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_52b42d065234224b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G011082P07AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G011082P07AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-59960825013315627025 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-59960825013315627025 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G011082P07AtanDown ^ 2)) * q11EdgeS005G011082P07AtanH5) = N3.frac (-59960825013315627025) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-59960825013315627025 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (207244477821144548759399 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G011082P07AtanDown ^ 2)) * q11EdgeS005G011082P07AtanH5)) = N3.frac (207244477821144548759399) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (207244477821144548759399 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (207244477821144548759399 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G011082P07AtanDown ^ 2)) * q11EdgeS005G011082P07AtanH5)) = q11EdgeS005G011082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G011082P07AtanDown ^ 2) 4 1 q11EdgeS005G011082P07AtanH5 q11EdgeS005G011082P07AtanH4 q11EdgeS005G011082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_869e6868b2009099 : q11EdgeS005G011082P07AtanH3 = N3.frac (35237394545385239717889912991776535040642873119) (((693 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS005G011082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082P07AtanH3_exact : hsum (-q11EdgeS005G011082P07AtanDown ^ 2) 3 3 = q11EdgeS005G011082P07AtanH3 := by
  have hBridge1 : q11EdgeS005G011082P07AtanDown = N3.frac (-7743437545) (137438953472) := by simp only [q11EdgeS005G011082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-7743437545 : Int) * (-7743437545 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (59960825013315627025 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G011082P07AtanDown * q11EdgeS005G011082P07AtanDown) = N3.frac (59960825013315627025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082P07AtanDown ^ 2) = (q11EdgeS005G011082P07AtanDown * q11EdgeS005G011082P07AtanDown) := pow_two q11EdgeS005G011082P07AtanDown
  have hBridge8 : (q11EdgeS005G011082P07AtanDown ^ 2) = N3.frac (59960825013315627025) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G011082P07AtanDown ^ 2)) = N3.frac (-59960825013315627025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (59960825013315627025) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G011082P07AtanH3 = N3.frac (35237394545385239717889912991776535040642873119) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_869e6868b2009099
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G011082P07AtanH4 = N3.frac (207244477821144548759399) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_52b42d065234224b
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-59960825013315627025 : Int) * (207244477821144548759399 : Int) * (((99 * 2 ^ 148 : Nat) : Int) : Int) = (-12426549869609619757523536014067083547157975 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G011082P07AtanDown ^ 2)) * q11EdgeS005G011082P07AtanH4) = N3.frac (-12426549869609619757523536014067083547157975) (((99 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 148 : Nat) : Int) + (-12426549869609619757523536014067083547157975 : Int) * 7) * (((693 * 2 ^ 148 : Nat) : Int) : Int) = (35237394545385239717889912991776535040642873119 : Int) * 7 * ((99 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G011082P07AtanDown ^ 2)) * q11EdgeS005G011082P07AtanH4)) = N3.frac (35237394545385239717889912991776535040642873119) (((693 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (35237394545385239717889912991776535040642873119 : Int) * ((693 * 2 ^ 148 : Nat) : Int) = (35237394545385239717889912991776535040642873119 : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G011082P07AtanDown ^ 2)) * q11EdgeS005G011082P07AtanH4)) = q11EdgeS005G011082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G011082P07AtanDown ^ 2) 3 2 q11EdgeS005G011082P07AtanH4 q11EdgeS005G011082P07AtanH3 q11EdgeS005G011082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_0449c129b4997999 : q11EdgeS005G011082P07AtanH2 = N3.frac (4660246443842543309829027535180207126417202504028486147902815463471797) (((3465 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS005G011082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082P07AtanH2_exact : hsum (-q11EdgeS005G011082P07AtanDown ^ 2) 2 4 = q11EdgeS005G011082P07AtanH2 := by
  have hBridge1 : q11EdgeS005G011082P07AtanDown = N3.frac (-7743437545) (137438953472) := by simp only [q11EdgeS005G011082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-7743437545 : Int) * (-7743437545 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (59960825013315627025 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G011082P07AtanDown * q11EdgeS005G011082P07AtanDown) = N3.frac (59960825013315627025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082P07AtanDown ^ 2) = (q11EdgeS005G011082P07AtanDown * q11EdgeS005G011082P07AtanDown) := pow_two q11EdgeS005G011082P07AtanDown
  have hBridge8 : (q11EdgeS005G011082P07AtanDown ^ 2) = N3.frac (59960825013315627025) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G011082P07AtanDown ^ 2)) = N3.frac (-59960825013315627025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (59960825013315627025) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G011082P07AtanH2 = N3.frac (4660246443842543309829027535180207126417202504028486147902815463471797) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_0449c129b4997999
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G011082P07AtanH3 = N3.frac (35237394545385239717889912991776535040642873119) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_869e6868b2009099
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-59960825013315627025 : Int) * (35237394545385239717889912991776535040642873119 : Int) * (((693 * 2 ^ 222 : Nat) : Int) : Int) = (-2112863248261006919406565729188777558086553435333606889677002440975 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G011082P07AtanDown ^ 2)) * q11EdgeS005G011082P07AtanH3) = N3.frac (-2112863248261006919406565729188777558086553435333606889677002440975) (((693 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 222 : Nat) : Int) + (-2112863248261006919406565729188777558086553435333606889677002440975 : Int) * 5) * (((3465 * 2 ^ 222 : Nat) : Int) : Int) = (4660246443842543309829027535180207126417202504028486147902815463471797 : Int) * 5 * ((693 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G011082P07AtanDown ^ 2)) * q11EdgeS005G011082P07AtanH3)) = N3.frac (4660246443842543309829027535180207126417202504028486147902815463471797) (((3465 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (4660246443842543309829027535180207126417202504028486147902815463471797 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) = (4660246443842543309829027535180207126417202504028486147902815463471797 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G011082P07AtanDown ^ 2)) * q11EdgeS005G011082P07AtanH3)) = q11EdgeS005G011082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G011082P07AtanDown ^ 2) 2 3 q11EdgeS005G011082P07AtanH3 q11EdgeS005G011082P07AtanH2 q11EdgeS005G011082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_836be33cfd9c88c3 : q11EdgeS005G011082P07AtanH1 = N3.frac (29353820464021509036411410823510754382151021041433708149355904894247204177530870103431096831) (((693 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS005G011082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082P07AtanH1_exact : hsum (-q11EdgeS005G011082P07AtanDown ^ 2) 1 5 = q11EdgeS005G011082P07AtanH1 := by
  have hBridge1 : q11EdgeS005G011082P07AtanDown = N3.frac (-7743437545) (137438953472) := by simp only [q11EdgeS005G011082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-7743437545 : Int) * (-7743437545 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (59960825013315627025 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G011082P07AtanDown * q11EdgeS005G011082P07AtanDown) = N3.frac (59960825013315627025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082P07AtanDown ^ 2) = (q11EdgeS005G011082P07AtanDown * q11EdgeS005G011082P07AtanDown) := pow_two q11EdgeS005G011082P07AtanDown
  have hBridge8 : (q11EdgeS005G011082P07AtanDown ^ 2) = N3.frac (59960825013315627025) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G011082P07AtanDown ^ 2)) = N3.frac (-59960825013315627025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (59960825013315627025) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G011082P07AtanH1 = N3.frac (29353820464021509036411410823510754382151021041433708149355904894247204177530870103431096831) (((693 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_836be33cfd9c88c3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G011082P07AtanH2 = N3.frac (4660246443842543309829027535180207126417202504028486147902815463471797) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_0449c129b4997999
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-59960825013315627025 : Int) * (4660246443842543309829027535180207126417202504028486147902815463471797 : Int) * (((693 * 2 ^ 296 : Nat) : Int) : Int) = (-55886444307633834089273802899642818029553892118246469203372843306675837802303592091702785 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G011082P07AtanDown ^ 2)) * q11EdgeS005G011082P07AtanH2) = N3.frac (-55886444307633834089273802899642818029553892118246469203372843306675837802303592091702785) (((693 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 296 : Nat) : Int) + (-55886444307633834089273802899642818029553892118246469203372843306675837802303592091702785 : Int) * 3) * (((693 * 2 ^ 296 : Nat) : Int) : Int) = (29353820464021509036411410823510754382151021041433708149355904894247204177530870103431096831 : Int) * 3 * ((693 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G011082P07AtanDown ^ 2)) * q11EdgeS005G011082P07AtanH2)) = N3.frac (29353820464021509036411410823510754382151021041433708149355904894247204177530870103431096831) (((693 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (29353820464021509036411410823510754382151021041433708149355904894247204177530870103431096831 : Int) * ((693 * 2 ^ 296 : Nat) : Int) = (29353820464021509036411410823510754382151021041433708149355904894247204177530870103431096831 : Int) * ((693 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G011082P07AtanDown ^ 2)) * q11EdgeS005G011082P07AtanH2)) = q11EdgeS005G011082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G011082P07AtanDown ^ 2) 1 4 q11EdgeS005G011082P07AtanH2 q11EdgeS005G011082P07AtanH1 q11EdgeS005G011082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_a3da813e8a010693 : q11EdgeS005G011082P07AtanH0 = N3.frac (1664840890806645344149041988782512657690554300744243014852901045105284428570148453678685060773417527036769825431057) (((693 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS005G011082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082P07AtanH0_exact : hsum (-q11EdgeS005G011082P07AtanDown ^ 2) 0 6 = q11EdgeS005G011082P07AtanH0 := by
  have hBridge1 : q11EdgeS005G011082P07AtanDown = N3.frac (-7743437545) (137438953472) := by simp only [q11EdgeS005G011082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-7743437545 : Int) * (-7743437545 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (59960825013315627025 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G011082P07AtanDown * q11EdgeS005G011082P07AtanDown) = N3.frac (59960825013315627025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082P07AtanDown ^ 2) = (q11EdgeS005G011082P07AtanDown * q11EdgeS005G011082P07AtanDown) := pow_two q11EdgeS005G011082P07AtanDown
  have hBridge8 : (q11EdgeS005G011082P07AtanDown ^ 2) = N3.frac (59960825013315627025) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G011082P07AtanDown ^ 2)) = N3.frac (-59960825013315627025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (59960825013315627025) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G011082P07AtanH0 = N3.frac (1664840890806645344149041988782512657690554300744243014852901045105284428570148453678685060773417527036769825431057) (((693 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_a3da813e8a010693
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G011082P07AtanH1 = N3.frac (29353820464021509036411410823510754382151021041433708149355904894247204177530870103431096831) (((693 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_836be33cfd9c88c3
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-59960825013315627025 : Int) * (29353820464021509036411410823510754382151021041433708149355904894247204177530870103431096831 : Int) * (((693 * 2 ^ 370 : Nat) : Int) : Int) = (-1760079292315477024625906078298155720106057802665831636855261605060126339981365273346586848362657233188255457775 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((693 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G011082P07AtanDown ^ 2)) * q11EdgeS005G011082P07AtanH1) = N3.frac (-1760079292315477024625906078298155720106057802665831636855261605060126339981365273346586848362657233188255457775) (((693 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 370 : Nat) : Int) + (-1760079292315477024625906078298155720106057802665831636855261605060126339981365273346586848362657233188255457775 : Int) * 1) * (((693 * 2 ^ 370 : Nat) : Int) : Int) = (1664840890806645344149041988782512657690554300744243014852901045105284428570148453678685060773417527036769825431057 : Int) * 1 * ((693 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G011082P07AtanDown ^ 2)) * q11EdgeS005G011082P07AtanH1)) = N3.frac (1664840890806645344149041988782512657690554300744243014852901045105284428570148453678685060773417527036769825431057) (((693 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1664840890806645344149041988782512657690554300744243014852901045105284428570148453678685060773417527036769825431057 : Int) * ((693 * 2 ^ 370 : Nat) : Int) = (1664840890806645344149041988782512657690554300744243014852901045105284428570148453678685060773417527036769825431057 : Int) * ((693 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G011082P07AtanDown ^ 2)) * q11EdgeS005G011082P07AtanH1)) = q11EdgeS005G011082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G011082P07AtanDown ^ 2) 0 5 q11EdgeS005G011082P07AtanH1 q11EdgeS005G011082P07AtanH0 q11EdgeS005G011082P07AtanH1_exact hBridge33
theorem q11EdgeS005G011082P07AtanP0_exact : (q11EdgeS005G011082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G011082P07AtanP0 := by
  have hBridge1 : q11EdgeS005G011082P07AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G011082P07AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G011082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_ff1f7f54ee12e142 : q11EdgeS005G011082P07AtanP1 = N3.frac (59960825013315627025) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS005G011082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082P07AtanP1_exact : (q11EdgeS005G011082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G011082P07AtanP1 := by
  have hBridge1 : q11EdgeS005G011082P07AtanP1 = N3.frac (59960825013315627025) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_ff1f7f54ee12e142
  have hBridge2 : q11EdgeS005G011082P07AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G011082P07AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G011082P07AtanDown = N3.frac (-7743437545) (137438953472) := by simp only [q11EdgeS005G011082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-7743437545 : Int) * (-7743437545 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (59960825013315627025 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G011082P07AtanDown * q11EdgeS005G011082P07AtanDown) = N3.frac (59960825013315627025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G011082P07AtanDown ^ 2) = (q11EdgeS005G011082P07AtanDown * q11EdgeS005G011082P07AtanDown) := pow_two q11EdgeS005G011082P07AtanDown
  have hBridge10 : (q11EdgeS005G011082P07AtanDown ^ 2) = N3.frac (59960825013315627025) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (59960825013315627025 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (59960825013315627025 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G011082P07AtanP0 * (q11EdgeS005G011082P07AtanDown ^ 2)) = N3.frac (59960825013315627025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (59960825013315627025 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (59960825013315627025 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G011082P07AtanP0 * (q11EdgeS005G011082P07AtanDown ^ 2)) = q11EdgeS005G011082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G011082P07AtanDown ^ 2) 0 q11EdgeS005G011082P07AtanP0 q11EdgeS005G011082P07AtanP1 q11EdgeS005G011082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_857804482a0821a2 : q11EdgeS005G011082P07AtanP2 = N3.frac (3595300536277456963799897173068910350625) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS005G011082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082P07AtanP2_exact : (q11EdgeS005G011082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G011082P07AtanP2 := by
  have hBridge1 : q11EdgeS005G011082P07AtanP2 = N3.frac (3595300536277456963799897173068910350625) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_857804482a0821a2
  have hBridge2 : q11EdgeS005G011082P07AtanP1 = N3.frac (59960825013315627025) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_ff1f7f54ee12e142
  have hBridge3 : q11EdgeS005G011082P07AtanDown = N3.frac (-7743437545) (137438953472) := by simp only [q11EdgeS005G011082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-7743437545 : Int) * (-7743437545 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (59960825013315627025 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G011082P07AtanDown * q11EdgeS005G011082P07AtanDown) = N3.frac (59960825013315627025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G011082P07AtanDown ^ 2) = (q11EdgeS005G011082P07AtanDown * q11EdgeS005G011082P07AtanDown) := pow_two q11EdgeS005G011082P07AtanDown
  have hBridge10 : (q11EdgeS005G011082P07AtanDown ^ 2) = N3.frac (59960825013315627025) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (59960825013315627025 : Int) * (59960825013315627025 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (3595300536277456963799897173068910350625 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G011082P07AtanP1 * (q11EdgeS005G011082P07AtanDown ^ 2)) = N3.frac (3595300536277456963799897173068910350625) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3595300536277456963799897173068910350625 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (3595300536277456963799897173068910350625 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G011082P07AtanP1 * (q11EdgeS005G011082P07AtanDown ^ 2)) = q11EdgeS005G011082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G011082P07AtanDown ^ 2) 1 q11EdgeS005G011082P07AtanP1 q11EdgeS005G011082P07AtanP2 q11EdgeS005G011082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_f3d84fcfcb93709e : q11EdgeS005G011082P07AtanP3 = N3.frac (215577186326012429435290068257828003964451750477084475640625) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS005G011082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082P07AtanP3_exact : (q11EdgeS005G011082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G011082P07AtanP3 := by
  have hBridge1 : q11EdgeS005G011082P07AtanP3 = N3.frac (215577186326012429435290068257828003964451750477084475640625) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_f3d84fcfcb93709e
  have hBridge2 : q11EdgeS005G011082P07AtanP2 = N3.frac (3595300536277456963799897173068910350625) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_857804482a0821a2
  have hBridge3 : q11EdgeS005G011082P07AtanDown = N3.frac (-7743437545) (137438953472) := by simp only [q11EdgeS005G011082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-7743437545 : Int) * (-7743437545 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (59960825013315627025 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G011082P07AtanDown * q11EdgeS005G011082P07AtanDown) = N3.frac (59960825013315627025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G011082P07AtanDown ^ 2) = (q11EdgeS005G011082P07AtanDown * q11EdgeS005G011082P07AtanDown) := pow_two q11EdgeS005G011082P07AtanDown
  have hBridge10 : (q11EdgeS005G011082P07AtanDown ^ 2) = N3.frac (59960825013315627025) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3595300536277456963799897173068910350625 : Int) * (59960825013315627025 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (215577186326012429435290068257828003964451750477084475640625 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G011082P07AtanP2 * (q11EdgeS005G011082P07AtanDown ^ 2)) = N3.frac (215577186326012429435290068257828003964451750477084475640625) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (215577186326012429435290068257828003964451750477084475640625 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (215577186326012429435290068257828003964451750477084475640625 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G011082P07AtanP2 * (q11EdgeS005G011082P07AtanDown ^ 2)) = q11EdgeS005G011082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G011082P07AtanDown ^ 2) 2 q11EdgeS005G011082P07AtanP2 q11EdgeS005G011082P07AtanP3 q11EdgeS005G011082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_42b928cded080d1a : q11EdgeS005G011082P07AtanP4 = N3.frac (12926185946156969637410388172920133747419826868690989622065501202673260437890625) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS005G011082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082P07AtanP4_exact : (q11EdgeS005G011082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G011082P07AtanP4 := by
  have hBridge1 : q11EdgeS005G011082P07AtanP4 = N3.frac (12926185946156969637410388172920133747419826868690989622065501202673260437890625) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_42b928cded080d1a
  have hBridge2 : q11EdgeS005G011082P07AtanP3 = N3.frac (215577186326012429435290068257828003964451750477084475640625) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_f3d84fcfcb93709e
  have hBridge3 : q11EdgeS005G011082P07AtanDown = N3.frac (-7743437545) (137438953472) := by simp only [q11EdgeS005G011082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-7743437545 : Int) * (-7743437545 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (59960825013315627025 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G011082P07AtanDown * q11EdgeS005G011082P07AtanDown) = N3.frac (59960825013315627025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G011082P07AtanDown ^ 2) = (q11EdgeS005G011082P07AtanDown * q11EdgeS005G011082P07AtanDown) := pow_two q11EdgeS005G011082P07AtanDown
  have hBridge10 : (q11EdgeS005G011082P07AtanDown ^ 2) = N3.frac (59960825013315627025) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (215577186326012429435290068257828003964451750477084475640625 : Int) * (59960825013315627025 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (12926185946156969637410388172920133747419826868690989622065501202673260437890625 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G011082P07AtanP3 * (q11EdgeS005G011082P07AtanDown ^ 2)) = N3.frac (12926185946156969637410388172920133747419826868690989622065501202673260437890625) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12926185946156969637410388172920133747419826868690989622065501202673260437890625 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (12926185946156969637410388172920133747419826868690989622065501202673260437890625 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G011082P07AtanP3 * (q11EdgeS005G011082P07AtanDown ^ 2)) = q11EdgeS005G011082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G011082P07AtanDown ^ 2) 3 q11EdgeS005G011082P07AtanP3 q11EdgeS005G011082P07AtanP4 q11EdgeS005G011082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_71fcf03bea9b0b2a : q11EdgeS005G011082P07AtanP5 = N3.frac (775064773607097749873900678214540094376710146497636378479048523936350825430269203697264740244140625) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS005G011082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082P07AtanP5_exact : (q11EdgeS005G011082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G011082P07AtanP5 := by
  have hBridge1 : q11EdgeS005G011082P07AtanP5 = N3.frac (775064773607097749873900678214540094376710146497636378479048523936350825430269203697264740244140625) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_71fcf03bea9b0b2a
  have hBridge2 : q11EdgeS005G011082P07AtanP4 = N3.frac (12926185946156969637410388172920133747419826868690989622065501202673260437890625) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_42b928cded080d1a
  have hBridge3 : q11EdgeS005G011082P07AtanDown = N3.frac (-7743437545) (137438953472) := by simp only [q11EdgeS005G011082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-7743437545 : Int) * (-7743437545 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (59960825013315627025 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G011082P07AtanDown * q11EdgeS005G011082P07AtanDown) = N3.frac (59960825013315627025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G011082P07AtanDown ^ 2) = (q11EdgeS005G011082P07AtanDown * q11EdgeS005G011082P07AtanDown) := pow_two q11EdgeS005G011082P07AtanDown
  have hBridge10 : (q11EdgeS005G011082P07AtanDown ^ 2) = N3.frac (59960825013315627025) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12926185946156969637410388172920133747419826868690989622065501202673260437890625 : Int) * (59960825013315627025 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (775064773607097749873900678214540094376710146497636378479048523936350825430269203697264740244140625 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G011082P07AtanP4 * (q11EdgeS005G011082P07AtanDown ^ 2)) = N3.frac (775064773607097749873900678214540094376710146497636378479048523936350825430269203697264740244140625) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (775064773607097749873900678214540094376710146497636378479048523936350825430269203697264740244140625 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (775064773607097749873900678214540094376710146497636378479048523936350825430269203697264740244140625 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G011082P07AtanP4 * (q11EdgeS005G011082P07AtanDown ^ 2)) = q11EdgeS005G011082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G011082P07AtanDown ^ 2) 4 q11EdgeS005G011082P07AtanP4 q11EdgeS005G011082P07AtanP5 q11EdgeS005G011082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_56872b2c96f526aa : q11EdgeS005G011082P07AtanP6 = N3.frac (46473523264240280383650908163840953267404759998497709960911630770154589903843153856761393930225901584790109004150390625) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS005G011082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082P07AtanP6_exact : (q11EdgeS005G011082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G011082P07AtanP6 := by
  have hBridge1 : q11EdgeS005G011082P07AtanP6 = N3.frac (46473523264240280383650908163840953267404759998497709960911630770154589903843153856761393930225901584790109004150390625) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_56872b2c96f526aa
  have hBridge2 : q11EdgeS005G011082P07AtanP5 = N3.frac (775064773607097749873900678214540094376710146497636378479048523936350825430269203697264740244140625) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_71fcf03bea9b0b2a
  have hBridge3 : q11EdgeS005G011082P07AtanDown = N3.frac (-7743437545) (137438953472) := by simp only [q11EdgeS005G011082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-7743437545 : Int) * (-7743437545 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (59960825013315627025 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G011082P07AtanDown * q11EdgeS005G011082P07AtanDown) = N3.frac (59960825013315627025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G011082P07AtanDown ^ 2) = (q11EdgeS005G011082P07AtanDown * q11EdgeS005G011082P07AtanDown) := pow_two q11EdgeS005G011082P07AtanDown
  have hBridge10 : (q11EdgeS005G011082P07AtanDown ^ 2) = N3.frac (59960825013315627025) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (775064773607097749873900678214540094376710146497636378479048523936350825430269203697264740244140625 : Int) * (59960825013315627025 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (46473523264240280383650908163840953267404759998497709960911630770154589903843153856761393930225901584790109004150390625 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G011082P07AtanP5 * (q11EdgeS005G011082P07AtanDown ^ 2)) = N3.frac (46473523264240280383650908163840953267404759998497709960911630770154589903843153856761393930225901584790109004150390625) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (46473523264240280383650908163840953267404759998497709960911630770154589903843153856761393930225901584790109004150390625 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (46473523264240280383650908163840953267404759998497709960911630770154589903843153856761393930225901584790109004150390625 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G011082P07AtanP5 * (q11EdgeS005G011082P07AtanDown ^ 2)) = q11EdgeS005G011082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G011082P07AtanDown ^ 2) 5 q11EdgeS005G011082P07AtanP5 q11EdgeS005G011082P07AtanP6 q11EdgeS005G011082P07AtanP5_exact hBridge19
def q11EdgeS005G011082P07AtanSeries : QI := ⟨((-3165698610000153799390484683134223592764375655205643981255732924735839104403966799722140089775721681189986176154789355791940417704363452023670440605 : Rat) / (9009 * 2 ^ 481)), ((-3165698609948996346968000487432670281804035432428076002648586154834486364223212883026570080121498931326807769887544414766418210248131758126133804387 : Rat) / (9009 * 2 ^ 481))⟩
def q11EdgeS005G011082P07AtanShifted : QI := ⟨((5061044339513718400831396379973983488527166152694732170118229084277226347077712702802563137772520438741033074718347377027017545666547224402456793288666031674444223 : Rat) / (4295825958251953125 * 2 ^ 481)), ((5061044339538112175119087270505876459094110017779568424047893339691439356231610225200858495302318862388834358076559341490364852273852132659081491674657525209151041 : Rat) / (4295825958251953125 * 2 ^ 481))⟩
def q11EdgeS005G011082P07AtanPositive : QI := ⟨((5061044339513718400831396379973983488527166152694732170118229084277226347077712702802563137772520438741033074718347377027017545666547224402456793288666031674444223 : Rat) / (4295825958251953125 * 2 ^ 481)), ((5061044339538112175119087270505876459094110017779568424047893339691439356231610225200858495302318862388834358076559341490364852273852132659081491674657525209151041 : Rat) / (4295825958251953125 * 2 ^ 481))⟩
def q11EdgeS005G011082P07AtanValue : QI := ⟨((-207474810393 : Rat) / 1099511627776), ((-207474810391 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_347ef0b7b671f998 : q11EdgeS005G011082P07AtanSeries.lo = N3.frac (-3165698610000153799390484683134223592764375655205643981255732924735839104403966799722140089775721681189986176154789355791940417704363452023670440605) (((9009 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G011082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0cdce530363269c2 : q11EdgeS005G011082P07AtanSeries.hi = N3.frac (-3165698609948996346968000487432670281804035432428076002648586154834486364223212883026570080121498931326807769887544414766418210248131758126133804387) (((9009 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G011082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082P07AtanSeries_exact : atser q11EdgeS005G011082P07AtanRatio = q11EdgeS005G011082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G011082P07AtanRatio q11EdgeS005G011082P07AtanDown q11EdgeS005G011082P07AtanUp q11EdgeS005G011082P07AtanH0 q11EdgeS005G011082P07AtanP6 q11EdgeS005G011082P07AtanSeries
    q11EdgeS005G011082P07AtanDown_exact q11EdgeS005G011082P07AtanUp_exact q11EdgeS005G011082P07AtanH0_exact q11EdgeS005G011082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G011082P07AtanDown = N3.frac (-7743437545) (137438953472) := by simp only [q11EdgeS005G011082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G011082P07AtanUp = N3.frac (-61947500359) (1099511627776) := by simp only [q11EdgeS005G011082P07AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G011082P07AtanH0 = N3.frac (1664840890806645344149041988782512657690554300744243014852901045105284428570148453678685060773417527036769825431057) (((693 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_a3da813e8a010693
  have hBridge7 : q11EdgeS005G011082P07AtanP6 = N3.frac (46473523264240280383650908163840953267404759998497709960911630770154589903843153856761393930225901584790109004150390625) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_56872b2c96f526aa
  have hInt8 : 0 < (137438953472 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-7743437545 : Int) * 1 < (0 : Int) * 137438953472 := by decide +kernel
  have hBridge11 : q11EdgeS005G011082P07AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((693 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (-7743437545 : Int) * (1664840890806645344149041988782512657690554300744243014852901045105284428570148453678685060773417527036769825431057 : Int) * (((693 * 2 ^ 407 : Nat) : Int) : Int) = (-12891591460323422893383137811719977352998771164244192803815946604837997922093958202439223265823488016817576061765942582835065 : Int) * 137438953472 * ((693 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G011082P07AtanDown * q11EdgeS005G011082P07AtanH0) = N3.frac (-12891591460323422893383137811719977352998771164244192803815946604837997922093958202439223265823488016817576061765942582835065) (((693 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G011082P07AtanDown) = N3.frac (7743437545) (137438953472) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-7743437545) (137438953472))
  have hInt18 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (7743437545 : Int) * (46473523264240280383650908163840953267404759998497709960911630770154589903843153856761393930225901584790109004150390625 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (359864824892749143024089446449233048939412443284081310907843604132792316915497017365657729865846356663138731007380695592041015625 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G011082P07AtanDown) * q11EdgeS005G011082P07AtanP6) = N3.frac (359864824892749143024089446449233048939412443284081310907843604132792316915497017365657729865846356663138731007380695592041015625) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (359864824892749143024089446449233048939412443284081310907843604132792316915497017365657729865846356663138731007380695592041015625 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (359864824892749143024089446449233048939412443284081310907843604132792316915497017365657729865846356663138731007380695592041015625 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G011082P07AtanDown) * q11EdgeS005G011082P07AtanP6) / (13 : Rat)) = N3.frac (359864824892749143024089446449233048939412443284081310907843604132792316915497017365657729865846356663138731007380695592041015625) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((693 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt33 : ((-12891591460323422893383137811719977352998771164244192803815946604837997922093958202439223265823488016817576061765942582835065 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (359864824892749143024089446449233048939412443284081310907843604132792316915497017365657729865846356663138731007380695592041015625 : Int) * ((693 * 2 ^ 407 : Nat) : Int)) * (((9009 * 2 ^ 481 : Nat) : Int) : Int) = (-3165698610000153799390484683134223592764375655205643981255732924735839104403966799722140089775721681189986176154789355791940417704363452023670440605 : Int) * ((693 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G011082P07AtanDown * q11EdgeS005G011082P07AtanH0) - (((-q11EdgeS005G011082P07AtanDown) * q11EdgeS005G011082P07AtanP6) / (13 : Rat))) = N3.frac (-3165698610000153799390484683134223592764375655205643981255732924735839104403966799722140089775721681189986176154789355791940417704363452023670440605) (((9009 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((693 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt36 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt38 : ((-12891591460323422893383137811719977352998771164244192803815946604837997922093958202439223265823488016817576061765942582835065 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (359864824892749143024089446449233048939412443284081310907843604132792316915497017365657729865846356663138731007380695592041015625 : Int) * ((693 * 2 ^ 407 : Nat) : Int)) * (((9009 * 2 ^ 481 : Nat) : Int) : Int) = (-3165698610000153300617837381783911361376402876568638151230086532999142186132731471671988844896855612388372582091739020681659241474719361454822784355 : Int) * ((693 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G011082P07AtanDown * q11EdgeS005G011082P07AtanH0) + (((-q11EdgeS005G011082P07AtanDown) * q11EdgeS005G011082P07AtanP6) / (13 : Rat))) = N3.frac (-3165698610000153300617837381783911361376402876568638151230086532999142186132731471671988844896855612388372582091739020681659241474719361454822784355) (((9009 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-61947500359 : Int) * 137438953472 - (-7743437545 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := by decide +kernel
  have hBridge44 : (q11EdgeS005G011082P07AtanUp - q11EdgeS005G011082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt48 : ((-3165698610000153300617837381783911361376402876568638151230086532999142186132731471671988844896855612388372582091739020681659241474719361454822784355 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 481 : Nat) : Int)) * (((9009 * 2 ^ 481 : Nat) : Int) : Int) = (-3165698609948996346968000487432670281804035432428076002648586154834486364223212883026570080121498931326807769887544414766418210248131758126133804387 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G011082P07AtanDown * q11EdgeS005G011082P07AtanH0) + (((-q11EdgeS005G011082P07AtanDown) * q11EdgeS005G011082P07AtanP6) / (13 : Rat))) + (q11EdgeS005G011082P07AtanUp - q11EdgeS005G011082P07AtanDown)) = N3.frac (-3165698609948996346968000487432670281804035432428076002648586154834486364223212883026570080121498931326807769887544414766418210248131758126133804387) (((9009 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G011082P07AtanSeries.lo = N3.frac (-3165698610000153799390484683134223592764375655205643981255732924735839104403966799722140089775721681189986176154789355791940417704363452023670440605) (((9009 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_347ef0b7b671f998
  have hBridge53 : q11EdgeS005G011082P07AtanSeries.hi = N3.frac (-3165698609948996346968000487432670281804035432428076002648586154834486364223212883026570080121498931326807769887544414766418210248131758126133804387) (((9009 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_0cdce530363269c2
  have hInt54 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt56 : (-3165698610000153799390484683134223592764375655205643981255732924735839104403966799722140089775721681189986176154789355791940417704363452023670440605 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) = (-3165698610000153799390484683134223592764375655205643981255732924735839104403966799722140089775721681189986176154789355791940417704363452023670440605 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G011082P07AtanDown * q11EdgeS005G011082P07AtanH0) - (((-q11EdgeS005G011082P07AtanDown) * q11EdgeS005G011082P07AtanP6) / (13 : Rat))) = q11EdgeS005G011082P07AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt60 : (-3165698609948996346968000487432670281804035432428076002648586154834486364223212883026570080121498931326807769887544414766418210248131758126133804387 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) = (-3165698609948996346968000487432670281804035432428076002648586154834486364223212883026570080121498931326807769887544414766418210248131758126133804387 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G011082P07AtanDown * q11EdgeS005G011082P07AtanH0) + (((-q11EdgeS005G011082P07AtanDown) * q11EdgeS005G011082P07AtanP6) / (13 : Rat))) + (q11EdgeS005G011082P07AtanUp - q11EdgeS005G011082P07AtanDown)) = q11EdgeS005G011082P07AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_cefa699db2a785f3 : q11EdgeS005G011082P07AtanShifted.lo = N3.frac (5061044339513718400831396379973983488527166152694732170118229084277226347077712702802563137772520438741033074718347377027017545666547224402456793288666031674444223) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G011082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9394a133d28131ae : q11EdgeS005G011082P07AtanShifted.hi = N3.frac (5061044339538112175119087270505876459094110017779568424047893339691439356231610225200858495302318862388834358076559341490364852273852132659081491674657525209151041) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G011082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082P07AtanShifted_exact : atanS q11EdgeS005G011082P07AtanReduced = q11EdgeS005G011082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G011082P07AtanReduced q11EdgeS005G011082P07AtanRatio q11EdgeS005G011082P07AtanIndex q11EdgeS005G011082P07AtanSeries q11EdgeS005G011082P07AtanShifted
    q11EdgeS005G011082P07AtanIndex_exact q11EdgeS005G011082P07AtanRatio_exact q11EdgeS005G011082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G011082P07AtanSeries.lo = N3.frac (-3165698610000153799390484683134223592764375655205643981255732924735839104403966799722140089775721681189986176154789355791940417704363452023670440605) (((9009 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_347ef0b7b671f998
  have hBridge9 : q11EdgeS005G011082P07AtanSeries.hi = N3.frac (-3165698609948996346968000487432670281804035432428076002648586154834486364223212883026570080121498931326807769887544414766418210248131758126133804387) (((9009 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_0cdce530363269c2
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt12 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) + (-3165698610000153799390484683134223592764375655205643981255732924735839104403966799722140089775721681189986176154789355791940417704363452023670440605 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) = (5061044339513718400831396379973983488527166152694732170118229084277226347077712702802563137772520438741033074718347377027017545666547224402456793288666031674444223 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G011082P07AtanSeries.lo) = N3.frac (5061044339513718400831396379973983488527166152694732170118229084277226347077712702802563137772520438741033074718347377027017545666547224402456793288666031674444223) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt17 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) + (-3165698609948996346968000487432670281804035432428076002648586154834486364223212883026570080121498931326807769887544414766418210248131758126133804387 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) = (5061044339538112175119087270505876459094110017779568424047893339691439356231610225200858495302318862388834358076559341490364852273852132659081491674657525209151041 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G011082P07AtanSeries.hi) = N3.frac (5061044339538112175119087270505876459094110017779568424047893339691439356231610225200858495302318862388834358076559341490364852273852132659081491674657525209151041) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G011082P07AtanShifted.lo = N3.frac (5061044339513718400831396379973983488527166152694732170118229084277226347077712702802563137772520438741033074718347377027017545666547224402456793288666031674444223) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_cefa699db2a785f3
  have hBridge21 : q11EdgeS005G011082P07AtanShifted.hi = N3.frac (5061044339538112175119087270505876459094110017779568424047893339691439356231610225200858495302318862388834358076559341490364852273852132659081491674657525209151041) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_9394a133d28131ae
  have hInt22 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (5061044339513718400831396379973983488527166152694732170118229084277226347077712702802563137772520438741033074718347377027017545666547224402456793288666031674444223 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (5061044339513718400831396379973983488527166152694732170118229084277226347077712702802563137772520438741033074718347377027017545666547224402456793288666031674444223 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G011082P07AtanSeries.lo) = q11EdgeS005G011082P07AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (5061044339538112175119087270505876459094110017779568424047893339691439356231610225200858495302318862388834358076559341490364852273852132659081491674657525209151041 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (5061044339538112175119087270505876459094110017779568424047893339691439356231610225200858495302318862388834358076559341490364852273852132659081491674657525209151041 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G011082P07AtanSeries.hi) = q11EdgeS005G011082P07AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G011082P07AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_437076b42cea6ecc : q11EdgeS005G011082P07AtanPositive.lo = N3.frac (5061044339513718400831396379973983488527166152694732170118229084277226347077712702802563137772520438741033074718347377027017545666547224402456793288666031674444223) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G011082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ab09b4a25a9efd06 : q11EdgeS005G011082P07AtanPositive.hi = N3.frac (5061044339538112175119087270505876459094110017779568424047893339691439356231610225200858495302318862388834358076559341490364852273852132659081491674657525209151041) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G011082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082P07AtanPositive_exact : atanP q11EdgeS005G011082P07AtanMagnitude = q11EdgeS005G011082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G011082P07AtanMagnitude q11EdgeS005G011082P07AtanReduced q11EdgeS005G011082P07AtanShifted q11EdgeS005G011082P07AtanPositive
    q11EdgeS005G011082P07AtanReduced_exact q11EdgeS005G011082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G011082P07AtanMagnitude = N3.frac (20302197503604562597) (106311353951562500000) := by simp only [q11EdgeS005G011082P07AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (106311353951562500000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (20302197503604562597 : Int) * 1 ≤ (1 : Int) * 106311353951562500000 := by decide +kernel
  have hBridge8 : q11EdgeS005G011082P07AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G011082P07AtanShifted.lo = N3.frac (5061044339513718400831396379973983488527166152694732170118229084277226347077712702802563137772520438741033074718347377027017545666547224402456793288666031674444223) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_cefa699db2a785f3
  have hBridge10 : q11EdgeS005G011082P07AtanShifted.hi = N3.frac (5061044339538112175119087270505876459094110017779568424047893339691439356231610225200858495302318862388834358076559341490364852273852132659081491674657525209151041) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_9394a133d28131ae
  have hBridge11 : q11EdgeS005G011082P07AtanPositive.lo = N3.frac (5061044339513718400831396379973983488527166152694732170118229084277226347077712702802563137772520438741033074718347377027017545666547224402456793288666031674444223) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_437076b42cea6ecc
  have hBridge12 : q11EdgeS005G011082P07AtanPositive.hi = N3.frac (5061044339538112175119087270505876459094110017779568424047893339691439356231610225200858495302318862388834358076559341490364852273852132659081491674657525209151041) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_ab09b4a25a9efd06
  have hInt13 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt14 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt15 : (5061044339513718400831396379973983488527166152694732170118229084277226347077712702802563137772520438741033074718347377027017545666547224402456793288666031674444223 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (5061044339513718400831396379973983488527166152694732170118229084277226347077712702802563137772520438741033074718347377027017545666547224402456793288666031674444223 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G011082P07AtanShifted.lo = q11EdgeS005G011082P07AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt19 : (5061044339538112175119087270505876459094110017779568424047893339691439356231610225200858495302318862388834358076559341490364852273852132659081491674657525209151041 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (5061044339538112175119087270505876459094110017779568424047893339691439356231610225200858495302318862388834358076559341490364852273852132659081491674657525209151041 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G011082P07AtanShifted.hi = q11EdgeS005G011082P07AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G011082P07AtanValue_exact : atanI q11EdgeS005G011082P07AtanArgument = q11EdgeS005G011082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G011082P07AtanArgument q11EdgeS005G011082P07AtanMagnitude q11EdgeS005G011082P07AtanPositive q11EdgeS005G011082P07AtanValue
    q11EdgeS005G011082P07AtanMagnitude_exact q11EdgeS005G011082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G011082P07AtanArgument = N3.frac (-20302197503604562597) (106311353951562500000) := by simp only [q11EdgeS005G011082P07AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (106311353951562500000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-20302197503604562597 : Int) * 1 < (0 : Int) * 106311353951562500000 := by decide +kernel
  have hBridge8 : q11EdgeS005G011082P07AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G011082P07AtanPositive.lo = N3.frac (5061044339513718400831396379973983488527166152694732170118229084277226347077712702802563137772520438741033074718347377027017545666547224402456793288666031674444223) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_437076b42cea6ecc
  have hBridge10 : q11EdgeS005G011082P07AtanPositive.hi = N3.frac (5061044339538112175119087270505876459094110017779568424047893339691439356231610225200858495302318862388834358076559341490364852273852132659081491674657525209151041) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_ab09b4a25a9efd06
  have hBridge11 : (-q11EdgeS005G011082P07AtanPositive.hi) = N3.frac (-5061044339538112175119087270505876459094110017779568424047893339691439356231610225200858495302318862388834358076559341490364852273852132659081491674657525209151041) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (5061044339538112175119087270505876459094110017779568424047893339691439356231610225200858495302318862388834358076559341490364852273852132659081491674657525209151041) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)))
  have hInt12 : 0 < ((4295825958251953125 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : (-207474810393 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) ≤ (-5061044339538112175119087270505876459094110017779568424047893339691439356231610225200858495302318862388834358076559341490364852273852132659081491674657525209151041 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 16970125999798548427503654533605414861813782959030991145068371544578238893766133444082278098251027489235458591216679176491881421402086569677224249958584059045085184 rfl
  have hInt14 : (-5061044339538112175119087270505876459094110017779568424047893339691439356231610225200858495302318862388834358076559341490364852273852132659081491674657525209151041 : Int) * 1099511627776 < ((-207474810393 : Int)+1) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 9850850915367137238119828593231967691753264796466679122122700012719442909963179902459925502154664771677322954873210603233279952589601359785559750041415940954914815 rfl
  have hBridge15 : (rdn (-q11EdgeS005G011082P07AtanPositive.hi)) = N3.frac (-207474810393) 1099511627776 := root129_rdn_cert (-207474810393 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G011082P07AtanPositive.lo) = N3.frac (-5061044339513718400831396379973983488527166152694732170118229084277226347077712702802563137772520438741033074718347377027017545666547224402456793288666031674444223) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (5061044339513718400831396379973983488527166152694732170118229084277226347077712702802563137772520438741033074718347377027017545666547224402456793288666031674444223) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)))
  have hInt17 : 0 < ((4295825958251953125 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((-207474810391 : Int)-1) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) < (-5061044339513718400831396379973983488527166152694732170118229084277226347077712702802563137772520438741033074718347377027017545666547224402456793288666031674444223 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 16970387559292208730928837917440538985291977096156542961521666808077610436879968062752637707998176016892133789060452774189899737006163098120987261993457469150461951 rfl
  have hInt19 : (-5061044339513718400831396379973983488527166152694732170118229084277226347077712702802563137772520438741033074718347377027017545666547224402456793288666031674444223 : Int) * 1099511627776 ≤ (-207474810391 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 9850589355873476934694645209396843568275070659341127305669404749220071366849345283789565892407516244020647757029437005535261636985524831341796738006542530849538048 rfl
  have hBridge20 : (rup (-q11EdgeS005G011082P07AtanPositive.lo)) = N3.frac (-207474810391) 1099511627776 := root129_rup_cert (-207474810391 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G011082P07AtanValue.lo = N3.frac (-207474810393) (1099511627776) := by simp only [q11EdgeS005G011082P07AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G011082P07AtanValue.hi = N3.frac (-207474810391) (1099511627776) := by simp only [q11EdgeS005G011082P07AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-207474810393 : Int) * 1099511627776 = (-207474810393 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G011082P07AtanPositive.hi)) = q11EdgeS005G011082P07AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-207474810391 : Int) * 1099511627776 = (-207474810391 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G011082P07AtanPositive.lo)) = q11EdgeS005G011082P07AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G011082P07 : EV := ⟨⟨((-14992770181 : Rat) / 549755813888), ((-29985540355 : Rat) / 1099511627776)⟩, ⟨((304526944403 : Rat) / 2199023255552), ((152263472217 : Rat) / 1099511627776)⟩, ⟨((-207474810393 : Rat) / 1099511627776), ((-207474810391 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G011082P07AtU_exact : edge q11EdgeS005G011082P07U q11EdgeS005G011082Y = q11EdgeS005G011082P07 := by
  refine q11Edge082_exact q11EdgeS005G011082P07U q11EdgeS005G011082Y q11EdgeS005G011082P07LogArgument q11EdgeS005G011082P07AtanArgument q11EdgeS005G011082P07LogValue q11EdgeS005G011082P07AtanValue q11EdgeS005G011082P07
    q11EdgeS005G011082P07LogArgument_exact q11EdgeS005G011082P07AtanArgument_exact q11EdgeS005G011082P07LogValue_exact q11EdgeS005G011082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G011082P07U = N3.frac (-20302197503604562597) (94235715968949625625) := by simp only [q11EdgeS005G011082P07U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (94235715968949625625 : Int) := by decide +kernel
  have hInt17 : 0 < (1 : Int) := by decide +kernel
  have hInt18 : (-20302197503604562597 : Int) * 1 < (0 : Int) * 94235715968949625625 := by decide +kernel
  have hBridge19 : q11EdgeS005G011082P07U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (150777145550319401 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 150777145550319401 ≤ (170098166322500000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G011082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G011082P07LogValue.lo = N3.frac (304526944403) (1099511627776) := by simp only [q11EdgeS005G011082P07LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G011082P07LogValue.hi = N3.frac (152263472217) (549755813888) := by simp only [q11EdgeS005G011082P07LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (304526944403 : Int) * (2199023255552 : Int) = (304526944403 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082P07LogValue.lo) = N3.frac (304526944403) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (152263472217 : Int) * (1099511627776 : Int) = (152263472217 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082P07LogValue.hi) = N3.frac (152263472217) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G011082P07AtanValue.lo = N3.frac (-207474810393) (1099511627776) := by simp only [q11EdgeS005G011082P07AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G011082P07AtanValue.hi = N3.frac (-207474810391) (1099511627776) := by simp only [q11EdgeS005G011082P07AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((152263472217 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-947248155559 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082P07LogValue.hi) - (1 : Rat)) = N3.frac (-947248155559) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (94235715968949625625 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (103613265459656599943889551360000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-20302197503604562597 : Int) * (-947248155559 : Int) * (103613265459656599943889551360000 : Int) = (19231219139083956174105209026723 : Int) * 94235715968949625625 * 1099511627776 := by decide +kernel
  have hBridge47 : (q11EdgeS005G011082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082P07LogValue.hi) - (1 : Rat))) = N3.frac (19231219139083956174105209026723) (103613265459656599943889551360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (150777145550319401 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (5180663272982829997194477568 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (170098166322500000 : Int) * (-207474810393 : Int) * (5180663272982829997194477568 : Int) = (-1102846400186177049679453125 : Int) * 150777145550319401 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G011082Y * q11EdgeS005G011082P07AtanValue.lo) = N3.frac (-1102846400186177049679453125) (5180663272982829997194477568) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (103613265459656599943889551360000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (5180663272982829997194477568 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (103613265459656599943889551360000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((19231219139083956174105209026723 : Int) * 5180663272982829997194477568 + (-1102846400186177049679453125 : Int) * 103613265459656599943889551360000) * (103613265459656599943889551360000 : Int) = (-2825708864639584819483853473277 : Int) * 103613265459656599943889551360000 * 5180663272982829997194477568 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G011082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS005G011082Y * q11EdgeS005G011082P07AtanValue.lo)) = N3.frac (-2825708864639584819483853473277) (103613265459656599943889551360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((304526944403 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1894496311149 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082P07LogValue.lo) - (1 : Rat)) = N3.frac (-1894496311149) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (94235715968949625625 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (207226530919313199887779102720000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-20302197503604562597 : Int) * (-1894496311149 : Int) * (207226530919313199887779102720000 : Int) = (38462438278797280470822159493953 : Int) * 94235715968949625625 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G011082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082P07LogValue.lo) - (1 : Rat))) = N3.frac (38462438278797280470822159493953) (207226530919313199887779102720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (150777145550319401 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (5180663272982829997194477568 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (170098166322500000 : Int) * (-207474810391 : Int) * (5180663272982829997194477568 : Int) = (-1102846400175545914284296875 : Int) * 150777145550319401 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G011082Y * q11EdgeS005G011082P07AtanValue.hi) = N3.frac (-1102846400175545914284296875) (5180663272982829997194477568) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (207226530919313199887779102720000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (5180663272982829997194477568 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (207226530919313199887779102720000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((38462438278797280470822159493953 : Int) * 5180663272982829997194477568 + (-1102846400175545914284296875 : Int) * 207226530919313199887779102720000) * (207226530919313199887779102720000 : Int) = (-5651417728224556100549715506047 : Int) * 207226530919313199887779102720000 * 5180663272982829997194477568 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G011082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS005G011082Y * q11EdgeS005G011082P07AtanValue.hi)) = N3.frac (-5651417728224556100549715506047) (207226530919313199887779102720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (103613265459656599943889551360000 : Nat) := by decide +kernel
  have hInt79 : (-29985540362 : Int) * 103613265459656599943889551360000 ≤ (-2825708864639584819483853473277 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (-2825708864639584819483853473277 : Int) * 1099511627776 < ((-29985540362 : Int)+1) * 103613265459656599943889551360000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G011082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS005G011082Y * q11EdgeS005G011082P07AtanValue.lo))) = N3.frac (-29985540362) 1099511627776 := root129_rdn_cert (-29985540362 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (207226530919313199887779102720000 : Nat) := by decide +kernel
  have hInt83 : ((-29985540355 : Int)-1) * 207226530919313199887779102720000 < (-5651417728224556100549715506047 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (-5651417728224556100549715506047 : Int) * 1099511627776 ≤ (-29985540355 : Int) * 207226530919313199887779102720000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G011082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS005G011082Y * q11EdgeS005G011082P07AtanValue.hi))) = N3.frac (-29985540355) 1099511627776 := root129_rup_cert (-29985540355 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G011082P07.g.lo = N3.frac (-14992770181) (549755813888) := by simp only [q11EdgeS005G011082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (-29985540362 : Int) * 549755813888 = (-14992770181 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G011082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS005G011082Y * q11EdgeS005G011082P07AtanValue.lo))) = q11EdgeS005G011082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G011082P07.g.hi = N3.frac (-29985540355) (1099511627776) := by simp only [q11EdgeS005G011082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (-29985540355 : Int) * 1099511627776 = (-29985540355 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G011082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS005G011082Y * q11EdgeS005G011082P07AtanValue.hi))) = q11EdgeS005G011082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G011082P07.l.lo = N3.frac (304526944403) (2199023255552) := by simp only [q11EdgeS005G011082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (304526944403 : Int) * 2199023255552 = (304526944403 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082P07LogValue.lo) = q11EdgeS005G011082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G011082P07.l.hi = N3.frac (152263472217) (1099511627776) := by simp only [q11EdgeS005G011082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (152263472217 : Int) * 1099511627776 = (152263472217 : Int) * 1099511627776 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082P07LogValue.hi) = q11EdgeS005G011082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G011082P07.a.lo = N3.frac (-207474810393) (1099511627776) := by simp only [q11EdgeS005G011082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-207474810393 : Int) * 1099511627776 = (-207474810393 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G011082P07AtanValue.lo = q11EdgeS005G011082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G011082P07.a.hi = N3.frac (-207474810391) (1099511627776) := by simp only [q11EdgeS005G011082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-207474810391 : Int) * 1099511627776 = (-207474810391 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G011082P07AtanValue.hi = q11EdgeS005G011082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G011082P07_exact : edge (q11EdgeS005G011082X - pinnedEdge 7) q11EdgeS005G011082Y = q11EdgeS005G011082P07 := by
  rw [q11EdgeS005G011082P07U_exact]
  exact q11EdgeS005G011082P07AtU_exact

end Li2Lean.P0.Q11Data
end
