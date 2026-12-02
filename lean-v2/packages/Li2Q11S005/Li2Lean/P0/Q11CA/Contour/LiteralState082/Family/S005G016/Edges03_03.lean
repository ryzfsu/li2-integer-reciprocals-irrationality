/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S005G016.Coordinates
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

def q11EdgeS005G016082P03U : Rat := ((-627143921635275849 : Rat) / 42033854388074401250)
def q11EdgeS005G016082P03LogArgument : Rat := ((1936374381954706167954183003262322670801 : Rat) / 1766844914717841597161575905546001562500)
def q11EdgeS005G016082P03AtanArgument : Rat := ((-209047973878425283 : Rat) / 14666594971250000000)
theorem q11EdgeS005G016082P03U_exact : q11EdgeS005G016082X - pinnedEdge 3 = q11EdgeS005G016082P03U := by
  have hBridge1 : q11EdgeS005G016082X = N3.frac (102576060283644899729) (168135417552297605000) := by simp only [q11EdgeS005G016082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (168135417552297605000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (42033854388074401250 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((102576060283644899729 : Int) * 32 - (20 : Int) * 168135417552297605000) * (42033854388074401250 : Int) = (-627143921635275849 : Int) * 168135417552297605000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G016082X - pinnedEdge 3) = N3.frac (-627143921635275849) (42033854388074401250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G016082P03U = N3.frac (-627143921635275849) (42033854388074401250) := by simp only [q11EdgeS005G016082P03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (42033854388074401250 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (42033854388074401250 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-627143921635275849 : Int) * 42033854388074401250 = (-627143921635275849 : Int) * 42033854388074401250 := by decide +kernel
  have hBridge12 : (q11EdgeS005G016082X - pinnedEdge 3) = q11EdgeS005G016082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G016082P03LogArgument_exact : q11EdgeS005G016082P03U ^ 2 + q11EdgeS005G016082Y ^ 2 = q11EdgeS005G016082P03LogArgument := by
  have hBridge1 : q11EdgeS005G016082P03U = N3.frac (-627143921635275849) (42033854388074401250) := by simp only [q11EdgeS005G016082P03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (42033854388074401250 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (42033854388074401250 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1766844914717841597161575905546001562500 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-627143921635275849 : Int) * (-627143921635275849 : Int) * (1766844914717841597161575905546001562500 : Int) = (393309498444073015120503262322670801 : Int) * 42033854388074401250 * 42033854388074401250 := by decide +kernel
  have hBridge6 : (q11EdgeS005G016082P03U * q11EdgeS005G016082P03U) = N3.frac (393309498444073015120503262322670801) (1766844914717841597161575905546001562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082P03U ^ 2) = (q11EdgeS005G016082P03U * q11EdgeS005G016082P03U) := pow_two q11EdgeS005G016082P03U
  have hBridge8 : (q11EdgeS005G016082P03U ^ 2) = N3.frac (393309498444073015120503262322670801) (1766844914717841597161575905546001562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G016082Y = N3.frac (35199827931000000) (33627083510459521) := by simp only [q11EdgeS005G016082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (33627083510459521 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (33627083510459521 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1130780745419418622183408579549441 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (35199827931000000 : Int) * (35199827931000000 : Int) * (1130780745419418622183408579549441 : Int) = (1239027886372007740761000000000000 : Int) * 33627083510459521 * 33627083510459521 := by decide +kernel
  have hBridge14 : (q11EdgeS005G016082Y * q11EdgeS005G016082Y) = N3.frac (1239027886372007740761000000000000) (1130780745419418622183408579549441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G016082Y ^ 2) = (q11EdgeS005G016082Y * q11EdgeS005G016082Y) := pow_two q11EdgeS005G016082Y
  have hBridge16 : (q11EdgeS005G016082Y ^ 2) = N3.frac (1239027886372007740761000000000000) (1130780745419418622183408579549441) := hBridge15.trans hBridge14
  have hInt17 : (1766844914717841597161575905546001562500 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1130780745419418622183408579549441 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1766844914717841597161575905546001562500 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((393309498444073015120503262322670801 : Int) * 1130780745419418622183408579549441 + (1239027886372007740761000000000000 : Int) * 1766844914717841597161575905546001562500) * (1766844914717841597161575905546001562500 : Int) = (1936374381954706167954183003262322670801 : Int) * 1766844914717841597161575905546001562500 * 1130780745419418622183408579549441 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G016082P03U ^ 2) + (q11EdgeS005G016082Y ^ 2)) = N3.frac (1936374381954706167954183003262322670801) (1766844914717841597161575905546001562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G016082P03LogArgument = N3.frac (1936374381954706167954183003262322670801) (1766844914717841597161575905546001562500) := by simp only [q11EdgeS005G016082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1766844914717841597161575905546001562500 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1766844914717841597161575905546001562500 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1936374381954706167954183003262322670801 : Int) * 1766844914717841597161575905546001562500 = (1936374381954706167954183003262322670801 : Int) * 1766844914717841597161575905546001562500 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G016082P03U ^ 2) + (q11EdgeS005G016082Y ^ 2)) = q11EdgeS005G016082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G016082P03AtanArgument_exact : q11EdgeS005G016082P03U / q11EdgeS005G016082Y = q11EdgeS005G016082P03AtanArgument := by
  have hBridge1 : q11EdgeS005G016082P03U = N3.frac (-627143921635275849) (42033854388074401250) := by simp only [q11EdgeS005G016082P03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G016082Y = N3.frac (35199827931000000) (33627083510459521) := by simp only [q11EdgeS005G016082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (42033854388074401250 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (33627083510459521 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (14666594971250000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (35199827931000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-627143921635275849 : Int) * 33627083510459521 * (14666594971250000000 : Int) = (-209047973878425283 : Int) * 42033854388074401250 * (35199827931000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G016082P03U / q11EdgeS005G016082Y) = N3.frac (-209047973878425283) (14666594971250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G016082P03AtanArgument = N3.frac (-209047973878425283) (14666594971250000000) := by simp only [q11EdgeS005G016082P03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (14666594971250000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (14666594971250000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-209047973878425283 : Int) * 14666594971250000000 = (-209047973878425283 : Int) * 14666594971250000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G016082P03U / q11EdgeS005G016082Y) = q11EdgeS005G016082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G016082P03LogK : Int := 0
def q11EdgeS005G016082P03LogDown : Rat := ((602505101311 : Rat) / 549755813888)
def q11EdgeS005G016082P03LogUp : Rat := ((1205010202623 : Rat) / 1099511627776)
def q11EdgeS005G016082P03LogY : Rat := ((52749287423 : Rat) / 1152260915199)
theorem q11EdgeS005G016082P03LogK_exact : logRed q11EdgeS005G016082P03LogArgument = q11EdgeS005G016082P03LogK := by
  have hBridge1 : q11EdgeS005G016082P03LogArgument = N3.frac (1936374381954706167954183003262322670801) (1766844914717841597161575905546001562500) := by simp only [q11EdgeS005G016082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1766844914717841597161575905546001562500 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-692758689345671709910318010959405780799 : Int) * 1936374381954706167954183003262322670801 + (759229159136301576790756827833242066204 : Int) * 1766844914717841597161575905546001562500 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G016082P03LogArgument.num = (1936374381954706167954183003262322670801 : Int) ∧ q11EdgeS005G016082P03LogArgument.den = (1766844914717841597161575905546001562500 : Nat) := N3.canonical hInt2 (-692758689345671709910318010959405780799) (759229159136301576790756827833242066204) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 130 ≤ 1936374381954706167954183003262322670801 := by decide +kernel
  have hInt6 : (1936374381954706167954183003262322670801 : Nat) < 2 ^ (130 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 1936374381954706167954183003262322670801 = 130 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 130 ≤ 1766844914717841597161575905546001562500 := by decide +kernel
  have hInt9 : (1766844914717841597161575905546001562500 : Nat) < 2 ^ (130 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 1766844914717841597161575905546001562500 = 130 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (1766844914717841597161575905546001562500 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1766844914717841597161575905546001562500 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1936374381954706167954183003262322670801 : Int) * 1 * (1766844914717841597161575905546001562500 : Int) = (1936374381954706167954183003262322670801 : Int) * 1766844914717841597161575905546001562500 * (1 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G016082P03LogArgument / pow2z (0 : Int)) = N3.frac (1936374381954706167954183003262322670801) (1766844914717841597161575905546001562500) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (1766844914717841597161575905546001562500 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (1936374381954706167954183003262322670801 : Int) * 3 ≤ (4 : Int) * 1766844914717841597161575905546001562500 := by decide +kernel
  have hBridge42 : (q11EdgeS005G016082P03LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (1766844914717841597161575905546001562500 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 1766844914717841597161575905546001562500 ≤ (1936374381954706167954183003262322670801 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G016082P03LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (130 : Int) - 130 = 0 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G016082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G016082P03LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1936374381954706167954183003262322670801 : Int) - (Nat.log2 1766844914717841597161575905546001562500 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G016082P03LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS005G016082P03LogDown_exact : rdn (q11EdgeS005G016082P03LogArgument / pow2z q11EdgeS005G016082P03LogK) = q11EdgeS005G016082P03LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G016082P03LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G016082P03LogK]
  have hBridge8 : pow2z q11EdgeS005G016082P03LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G016082P03LogArgument = N3.frac (1936374381954706167954183003262322670801) (1766844914717841597161575905546001562500) := by simp only [q11EdgeS005G016082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1766844914717841597161575905546001562500 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1766844914717841597161575905546001562500 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1936374381954706167954183003262322670801 : Int) * 1 * (1766844914717841597161575905546001562500 : Int) = (1936374381954706167954183003262322670801 : Int) * 1766844914717841597161575905546001562500 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G016082P03LogArgument / pow2z q11EdgeS005G016082P03LogK) = N3.frac (1936374381954706167954183003262322670801) (1766844914717841597161575905546001562500) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1766844914717841597161575905546001562500 : Nat) := by decide +kernel
  have hInt17 : (1205010202622 : Int) * 1766844914717841597161575905546001562500 ≤ (1936374381954706167954183003262322670801 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (1936374381954706167954183003262322670801 : Int) * 1099511627776 < ((1205010202622 : Int)+1) * 1766844914717841597161575905546001562500 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G016082P03LogArgument / pow2z q11EdgeS005G016082P03LogK)) = N3.frac (1205010202622) 1099511627776 := root129_rdn_cert (1205010202622 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G016082P03LogDown = N3.frac (602505101311) (549755813888) := by simp only [q11EdgeS005G016082P03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1205010202622 : Int) * 549755813888 = (602505101311 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G016082P03LogArgument / pow2z q11EdgeS005G016082P03LogK)) = q11EdgeS005G016082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G016082P03LogUp_exact : rup (q11EdgeS005G016082P03LogArgument / pow2z q11EdgeS005G016082P03LogK) = q11EdgeS005G016082P03LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G016082P03LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G016082P03LogK]
  have hBridge8 : pow2z q11EdgeS005G016082P03LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G016082P03LogArgument = N3.frac (1936374381954706167954183003262322670801) (1766844914717841597161575905546001562500) := by simp only [q11EdgeS005G016082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1766844914717841597161575905546001562500 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1766844914717841597161575905546001562500 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1936374381954706167954183003262322670801 : Int) * 1 * (1766844914717841597161575905546001562500 : Int) = (1936374381954706167954183003262322670801 : Int) * 1766844914717841597161575905546001562500 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G016082P03LogArgument / pow2z q11EdgeS005G016082P03LogK) = N3.frac (1936374381954706167954183003262322670801) (1766844914717841597161575905546001562500) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1766844914717841597161575905546001562500 : Nat) := by decide +kernel
  have hInt17 : ((1205010202623 : Int)-1) * 1766844914717841597161575905546001562500 < (1936374381954706167954183003262322670801 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (1936374381954706167954183003262322670801 : Int) * 1099511627776 ≤ (1205010202623 : Int) * 1766844914717841597161575905546001562500 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G016082P03LogArgument / pow2z q11EdgeS005G016082P03LogK)) = N3.frac (1205010202623) 1099511627776 := root129_rup_cert (1205010202623 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G016082P03LogUp = N3.frac (1205010202623) (1099511627776) := by simp only [q11EdgeS005G016082P03LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1205010202623 : Int) * 1099511627776 = (1205010202623 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G016082P03LogArgument / pow2z q11EdgeS005G016082P03LogK)) = q11EdgeS005G016082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G016082P03LogY_exact : logCoordinate q11EdgeS005G016082P03LogDown = q11EdgeS005G016082P03LogY := by
  have hBridge1 : q11EdgeS005G016082P03LogDown = N3.frac (602505101311) (549755813888) := by simp only [q11EdgeS005G016082P03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((602505101311 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (52749287423 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G016082P03LogDown - (1 : Rat)) = N3.frac (52749287423) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((602505101311 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1152260915199 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G016082P03LogDown + (1 : Rat)) = N3.frac (1152260915199) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1152260915199 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1152260915199 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (52749287423 : Int) * 549755813888 * (1152260915199 : Int) = (52749287423 : Int) * 549755813888 * (1152260915199 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G016082P03LogDown - (1 : Rat)) / (q11EdgeS005G016082P03LogDown + (1 : Rat))) = N3.frac (52749287423) (1152260915199) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G016082P03LogDown = ((q11EdgeS005G016082P03LogDown - (1 : Rat)) / (q11EdgeS005G016082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G016082P03LogDown = N3.frac (52749287423) (1152260915199) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G016082P03LogY = N3.frac (52749287423) (1152260915199) := by simp only [q11EdgeS005G016082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1152260915199 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1152260915199 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (52749287423 : Int) * 1152260915199 = (52749287423 : Int) * 1152260915199 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G016082P03LogDown = q11EdgeS005G016082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G016082P03LogH0 : Rat := ((75692596679961706076544100132560699933570703339676772250141865795705192525053516704532717549746852890130930989688301831132 : Rat) / 75639690477513421874458719217076152810121520885410218521652496668518471547481739946030019789597030600555011722747173546685)
def q11EdgeS005G016082P03LogH1 : Rat := ((19013995858634239445454726331721697645245209212462286720538243878461090773977842596618864088160543 : Rat) / 56970244242759377873053068361843865136405974977078953727666122188480222680916497572948202252970685)
def q11EdgeS005G016082P03LogH2 : Rat := ((8594628330553658160034471234330336587121211386299748031130793402633292512 : Rat) / 42908805001582208170271122256297654515578802519407355812800922165901994685)
def q11EdgeS005G016082P03LogH3 : Rat := ((6474157915865839238955483112499355412847190054845 : Rat) / 45245229322620158184574633523926879958300344866159)
def q11EdgeS005G016082P03LogH4 : Rat := ((541844435909641339079036 : Rat) / 4868252461215869253768537)
def q11EdgeS005G016082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G016082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G016082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G016082P03LogP1 : Rat := ((2782487323634265980929 : Rat) / 1327705216695237069209601)
def q11EdgeS005G016082P03LogP2 : Rat := ((7742235706185380432092497860697826591703041 : Rat) / 1762801142439746422775635072360787530842870579201)
def q11EdgeS005G016082P03LogP3 : Rat := ((21542672709049410464996837013276512452743349542694113072537305089 : Rat) / 2340480272813574991105697577616235700849752864694946680698232118140108801)
def q11EdgeS005G016082P03LogP4 : Rat := ((59942213730131836437114856368249455440518168442259561245841636048072402690220728647681 : Rat) / 3107467867786875156711985547009665371076689544204306566963606664826193964413627140342629213798401)
def q11EdgeS005G016082P03LogP5 : Rat := ((166788449854667684995579415861898768261941867547316218561172651280164177681911123025922064819213521106075649 : Rat) / 4125801298773459374970475593658699244188446593749648282999227091010098448044458542510728352159838032757546093968027648001)
def q11EdgeS005G016082P03LogP6 : Rat := ((464086747449222265632655162388517194628536034061509891857032914888409674415378205989905553530878366445112016632142743574665297921 : Rat) / 5477847907429506417612825560570612782008753933247388937286199719252399619926310698709937552717439057386969599071912990989884213764971512117657601)
theorem q11EdgeS005G016082P03LogH6_exact : hsum (q11EdgeS005G016082P03LogY ^ 2) 6 0 = q11EdgeS005G016082P03LogH6 := by
  have hBridge1 : q11EdgeS005G016082P03LogY = N3.frac (52749287423) (1152260915199) := by simp only [q11EdgeS005G016082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1152260915199 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1152260915199 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1327705216695237069209601 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (52749287423 : Int) * (52749287423 : Int) * (1327705216695237069209601 : Int) = (2782487323634265980929 : Int) * 1152260915199 * 1152260915199 := by decide +kernel
  have hBridge6 : (q11EdgeS005G016082P03LogY * q11EdgeS005G016082P03LogY) = N3.frac (2782487323634265980929) (1327705216695237069209601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082P03LogY ^ 2) = (q11EdgeS005G016082P03LogY * q11EdgeS005G016082P03LogY) := pow_two q11EdgeS005G016082P03LogY
  have hBridge8 : (q11EdgeS005G016082P03LogY ^ 2) = N3.frac (2782487323634265980929) (1327705216695237069209601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G016082P03LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G016082P03LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G016082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G016082P03LogH5_exact : hsum (q11EdgeS005G016082P03LogY ^ 2) 5 1 = q11EdgeS005G016082P03LogH5 := by
  have hBridge1 : q11EdgeS005G016082P03LogY = N3.frac (52749287423) (1152260915199) := by simp only [q11EdgeS005G016082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1152260915199 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1152260915199 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1327705216695237069209601 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (52749287423 : Int) * (52749287423 : Int) * (1327705216695237069209601 : Int) = (2782487323634265980929 : Int) * 1152260915199 * 1152260915199 := by decide +kernel
  have hBridge6 : (q11EdgeS005G016082P03LogY * q11EdgeS005G016082P03LogY) = N3.frac (2782487323634265980929) (1327705216695237069209601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082P03LogY ^ 2) = (q11EdgeS005G016082P03LogY * q11EdgeS005G016082P03LogY) := pow_two q11EdgeS005G016082P03LogY
  have hBridge8 : (q11EdgeS005G016082P03LogY ^ 2) = N3.frac (2782487323634265980929) (1327705216695237069209601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G016082P03LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G016082P03LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G016082P03LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G016082P03LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1327705216695237069209601 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (2782487323634265980929 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1327705216695237069209601 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G016082P03LogY ^ 2) * q11EdgeS005G016082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G016082P03LogY ^ 2) * q11EdgeS005G016082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G016082P03LogY ^ 2) * q11EdgeS005G016082P03LogH6)) = q11EdgeS005G016082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G016082P03LogY ^ 2) 5 0 q11EdgeS005G016082P03LogH6 q11EdgeS005G016082P03LogH5 q11EdgeS005G016082P03LogH6_exact hBridge32
theorem q11EdgeS005G016082P03LogH4_exact : hsum (q11EdgeS005G016082P03LogY ^ 2) 4 2 = q11EdgeS005G016082P03LogH4 := by
  have hBridge1 : q11EdgeS005G016082P03LogY = N3.frac (52749287423) (1152260915199) := by simp only [q11EdgeS005G016082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1152260915199 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1152260915199 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1327705216695237069209601 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (52749287423 : Int) * (52749287423 : Int) * (1327705216695237069209601 : Int) = (2782487323634265980929 : Int) * 1152260915199 * 1152260915199 := by decide +kernel
  have hBridge6 : (q11EdgeS005G016082P03LogY * q11EdgeS005G016082P03LogY) = N3.frac (2782487323634265980929) (1327705216695237069209601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082P03LogY ^ 2) = (q11EdgeS005G016082P03LogY * q11EdgeS005G016082P03LogY) := pow_two q11EdgeS005G016082P03LogY
  have hBridge8 : (q11EdgeS005G016082P03LogY ^ 2) = N3.frac (2782487323634265980929) (1327705216695237069209601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G016082P03LogH4 = N3.frac (541844435909641339079036) (4868252461215869253768537) := by simp only [q11EdgeS005G016082P03LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G016082P03LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G016082P03LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1327705216695237069209601 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (14604757383647607761305611 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (2782487323634265980929 : Int) * (1 : Int) * (14604757383647607761305611 : Int) = (2782487323634265980929 : Int) * 1327705216695237069209601 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G016082P03LogY ^ 2) * q11EdgeS005G016082P03LogH5) = N3.frac (2782487323634265980929) (14604757383647607761305611) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (14604757383647607761305611 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (4868252461215869253768537 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 14604757383647607761305611 + (2782487323634265980929 : Int) * 9) * (4868252461215869253768537 : Int) = (541844435909641339079036 : Int) * 9 * 14604757383647607761305611 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G016082P03LogY ^ 2) * q11EdgeS005G016082P03LogH5)) = N3.frac (541844435909641339079036) (4868252461215869253768537) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4868252461215869253768537 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (4868252461215869253768537 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (541844435909641339079036 : Int) * 4868252461215869253768537 = (541844435909641339079036 : Int) * 4868252461215869253768537 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G016082P03LogY ^ 2) * q11EdgeS005G016082P03LogH5)) = q11EdgeS005G016082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G016082P03LogY ^ 2) 4 1 q11EdgeS005G016082P03LogH5 q11EdgeS005G016082P03LogH4 q11EdgeS005G016082P03LogH5_exact hBridge32
theorem q11EdgeS005G016082P03LogH3_exact : hsum (q11EdgeS005G016082P03LogY ^ 2) 3 3 = q11EdgeS005G016082P03LogH3 := by
  have hBridge1 : q11EdgeS005G016082P03LogY = N3.frac (52749287423) (1152260915199) := by simp only [q11EdgeS005G016082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1152260915199 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1152260915199 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1327705216695237069209601 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (52749287423 : Int) * (52749287423 : Int) * (1327705216695237069209601 : Int) = (2782487323634265980929 : Int) * 1152260915199 * 1152260915199 := by decide +kernel
  have hBridge6 : (q11EdgeS005G016082P03LogY * q11EdgeS005G016082P03LogY) = N3.frac (2782487323634265980929) (1327705216695237069209601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082P03LogY ^ 2) = (q11EdgeS005G016082P03LogY * q11EdgeS005G016082P03LogY) := pow_two q11EdgeS005G016082P03LogY
  have hBridge8 : (q11EdgeS005G016082P03LogY ^ 2) = N3.frac (2782487323634265980929) (1327705216695237069209601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G016082P03LogH3 = N3.frac (6474157915865839238955483112499355412847190054845) (45245229322620158184574633523926879958300344866159) := by simp only [q11EdgeS005G016082P03LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G016082P03LogH4 = N3.frac (541844435909641339079036) (4868252461215869253768537) := by simp only [q11EdgeS005G016082P03LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1327705216695237069209601 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (4868252461215869253768537 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (6463604188945736883510661931989554279757192123737 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (2782487323634265980929 : Int) * (541844435909641339079036 : Int) * (6463604188945736883510661931989554279757192123737 : Int) = (1507675274300336492117311501400161869999704444 : Int) * 1327705216695237069209601 * 4868252461215869253768537 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G016082P03LogY ^ 2) * q11EdgeS005G016082P03LogH4) = N3.frac (1507675274300336492117311501400161869999704444) (6463604188945736883510661931989554279757192123737) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (6463604188945736883510661931989554279757192123737 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (45245229322620158184574633523926879958300344866159 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 6463604188945736883510661931989554279757192123737 + (1507675274300336492117311501400161869999704444 : Int) * 7) * (45245229322620158184574633523926879958300344866159 : Int) = (6474157915865839238955483112499355412847190054845 : Int) * 7 * 6463604188945736883510661931989554279757192123737 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G016082P03LogY ^ 2) * q11EdgeS005G016082P03LogH4)) = N3.frac (6474157915865839238955483112499355412847190054845) (45245229322620158184574633523926879958300344866159) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (45245229322620158184574633523926879958300344866159 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (45245229322620158184574633523926879958300344866159 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (6474157915865839238955483112499355412847190054845 : Int) * 45245229322620158184574633523926879958300344866159 = (6474157915865839238955483112499355412847190054845 : Int) * 45245229322620158184574633523926879958300344866159 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G016082P03LogY ^ 2) * q11EdgeS005G016082P03LogH4)) = q11EdgeS005G016082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G016082P03LogY ^ 2) 3 2 q11EdgeS005G016082P03LogH4 q11EdgeS005G016082P03LogH3 q11EdgeS005G016082P03LogH4_exact hBridge32
theorem q11EdgeS005G016082P03LogH2_exact : hsum (q11EdgeS005G016082P03LogY ^ 2) 2 4 = q11EdgeS005G016082P03LogH2 := by
  have hBridge1 : q11EdgeS005G016082P03LogY = N3.frac (52749287423) (1152260915199) := by simp only [q11EdgeS005G016082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1152260915199 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1152260915199 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1327705216695237069209601 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (52749287423 : Int) * (52749287423 : Int) * (1327705216695237069209601 : Int) = (2782487323634265980929 : Int) * 1152260915199 * 1152260915199 := by decide +kernel
  have hBridge6 : (q11EdgeS005G016082P03LogY * q11EdgeS005G016082P03LogY) = N3.frac (2782487323634265980929) (1327705216695237069209601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082P03LogY ^ 2) = (q11EdgeS005G016082P03LogY * q11EdgeS005G016082P03LogY) := pow_two q11EdgeS005G016082P03LogY
  have hBridge8 : (q11EdgeS005G016082P03LogY ^ 2) = N3.frac (2782487323634265980929) (1327705216695237069209601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G016082P03LogH2 = N3.frac (8594628330553658160034471234330336587121211386299748031130793402633292512) (42908805001582208170271122256297654515578802519407355812800922165901994685) := by simp only [q11EdgeS005G016082P03LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G016082P03LogH3 = N3.frac (6474157915865839238955483112499355412847190054845) (45245229322620158184574633523926879958300344866159) := by simp only [q11EdgeS005G016082P03LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1327705216695237069209601 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (45245229322620158184574633523926879958300344866159 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (8581761000316441634054224451259530903115760503881471162560184433180398937 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (2782487323634265980929 : Int) * (6474157915865839238955483112499355412847190054845 : Int) * (8581761000316441634054224451259530903115760503881471162560184433180398937 : Int) = (2573466047443305196049356614161136801090176483655373714121793890578715 : Int) * 1327705216695237069209601 * 45245229322620158184574633523926879958300344866159 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G016082P03LogY ^ 2) * q11EdgeS005G016082P03LogH3) = N3.frac (2573466047443305196049356614161136801090176483655373714121793890578715) (8581761000316441634054224451259530903115760503881471162560184433180398937) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (8581761000316441634054224451259530903115760503881471162560184433180398937 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (42908805001582208170271122256297654515578802519407355812800922165901994685 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 8581761000316441634054224451259530903115760503881471162560184433180398937 + (2573466047443305196049356614161136801090176483655373714121793890578715 : Int) * 5) * (42908805001582208170271122256297654515578802519407355812800922165901994685 : Int) = (8594628330553658160034471234330336587121211386299748031130793402633292512 : Int) * 5 * 8581761000316441634054224451259530903115760503881471162560184433180398937 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G016082P03LogY ^ 2) * q11EdgeS005G016082P03LogH3)) = N3.frac (8594628330553658160034471234330336587121211386299748031130793402633292512) (42908805001582208170271122256297654515578802519407355812800922165901994685) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (42908805001582208170271122256297654515578802519407355812800922165901994685 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (42908805001582208170271122256297654515578802519407355812800922165901994685 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8594628330553658160034471234330336587121211386299748031130793402633292512 : Int) * 42908805001582208170271122256297654515578802519407355812800922165901994685 = (8594628330553658160034471234330336587121211386299748031130793402633292512 : Int) * 42908805001582208170271122256297654515578802519407355812800922165901994685 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G016082P03LogY ^ 2) * q11EdgeS005G016082P03LogH3)) = q11EdgeS005G016082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G016082P03LogY ^ 2) 2 3 q11EdgeS005G016082P03LogH3 q11EdgeS005G016082P03LogH2 q11EdgeS005G016082P03LogH3_exact hBridge32
theorem q11EdgeS005G016082P03LogH1_exact : hsum (q11EdgeS005G016082P03LogY ^ 2) 1 5 = q11EdgeS005G016082P03LogH1 := by
  have hBridge1 : q11EdgeS005G016082P03LogY = N3.frac (52749287423) (1152260915199) := by simp only [q11EdgeS005G016082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1152260915199 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1152260915199 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1327705216695237069209601 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (52749287423 : Int) * (52749287423 : Int) * (1327705216695237069209601 : Int) = (2782487323634265980929 : Int) * 1152260915199 * 1152260915199 := by decide +kernel
  have hBridge6 : (q11EdgeS005G016082P03LogY * q11EdgeS005G016082P03LogY) = N3.frac (2782487323634265980929) (1327705216695237069209601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082P03LogY ^ 2) = (q11EdgeS005G016082P03LogY * q11EdgeS005G016082P03LogY) := pow_two q11EdgeS005G016082P03LogY
  have hBridge8 : (q11EdgeS005G016082P03LogY ^ 2) = N3.frac (2782487323634265980929) (1327705216695237069209601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G016082P03LogH1 = N3.frac (19013995858634239445454726331721697645245209212462286720538243878461090773977842596618864088160543) (56970244242759377873053068361843865136405974977078953727666122188480222680916497572948202252970685) := by simp only [q11EdgeS005G016082P03LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G016082P03LogH2 = N3.frac (8594628330553658160034471234330336587121211386299748031130793402633292512) (42908805001582208170271122256297654515578802519407355812800922165901994685) := by simp only [q11EdgeS005G016082P03LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1327705216695237069209601 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (42908805001582208170271122256297654515578802519407355812800922165901994685 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (56970244242759377873053068361843865136405974977078953727666122188480222680916497572948202252970685 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (2782487323634265980929 : Int) * (8594628330553658160034471234330336587121211386299748031130793402633292512 : Int) * (56970244242759377873053068361843865136405974977078953727666122188480222680916497572948202252970685 : Int) = (23914444381113487770370211107075933109884220102635477982869815634349880339010072302796670503648 : Int) * 1327705216695237069209601 * 42908805001582208170271122256297654515578802519407355812800922165901994685 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G016082P03LogY ^ 2) * q11EdgeS005G016082P03LogH2) = N3.frac (23914444381113487770370211107075933109884220102635477982869815634349880339010072302796670503648) (56970244242759377873053068361843865136405974977078953727666122188480222680916497572948202252970685) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (56970244242759377873053068361843865136405974977078953727666122188480222680916497572948202252970685 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (56970244242759377873053068361843865136405974977078953727666122188480222680916497572948202252970685 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 56970244242759377873053068361843865136405974977078953727666122188480222680916497572948202252970685 + (23914444381113487770370211107075933109884220102635477982869815634349880339010072302796670503648 : Int) * 3) * (56970244242759377873053068361843865136405974977078953727666122188480222680916497572948202252970685 : Int) = (19013995858634239445454726331721697645245209212462286720538243878461090773977842596618864088160543 : Int) * 3 * 56970244242759377873053068361843865136405974977078953727666122188480222680916497572948202252970685 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G016082P03LogY ^ 2) * q11EdgeS005G016082P03LogH2)) = N3.frac (19013995858634239445454726331721697645245209212462286720538243878461090773977842596618864088160543) (56970244242759377873053068361843865136405974977078953727666122188480222680916497572948202252970685) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (56970244242759377873053068361843865136405974977078953727666122188480222680916497572948202252970685 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (56970244242759377873053068361843865136405974977078953727666122188480222680916497572948202252970685 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (19013995858634239445454726331721697645245209212462286720538243878461090773977842596618864088160543 : Int) * 56970244242759377873053068361843865136405974977078953727666122188480222680916497572948202252970685 = (19013995858634239445454726331721697645245209212462286720538243878461090773977842596618864088160543 : Int) * 56970244242759377873053068361843865136405974977078953727666122188480222680916497572948202252970685 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G016082P03LogY ^ 2) * q11EdgeS005G016082P03LogH2)) = q11EdgeS005G016082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G016082P03LogY ^ 2) 1 4 q11EdgeS005G016082P03LogH2 q11EdgeS005G016082P03LogH1 q11EdgeS005G016082P03LogH2_exact hBridge32
theorem q11EdgeS005G016082P03LogH0_exact : hsum (q11EdgeS005G016082P03LogY ^ 2) 0 6 = q11EdgeS005G016082P03LogH0 := by
  have hBridge1 : q11EdgeS005G016082P03LogY = N3.frac (52749287423) (1152260915199) := by simp only [q11EdgeS005G016082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1152260915199 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1152260915199 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1327705216695237069209601 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (52749287423 : Int) * (52749287423 : Int) * (1327705216695237069209601 : Int) = (2782487323634265980929 : Int) * 1152260915199 * 1152260915199 := by decide +kernel
  have hBridge6 : (q11EdgeS005G016082P03LogY * q11EdgeS005G016082P03LogY) = N3.frac (2782487323634265980929) (1327705216695237069209601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082P03LogY ^ 2) = (q11EdgeS005G016082P03LogY * q11EdgeS005G016082P03LogY) := pow_two q11EdgeS005G016082P03LogY
  have hBridge8 : (q11EdgeS005G016082P03LogY ^ 2) = N3.frac (2782487323634265980929) (1327705216695237069209601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G016082P03LogH0 = N3.frac (75692596679961706076544100132560699933570703339676772250141865795705192525053516704532717549746852890130930989688301831132) (75639690477513421874458719217076152810121520885410218521652496668518471547481739946030019789597030600555011722747173546685) := by simp only [q11EdgeS005G016082P03LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G016082P03LogH1 = N3.frac (19013995858634239445454726331721697645245209212462286720538243878461090773977842596618864088160543) (56970244242759377873053068361843865136405974977078953727666122188480222680916497572948202252970685) := by simp only [q11EdgeS005G016082P03LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1327705216695237069209601 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (56970244242759377873053068361843865136405974977078953727666122188480222680916497572948202252970685 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (75639690477513421874458719217076152810121520885410218521652496668518471547481739946030019789597030600555011722747173546685 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (2782487323634265980929 : Int) * (19013995858634239445454726331721697645245209212462286720538243878461090773977842596618864088160543 : Int) * (75639690477513421874458719217076152810121520885410218521652496668518471547481739946030019789597030600555011722747173546685 : Int) = (52906202448284202085380915484547123449182454266553728489369127186720977571776758502697760149822289575919266941128284447 : Int) * 1327705216695237069209601 * 56970244242759377873053068361843865136405974977078953727666122188480222680916497572948202252970685 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G016082P03LogY ^ 2) * q11EdgeS005G016082P03LogH1) = N3.frac (52906202448284202085380915484547123449182454266553728489369127186720977571776758502697760149822289575919266941128284447) (75639690477513421874458719217076152810121520885410218521652496668518471547481739946030019789597030600555011722747173546685) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (75639690477513421874458719217076152810121520885410218521652496668518471547481739946030019789597030600555011722747173546685 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (75639690477513421874458719217076152810121520885410218521652496668518471547481739946030019789597030600555011722747173546685 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 75639690477513421874458719217076152810121520885410218521652496668518471547481739946030019789597030600555011722747173546685 + (52906202448284202085380915484547123449182454266553728489369127186720977571776758502697760149822289575919266941128284447 : Int) * 1) * (75639690477513421874458719217076152810121520885410218521652496668518471547481739946030019789597030600555011722747173546685 : Int) = (75692596679961706076544100132560699933570703339676772250141865795705192525053516704532717549746852890130930989688301831132 : Int) * 1 * 75639690477513421874458719217076152810121520885410218521652496668518471547481739946030019789597030600555011722747173546685 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G016082P03LogY ^ 2) * q11EdgeS005G016082P03LogH1)) = N3.frac (75692596679961706076544100132560699933570703339676772250141865795705192525053516704532717549746852890130930989688301831132) (75639690477513421874458719217076152810121520885410218521652496668518471547481739946030019789597030600555011722747173546685) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (75639690477513421874458719217076152810121520885410218521652496668518471547481739946030019789597030600555011722747173546685 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (75639690477513421874458719217076152810121520885410218521652496668518471547481739946030019789597030600555011722747173546685 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (75692596679961706076544100132560699933570703339676772250141865795705192525053516704532717549746852890130930989688301831132 : Int) * 75639690477513421874458719217076152810121520885410218521652496668518471547481739946030019789597030600555011722747173546685 = (75692596679961706076544100132560699933570703339676772250141865795705192525053516704532717549746852890130930989688301831132 : Int) * 75639690477513421874458719217076152810121520885410218521652496668518471547481739946030019789597030600555011722747173546685 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G016082P03LogY ^ 2) * q11EdgeS005G016082P03LogH1)) = q11EdgeS005G016082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G016082P03LogY ^ 2) 0 5 q11EdgeS005G016082P03LogH1 q11EdgeS005G016082P03LogH0 q11EdgeS005G016082P03LogH1_exact hBridge32
theorem q11EdgeS005G016082P03LogP0_exact : (q11EdgeS005G016082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G016082P03LogP0 := by
  have hBridge1 : q11EdgeS005G016082P03LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G016082P03LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G016082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G016082P03LogP1_exact : (q11EdgeS005G016082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G016082P03LogP1 := by
  have hBridge1 : q11EdgeS005G016082P03LogP1 = N3.frac (2782487323634265980929) (1327705216695237069209601) := by simp only [q11EdgeS005G016082P03LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G016082P03LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G016082P03LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G016082P03LogY = N3.frac (52749287423) (1152260915199) := by simp only [q11EdgeS005G016082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1152260915199 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1152260915199 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1327705216695237069209601 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (52749287423 : Int) * (52749287423 : Int) * (1327705216695237069209601 : Int) = (2782487323634265980929 : Int) * 1152260915199 * 1152260915199 := by decide +kernel
  have hBridge8 : (q11EdgeS005G016082P03LogY * q11EdgeS005G016082P03LogY) = N3.frac (2782487323634265980929) (1327705216695237069209601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G016082P03LogY ^ 2) = (q11EdgeS005G016082P03LogY * q11EdgeS005G016082P03LogY) := pow_two q11EdgeS005G016082P03LogY
  have hBridge10 : (q11EdgeS005G016082P03LogY ^ 2) = N3.frac (2782487323634265980929) (1327705216695237069209601) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1327705216695237069209601 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1327705216695237069209601 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (2782487323634265980929 : Int) * (1327705216695237069209601 : Int) = (2782487323634265980929 : Int) * 1 * 1327705216695237069209601 := by decide +kernel
  have hBridge15 : (q11EdgeS005G016082P03LogP0 * (q11EdgeS005G016082P03LogY ^ 2)) = N3.frac (2782487323634265980929) (1327705216695237069209601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1327705216695237069209601 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1327705216695237069209601 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2782487323634265980929 : Int) * 1327705216695237069209601 = (2782487323634265980929 : Int) * 1327705216695237069209601 := by decide +kernel
  have hBridge19 : (q11EdgeS005G016082P03LogP0 * (q11EdgeS005G016082P03LogY ^ 2)) = q11EdgeS005G016082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G016082P03LogY ^ 2) 0 q11EdgeS005G016082P03LogP0 q11EdgeS005G016082P03LogP1 q11EdgeS005G016082P03LogP0_exact hBridge19
theorem q11EdgeS005G016082P03LogP2_exact : (q11EdgeS005G016082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G016082P03LogP2 := by
  have hBridge1 : q11EdgeS005G016082P03LogP2 = N3.frac (7742235706185380432092497860697826591703041) (1762801142439746422775635072360787530842870579201) := by simp only [q11EdgeS005G016082P03LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G016082P03LogP1 = N3.frac (2782487323634265980929) (1327705216695237069209601) := by simp only [q11EdgeS005G016082P03LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G016082P03LogY = N3.frac (52749287423) (1152260915199) := by simp only [q11EdgeS005G016082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1152260915199 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1152260915199 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1327705216695237069209601 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (52749287423 : Int) * (52749287423 : Int) * (1327705216695237069209601 : Int) = (2782487323634265980929 : Int) * 1152260915199 * 1152260915199 := by decide +kernel
  have hBridge8 : (q11EdgeS005G016082P03LogY * q11EdgeS005G016082P03LogY) = N3.frac (2782487323634265980929) (1327705216695237069209601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G016082P03LogY ^ 2) = (q11EdgeS005G016082P03LogY * q11EdgeS005G016082P03LogY) := pow_two q11EdgeS005G016082P03LogY
  have hBridge10 : (q11EdgeS005G016082P03LogY ^ 2) = N3.frac (2782487323634265980929) (1327705216695237069209601) := hBridge9.trans hBridge8
  have hInt11 : (1327705216695237069209601 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1327705216695237069209601 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1762801142439746422775635072360787530842870579201 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2782487323634265980929 : Int) * (2782487323634265980929 : Int) * (1762801142439746422775635072360787530842870579201 : Int) = (7742235706185380432092497860697826591703041 : Int) * 1327705216695237069209601 * 1327705216695237069209601 := by decide +kernel
  have hBridge15 : (q11EdgeS005G016082P03LogP1 * (q11EdgeS005G016082P03LogY ^ 2)) = N3.frac (7742235706185380432092497860697826591703041) (1762801142439746422775635072360787530842870579201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1762801142439746422775635072360787530842870579201 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1762801142439746422775635072360787530842870579201 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (7742235706185380432092497860697826591703041 : Int) * 1762801142439746422775635072360787530842870579201 = (7742235706185380432092497860697826591703041 : Int) * 1762801142439746422775635072360787530842870579201 := by decide +kernel
  have hBridge19 : (q11EdgeS005G016082P03LogP1 * (q11EdgeS005G016082P03LogY ^ 2)) = q11EdgeS005G016082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G016082P03LogY ^ 2) 1 q11EdgeS005G016082P03LogP1 q11EdgeS005G016082P03LogP2 q11EdgeS005G016082P03LogP1_exact hBridge19
theorem q11EdgeS005G016082P03LogP3_exact : (q11EdgeS005G016082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G016082P03LogP3 := by
  have hBridge1 : q11EdgeS005G016082P03LogP3 = N3.frac (21542672709049410464996837013276512452743349542694113072537305089) (2340480272813574991105697577616235700849752864694946680698232118140108801) := by simp only [q11EdgeS005G016082P03LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G016082P03LogP2 = N3.frac (7742235706185380432092497860697826591703041) (1762801142439746422775635072360787530842870579201) := by simp only [q11EdgeS005G016082P03LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G016082P03LogY = N3.frac (52749287423) (1152260915199) := by simp only [q11EdgeS005G016082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1152260915199 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1152260915199 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1327705216695237069209601 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (52749287423 : Int) * (52749287423 : Int) * (1327705216695237069209601 : Int) = (2782487323634265980929 : Int) * 1152260915199 * 1152260915199 := by decide +kernel
  have hBridge8 : (q11EdgeS005G016082P03LogY * q11EdgeS005G016082P03LogY) = N3.frac (2782487323634265980929) (1327705216695237069209601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G016082P03LogY ^ 2) = (q11EdgeS005G016082P03LogY * q11EdgeS005G016082P03LogY) := pow_two q11EdgeS005G016082P03LogY
  have hBridge10 : (q11EdgeS005G016082P03LogY ^ 2) = N3.frac (2782487323634265980929) (1327705216695237069209601) := hBridge9.trans hBridge8
  have hInt11 : (1762801142439746422775635072360787530842870579201 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1327705216695237069209601 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2340480272813574991105697577616235700849752864694946680698232118140108801 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7742235706185380432092497860697826591703041 : Int) * (2782487323634265980929 : Int) * (2340480272813574991105697577616235700849752864694946680698232118140108801 : Int) = (21542672709049410464996837013276512452743349542694113072537305089 : Int) * 1762801142439746422775635072360787530842870579201 * 1327705216695237069209601 := by decide +kernel
  have hBridge15 : (q11EdgeS005G016082P03LogP2 * (q11EdgeS005G016082P03LogY ^ 2)) = N3.frac (21542672709049410464996837013276512452743349542694113072537305089) (2340480272813574991105697577616235700849752864694946680698232118140108801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2340480272813574991105697577616235700849752864694946680698232118140108801 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2340480272813574991105697577616235700849752864694946680698232118140108801 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (21542672709049410464996837013276512452743349542694113072537305089 : Int) * 2340480272813574991105697577616235700849752864694946680698232118140108801 = (21542672709049410464996837013276512452743349542694113072537305089 : Int) * 2340480272813574991105697577616235700849752864694946680698232118140108801 := by decide +kernel
  have hBridge19 : (q11EdgeS005G016082P03LogP2 * (q11EdgeS005G016082P03LogY ^ 2)) = q11EdgeS005G016082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G016082P03LogY ^ 2) 2 q11EdgeS005G016082P03LogP2 q11EdgeS005G016082P03LogP3 q11EdgeS005G016082P03LogP2_exact hBridge19
theorem q11EdgeS005G016082P03LogP4_exact : (q11EdgeS005G016082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G016082P03LogP4 := by
  have hBridge1 : q11EdgeS005G016082P03LogP4 = N3.frac (59942213730131836437114856368249455440518168442259561245841636048072402690220728647681) (3107467867786875156711985547009665371076689544204306566963606664826193964413627140342629213798401) := by simp only [q11EdgeS005G016082P03LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G016082P03LogP3 = N3.frac (21542672709049410464996837013276512452743349542694113072537305089) (2340480272813574991105697577616235700849752864694946680698232118140108801) := by simp only [q11EdgeS005G016082P03LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G016082P03LogY = N3.frac (52749287423) (1152260915199) := by simp only [q11EdgeS005G016082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1152260915199 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1152260915199 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1327705216695237069209601 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (52749287423 : Int) * (52749287423 : Int) * (1327705216695237069209601 : Int) = (2782487323634265980929 : Int) * 1152260915199 * 1152260915199 := by decide +kernel
  have hBridge8 : (q11EdgeS005G016082P03LogY * q11EdgeS005G016082P03LogY) = N3.frac (2782487323634265980929) (1327705216695237069209601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G016082P03LogY ^ 2) = (q11EdgeS005G016082P03LogY * q11EdgeS005G016082P03LogY) := pow_two q11EdgeS005G016082P03LogY
  have hBridge10 : (q11EdgeS005G016082P03LogY ^ 2) = N3.frac (2782487323634265980929) (1327705216695237069209601) := hBridge9.trans hBridge8
  have hInt11 : (2340480272813574991105697577616235700849752864694946680698232118140108801 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1327705216695237069209601 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3107467867786875156711985547009665371076689544204306566963606664826193964413627140342629213798401 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (21542672709049410464996837013276512452743349542694113072537305089 : Int) * (2782487323634265980929 : Int) * (3107467867786875156711985547009665371076689544204306566963606664826193964413627140342629213798401 : Int) = (59942213730131836437114856368249455440518168442259561245841636048072402690220728647681 : Int) * 2340480272813574991105697577616235700849752864694946680698232118140108801 * 1327705216695237069209601 := by decide +kernel
  have hBridge15 : (q11EdgeS005G016082P03LogP3 * (q11EdgeS005G016082P03LogY ^ 2)) = N3.frac (59942213730131836437114856368249455440518168442259561245841636048072402690220728647681) (3107467867786875156711985547009665371076689544204306566963606664826193964413627140342629213798401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3107467867786875156711985547009665371076689544204306566963606664826193964413627140342629213798401 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3107467867786875156711985547009665371076689544204306566963606664826193964413627140342629213798401 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (59942213730131836437114856368249455440518168442259561245841636048072402690220728647681 : Int) * 3107467867786875156711985547009665371076689544204306566963606664826193964413627140342629213798401 = (59942213730131836437114856368249455440518168442259561245841636048072402690220728647681 : Int) * 3107467867786875156711985547009665371076689544204306566963606664826193964413627140342629213798401 := by decide +kernel
  have hBridge19 : (q11EdgeS005G016082P03LogP3 * (q11EdgeS005G016082P03LogY ^ 2)) = q11EdgeS005G016082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G016082P03LogY ^ 2) 3 q11EdgeS005G016082P03LogP3 q11EdgeS005G016082P03LogP4 q11EdgeS005G016082P03LogP3_exact hBridge19
theorem q11EdgeS005G016082P03LogP5_exact : (q11EdgeS005G016082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G016082P03LogP5 := by
  have hBridge1 : q11EdgeS005G016082P03LogP5 = N3.frac (166788449854667684995579415861898768261941867547316218561172651280164177681911123025922064819213521106075649) (4125801298773459374970475593658699244188446593749648282999227091010098448044458542510728352159838032757546093968027648001) := by simp only [q11EdgeS005G016082P03LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G016082P03LogP4 = N3.frac (59942213730131836437114856368249455440518168442259561245841636048072402690220728647681) (3107467867786875156711985547009665371076689544204306566963606664826193964413627140342629213798401) := by simp only [q11EdgeS005G016082P03LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G016082P03LogY = N3.frac (52749287423) (1152260915199) := by simp only [q11EdgeS005G016082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1152260915199 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1152260915199 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1327705216695237069209601 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (52749287423 : Int) * (52749287423 : Int) * (1327705216695237069209601 : Int) = (2782487323634265980929 : Int) * 1152260915199 * 1152260915199 := by decide +kernel
  have hBridge8 : (q11EdgeS005G016082P03LogY * q11EdgeS005G016082P03LogY) = N3.frac (2782487323634265980929) (1327705216695237069209601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G016082P03LogY ^ 2) = (q11EdgeS005G016082P03LogY * q11EdgeS005G016082P03LogY) := pow_two q11EdgeS005G016082P03LogY
  have hBridge10 : (q11EdgeS005G016082P03LogY ^ 2) = N3.frac (2782487323634265980929) (1327705216695237069209601) := hBridge9.trans hBridge8
  have hInt11 : (3107467867786875156711985547009665371076689544204306566963606664826193964413627140342629213798401 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1327705216695237069209601 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4125801298773459374970475593658699244188446593749648282999227091010098448044458542510728352159838032757546093968027648001 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (59942213730131836437114856368249455440518168442259561245841636048072402690220728647681 : Int) * (2782487323634265980929 : Int) * (4125801298773459374970475593658699244188446593749648282999227091010098448044458542510728352159838032757546093968027648001 : Int) = (166788449854667684995579415861898768261941867547316218561172651280164177681911123025922064819213521106075649 : Int) * 3107467867786875156711985547009665371076689544204306566963606664826193964413627140342629213798401 * 1327705216695237069209601 := by decide +kernel
  have hBridge15 : (q11EdgeS005G016082P03LogP4 * (q11EdgeS005G016082P03LogY ^ 2)) = N3.frac (166788449854667684995579415861898768261941867547316218561172651280164177681911123025922064819213521106075649) (4125801298773459374970475593658699244188446593749648282999227091010098448044458542510728352159838032757546093968027648001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4125801298773459374970475593658699244188446593749648282999227091010098448044458542510728352159838032757546093968027648001 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4125801298773459374970475593658699244188446593749648282999227091010098448044458542510728352159838032757546093968027648001 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (166788449854667684995579415861898768261941867547316218561172651280164177681911123025922064819213521106075649 : Int) * 4125801298773459374970475593658699244188446593749648282999227091010098448044458542510728352159838032757546093968027648001 = (166788449854667684995579415861898768261941867547316218561172651280164177681911123025922064819213521106075649 : Int) * 4125801298773459374970475593658699244188446593749648282999227091010098448044458542510728352159838032757546093968027648001 := by decide +kernel
  have hBridge19 : (q11EdgeS005G016082P03LogP4 * (q11EdgeS005G016082P03LogY ^ 2)) = q11EdgeS005G016082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G016082P03LogY ^ 2) 4 q11EdgeS005G016082P03LogP4 q11EdgeS005G016082P03LogP5 q11EdgeS005G016082P03LogP4_exact hBridge19
theorem q11EdgeS005G016082P03LogP6_exact : (q11EdgeS005G016082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G016082P03LogP6 := by
  have hBridge1 : q11EdgeS005G016082P03LogP6 = N3.frac (464086747449222265632655162388517194628536034061509891857032914888409674415378205989905553530878366445112016632142743574665297921) (5477847907429506417612825560570612782008753933247388937286199719252399619926310698709937552717439057386969599071912990989884213764971512117657601) := by simp only [q11EdgeS005G016082P03LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G016082P03LogP5 = N3.frac (166788449854667684995579415861898768261941867547316218561172651280164177681911123025922064819213521106075649) (4125801298773459374970475593658699244188446593749648282999227091010098448044458542510728352159838032757546093968027648001) := by simp only [q11EdgeS005G016082P03LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G016082P03LogY = N3.frac (52749287423) (1152260915199) := by simp only [q11EdgeS005G016082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1152260915199 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1152260915199 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1327705216695237069209601 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (52749287423 : Int) * (52749287423 : Int) * (1327705216695237069209601 : Int) = (2782487323634265980929 : Int) * 1152260915199 * 1152260915199 := by decide +kernel
  have hBridge8 : (q11EdgeS005G016082P03LogY * q11EdgeS005G016082P03LogY) = N3.frac (2782487323634265980929) (1327705216695237069209601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G016082P03LogY ^ 2) = (q11EdgeS005G016082P03LogY * q11EdgeS005G016082P03LogY) := pow_two q11EdgeS005G016082P03LogY
  have hBridge10 : (q11EdgeS005G016082P03LogY ^ 2) = N3.frac (2782487323634265980929) (1327705216695237069209601) := hBridge9.trans hBridge8
  have hInt11 : (4125801298773459374970475593658699244188446593749648282999227091010098448044458542510728352159838032757546093968027648001 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1327705216695237069209601 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (5477847907429506417612825560570612782008753933247388937286199719252399619926310698709937552717439057386969599071912990989884213764971512117657601 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (166788449854667684995579415861898768261941867547316218561172651280164177681911123025922064819213521106075649 : Int) * (2782487323634265980929 : Int) * (5477847907429506417612825560570612782008753933247388937286199719252399619926310698709937552717439057386969599071912990989884213764971512117657601 : Int) = (464086747449222265632655162388517194628536034061509891857032914888409674415378205989905553530878366445112016632142743574665297921 : Int) * 4125801298773459374970475593658699244188446593749648282999227091010098448044458542510728352159838032757546093968027648001 * 1327705216695237069209601 := by decide +kernel
  have hBridge15 : (q11EdgeS005G016082P03LogP5 * (q11EdgeS005G016082P03LogY ^ 2)) = N3.frac (464086747449222265632655162388517194628536034061509891857032914888409674415378205989905553530878366445112016632142743574665297921) (5477847907429506417612825560570612782008753933247388937286199719252399619926310698709937552717439057386969599071912990989884213764971512117657601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5477847907429506417612825560570612782008753933247388937286199719252399619926310698709937552717439057386969599071912990989884213764971512117657601 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (5477847907429506417612825560570612782008753933247388937286199719252399619926310698709937552717439057386969599071912990989884213764971512117657601 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (464086747449222265632655162388517194628536034061509891857032914888409674415378205989905553530878366445112016632142743574665297921 : Int) * 5477847907429506417612825560570612782008753933247388937286199719252399619926310698709937552717439057386969599071912990989884213764971512117657601 = (464086747449222265632655162388517194628536034061509891857032914888409674415378205989905553530878366445112016632142743574665297921 : Int) * 5477847907429506417612825560570612782008753933247388937286199719252399619926310698709937552717439057386969599071912990989884213764971512117657601 := by decide +kernel
  have hBridge19 : (q11EdgeS005G016082P03LogP5 * (q11EdgeS005G016082P03LogY ^ 2)) = q11EdgeS005G016082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G016082P03LogY ^ 2) 5 q11EdgeS005G016082P03LogP5 q11EdgeS005G016082P03LogP6 q11EdgeS005G016082P03LogP5_exact hBridge19
def q11EdgeS005G016082P03LogPositive : QI := ⟨((100739374473 : Rat) / 1099511627776), ((100739374475 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G016082P03LogPositive_exact : logPos q11EdgeS005G016082P03LogArgument q11EdgeS005G016082P03LogK = q11EdgeS005G016082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G016082P03LogArgument q11EdgeS005G016082P03LogK q11EdgeS005G016082P03LogDown q11EdgeS005G016082P03LogUp q11EdgeS005G016082P03LogY q11EdgeS005G016082P03LogH0 q11EdgeS005G016082P03LogP6 q11EdgeS005G016082P03LogPositive
    q11EdgeS005G016082P03LogDown_exact q11EdgeS005G016082P03LogUp_exact q11EdgeS005G016082P03LogY_exact q11EdgeS005G016082P03LogH0_exact q11EdgeS005G016082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G016082P03LogDown = N3.frac (602505101311) (549755813888) := by simp only [q11EdgeS005G016082P03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G016082P03LogUp = N3.frac (1205010202623) (1099511627776) := by simp only [q11EdgeS005G016082P03LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G016082P03LogY = N3.frac (52749287423) (1152260915199) := by simp only [q11EdgeS005G016082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G016082P03LogH0 = N3.frac (75692596679961706076544100132560699933570703339676772250141865795705192525053516704532717549746852890130930989688301831132) (75639690477513421874458719217076152810121520885410218521652496668518471547481739946030019789597030600555011722747173546685) := by simp only [q11EdgeS005G016082P03LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G016082P03LogP6 = N3.frac (464086747449222265632655162388517194628536034061509891857032914888409674415378205989905553530878366445112016632142743574665297921) (5477847907429506417612825560570612782008753933247388937286199719252399619926310698709937552717439057386969599071912990989884213764971512117657601) := by simp only [q11EdgeS005G016082P03LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 549755813888 < (602505101311 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G016082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (1152260915199 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 1152260915199 ≤ (52749287423 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G016082P03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1152260915199 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (75639690477513421874458719217076152810121520885410218521652496668518471547481739946030019789597030600555011722747173546685 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (87156658974988700818869989887813536585868599325828571200305886609110392556737951453953467469489155899208326404998831837393740852565315 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (52749287423 : Int) * (75692596679961706076544100132560699933570703339676772250141865795705192525053516704532717549746852890130930989688301831132 : Int) * (87156658974988700818869989887813536585868599325828571200305886609110392556737951453953467469489155899208326404998831837393740852565315 : Int) = (3992730538064515578465070376427336761789978037156876059339643731383145799477599081104328084938873043991214718877646082471159077452836 : Int) * 1152260915199 * 75639690477513421874458719217076152810121520885410218521652496668518471547481739946030019789597030600555011722747173546685 := by decide +kernel
  have hBridge21 : (q11EdgeS005G016082P03LogY * q11EdgeS005G016082P03LogH0) = N3.frac (3992730538064515578465070376427336761789978037156876059339643731383145799477599081104328084938873043991214718877646082471159077452836) (87156658974988700818869989887813536585868599325828571200305886609110392556737951453953467469489155899208326404998831837393740852565315) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (87156658974988700818869989887813536585868599325828571200305886609110392556737951453953467469489155899208326404998831837393740852565315 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (87156658974988700818869989887813536585868599325828571200305886609110392556737951453953467469489155899208326404998831837393740852565315 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (3992730538064515578465070376427336761789978037156876059339643731383145799477599081104328084938873043991214718877646082471159077452836 : Int) * (87156658974988700818869989887813536585868599325828571200305886609110392556737951453953467469489155899208326404998831837393740852565315 : Int) = (7985461076129031156930140752854673523579956074313752118679287462766291598955198162208656169877746087982429437755292164942318154905672 : Int) * 1 * 87156658974988700818869989887813536585868599325828571200305886609110392556737951453953467469489155899208326404998831837393740852565315 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G016082P03LogY * q11EdgeS005G016082P03LogH0)) = N3.frac (7985461076129031156930140752854673523579956074313752118679287462766291598955198162208656169877746087982429437755292164942318154905672) (87156658974988700818869989887813536585868599325828571200305886609110392556737951453953467469489155899208326404998831837393740852565315) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1152260915199 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (5477847907429506417612825560570612782008753933247388937286199719252399619926310698709937552717439057386969599071912990989884213764971512117657601 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (6311910043135650096335398273263434492861654288753227330954504503898466846133170522635137793130334637712217471723792564013701425103868628040855065896378777599 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (52749287423 : Int) * (464086747449222265632655162388517194628536034061509891857032914888409674415378205989905553530878366445112016632142743574665297921 : Int) * (6311910043135650096335398273263434492861654288753227330954504503898466846133170522635137793130334637712217471723792564013701425103868628040855065896378777599 : Int) = (24480245230404237387668182095476632694238278978423103346924276451420217887110634479011628279824215457265932518760054041183806261058753347583 : Int) * 1152260915199 * 5477847907429506417612825560570612782008753933247388937286199719252399619926310698709937552717439057386969599071912990989884213764971512117657601 := by decide +kernel
  have hBridge31 : (q11EdgeS005G016082P03LogY * q11EdgeS005G016082P03LogP6) = N3.frac (24480245230404237387668182095476632694238278978423103346924276451420217887110634479011628279824215457265932518760054041183806261058753347583) (6311910043135650096335398273263434492861654288753227330954504503898466846133170522635137793130334637712217471723792564013701425103868628040855065896378777599) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1152260915199 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1152260915199 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1327705216695237069209601 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (52749287423 : Int) * (52749287423 : Int) * (1327705216695237069209601 : Int) = (2782487323634265980929 : Int) * 1152260915199 * 1152260915199 := by decide +kernel
  have hBridge36 : (q11EdgeS005G016082P03LogY * q11EdgeS005G016082P03LogY) = N3.frac (2782487323634265980929) (1327705216695237069209601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G016082P03LogY ^ 2) = (q11EdgeS005G016082P03LogY * q11EdgeS005G016082P03LogY) := pow_two q11EdgeS005G016082P03LogY
  have hBridge38 : (q11EdgeS005G016082P03LogY ^ 2) = N3.frac (2782487323634265980929) (1327705216695237069209601) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1327705216695237069209601 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1327705216695237069209601 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 1327705216695237069209601 - (2782487323634265980929 : Int) * 1) * (1327705216695237069209601 : Int) = (1324922729371602803228672 : Int) * 1 * 1327705216695237069209601 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G016082P03LogY ^ 2)) = N3.frac (1324922729371602803228672) (1327705216695237069209601) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (6311910043135650096335398273263434492861654288753227330954504503898466846133170522635137793130334637712217471723792564013701425103868628040855065896378777599 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (1327705216695237069209601 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (6298682099566474419722888582024368061729245719188851062447579961170638755821625575896410742301256988072480693643634655489020631786436599450946398335405129728 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (1324922729371602803228672 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (24480245230404237387668182095476632694238278978423103346924276451420217887110634479011628279824215457265932518760054041183806261058753347583 : Int) * 1327705216695237069209601 * (6298682099566474419722888582024368061729245719188851062447579961170638755821625575896410742301256988072480693643634655489020631786436599450946398335405129728 : Int) = (24480245230404237387668182095476632694238278978423103346924276451420217887110634479011628279824215457265932518760054041183806261058753347583 : Int) * 6311910043135650096335398273263434492861654288753227330954504503898466846133170522635137793130334637712217471723792564013701425103868628040855065896378777599 * (1324922729371602803228672 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G016082P03LogY * q11EdgeS005G016082P03LogP6) / ((1 : Rat) - (q11EdgeS005G016082P03LogY ^ 2))) = N3.frac (24480245230404237387668182095476632694238278978423103346924276451420217887110634479011628279824215457265932518760054041183806261058753347583) (6298682099566474419722888582024368061729245719188851062447579961170638755821625575896410742301256988072480693643634655489020631786436599450946398335405129728) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (6298682099566474419722888582024368061729245719188851062447579961170638755821625575896410742301256988072480693643634655489020631786436599450946398335405129728 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (3149341049783237209861444291012184030864622859594425531223789980585319377910812787948205371150628494036240346821817327744510315893218299725473199167702564864 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (24480245230404237387668182095476632694238278978423103346924276451420217887110634479011628279824215457265932518760054041183806261058753347583 : Int) * (3149341049783237209861444291012184030864622859594425531223789980585319377910812787948205371150628494036240346821817327744510315893218299725473199167702564864 : Int) = (24480245230404237387668182095476632694238278978423103346924276451420217887110634479011628279824215457265932518760054041183806261058753347583 : Int) * 1 * 6298682099566474419722888582024368061729245719188851062447579961170638755821625575896410742301256988072480693643634655489020631786436599450946398335405129728 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G016082P03LogY * q11EdgeS005G016082P03LogP6) / ((1 : Rat) - (q11EdgeS005G016082P03LogY ^ 2)))) = N3.frac (24480245230404237387668182095476632694238278978423103346924276451420217887110634479011628279824215457265932518760054041183806261058753347583) (3149341049783237209861444291012184030864622859594425531223789980585319377910812787948205371150628494036240346821817327744510315893218299725473199167702564864) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS005G016082P03LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS005G016082P03LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS005G016082P03LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G016082P03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((1205010202623 : Int) * 549755813888 - (602505101311 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge70 : (q11EdgeS005G016082P03LogUp - q11EdgeS005G016082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1205010202622 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (602505101311 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 549755813888 * (1205010202622 : Int) = (1 : Int) * 1099511627776 * (602505101311 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G016082P03LogUp - q11EdgeS005G016082P03LogDown) / q11EdgeS005G016082P03LogDown) = N3.frac (1) (1205010202622) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (87156658974988700818869989887813536585868599325828571200305886609110392556737951453953467469489155899208326404998831837393740852565315 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (3149341049783237209861444291012184030864622859594425531223789980585319377910812787948205371150628494036240346821817327744510315893218299725473199167702564864 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (173213757738078046542379436005670121697554257277693404217308448932192565785094703337151295413284567171993219075199953025948067374127006484901025954223641067520 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((7985461076129031156930140752854673523579956074313752118679287462766291598955198162208656169877746087982429437755292164942318154905672 : Int) * 3149341049783237209861444291012184030864622859594425531223789980585319377910812787948205371150628494036240346821817327744510315893218299725473199167702564864 - (24480245230404237387668182095476632694238278978423103346924276451420217887110634479011628279824215457265932518760054041183806261058753347583 : Int) * 87156658974988700818869989887813536585868599325828571200305886609110392556737951453953467469489155899208326404998831837393740852565315) * (173213757738078046542379436005670121697554257277693404217308448932192565785094703337151295413284567171993219075199953025948067374127006484901025954223641067520 : Int) = (15870178326413357309879869934891663043642670745178529969583709774405846656445050390761127720460972635856165037691424865301300965723152155052626181144374624311 : Int) * 87156658974988700818869989887813536585868599325828571200305886609110392556737951453953467469489155899208326404998831837393740852565315 * 3149341049783237209861444291012184030864622859594425531223789980585319377910812787948205371150628494036240346821817327744510315893218299725473199167702564864 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G016082P03LogY * q11EdgeS005G016082P03LogH0)) - ((2 : Rat) * ((q11EdgeS005G016082P03LogY * q11EdgeS005G016082P03LogP6) / ((1 : Rat) - (q11EdgeS005G016082P03LogY ^ 2))))) = N3.frac (15870178326413357309879869934891663043642670745178529969583709774405846656445050390761127720460972635856165037691424865301300965723152155052626181144374624311) (173213757738078046542379436005670121697554257277693404217308448932192565785094703337151295413284567171993219075199953025948067374127006484901025954223641067520) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G016082P03LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (173213757738078046542379436005670121697554257277693404217308448932192565785094703337151295413284567171993219075199953025948067374127006484901025954223641067520 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (173213757738078046542379436005670121697554257277693404217308448932192565785094703337151295413284567171993219075199953025948067374127006484901025954223641067520 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((15870178326413357309879869934891663043642670745178529969583709774405846656445050390761127720460972635856165037691424865301300965723152155052626181144374624311 : Int) * 1 + (0 : Int) * 173213757738078046542379436005670121697554257277693404217308448932192565785094703337151295413284567171993219075199953025948067374127006484901025954223641067520) * (173213757738078046542379436005670121697554257277693404217308448932192565785094703337151295413284567171993219075199953025948067374127006484901025954223641067520 : Int) = (15870178326413357309879869934891663043642670745178529969583709774405846656445050390761127720460972635856165037691424865301300965723152155052626181144374624311 : Int) * 173213757738078046542379436005670121697554257277693404217308448932192565785094703337151295413284567171993219075199953025948067374127006484901025954223641067520 * 1 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G016082P03LogY * q11EdgeS005G016082P03LogH0)) - ((2 : Rat) * ((q11EdgeS005G016082P03LogY * q11EdgeS005G016082P03LogP6) / ((1 : Rat) - (q11EdgeS005G016082P03LogY ^ 2))))) + ((q11EdgeS005G016082P03LogK : Rat) * L2.lo)) = N3.frac (15870178326413357309879869934891663043642670745178529969583709774405846656445050390761127720460972635856165037691424865301300965723152155052626181144374624311) (173213757738078046542379436005670121697554257277693404217308448932192565785094703337151295413284567171993219075199953025948067374127006484901025954223641067520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (87156658974988700818869989887813536585868599325828571200305886609110392556737951453953467469489155899208326404998831837393740852565315 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (3149341049783237209861444291012184030864622859594425531223789980585319377910812787948205371150628494036240346821817327744510315893218299725473199167702564864 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (173213757738078046542379436005670121697554257277693404217308448932192565785094703337151295413284567171993219075199953025948067374127006484901025954223641067520 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((7985461076129031156930140752854673523579956074313752118679287462766291598955198162208656169877746087982429437755292164942318154905672 : Int) * 3149341049783237209861444291012184030864622859594425531223789980585319377910812787948205371150628494036240346821817327744510315893218299725473199167702564864 + (24480245230404237387668182095476632694238278978423103346924276451420217887110634479011628279824215457265932518760054041183806261058753347583 : Int) * 87156658974988700818869989887813536585868599325828571200305886609110392556737951453953467469489155899208326404998831837393740852565315) * (173213757738078046542379436005670121697554257277693404217308448932192565785094703337151295413284567171993219075199953025948067374127006484901025954223641067520 : Int) = (15870178326413360002706845279357775687142701247608126335794397400947214818115460046985095302630765327135275818355125164553878029329096685271314897607242858441 : Int) * 87156658974988700818869989887813536585868599325828571200305886609110392556737951453953467469489155899208326404998831837393740852565315 * 3149341049783237209861444291012184030864622859594425531223789980585319377910812787948205371150628494036240346821817327744510315893218299725473199167702564864 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G016082P03LogY * q11EdgeS005G016082P03LogH0)) + ((2 : Rat) * ((q11EdgeS005G016082P03LogY * q11EdgeS005G016082P03LogP6) / ((1 : Rat) - (q11EdgeS005G016082P03LogY ^ 2))))) = N3.frac (15870178326413360002706845279357775687142701247608126335794397400947214818115460046985095302630765327135275818355125164553878029329096685271314897607242858441) (173213757738078046542379436005670121697554257277693404217308448932192565785094703337151295413284567171993219075199953025948067374127006484901025954223641067520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (173213757738078046542379436005670121697554257277693404217308448932192565785094703337151295413284567171993219075199953025948067374127006484901025954223641067520 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1205010202622 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (173213757738078046542379436005670121697554257277693404217308448932192565785094703337151295413284567171993219075199953025948067374127006484901025954223641067520 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((15870178326413360002706845279357775687142701247608126335794397400947214818115460046985095302630765327135275818355125164553878029329096685271314897607242858441 : Int) * 1205010202622 + (1 : Int) * 173213757738078046542379436005670121697554257277693404217308448932192565785094703337151295413284567171993219075199953025948067374127006484901025954223641067520) * (173213757738078046542379436005670121697554257277693404217308448932192565785094703337151295413284567171993219075199953025948067374127006484901025954223641067520 : Int) = (15870178326557104642678506598520620497220401029463769905659777763727779777417506820112101251790483391527182046482003334486817511054463612696671896888755142601 : Int) * 173213757738078046542379436005670121697554257277693404217308448932192565785094703337151295413284567171993219075199953025948067374127006484901025954223641067520 * 1205010202622 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G016082P03LogY * q11EdgeS005G016082P03LogH0)) + ((2 : Rat) * ((q11EdgeS005G016082P03LogY * q11EdgeS005G016082P03LogP6) / ((1 : Rat) - (q11EdgeS005G016082P03LogY ^ 2))))) + ((q11EdgeS005G016082P03LogUp - q11EdgeS005G016082P03LogDown) / q11EdgeS005G016082P03LogDown)) = N3.frac (15870178326557104642678506598520620497220401029463769905659777763727779777417506820112101251790483391527182046482003334486817511054463612696671896888755142601) (173213757738078046542379436005670121697554257277693404217308448932192565785094703337151295413284567171993219075199953025948067374127006484901025954223641067520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G016082P03LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (173213757738078046542379436005670121697554257277693404217308448932192565785094703337151295413284567171993219075199953025948067374127006484901025954223641067520 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (173213757738078046542379436005670121697554257277693404217308448932192565785094703337151295413284567171993219075199953025948067374127006484901025954223641067520 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((15870178326557104642678506598520620497220401029463769905659777763727779777417506820112101251790483391527182046482003334486817511054463612696671896888755142601 : Int) * 1 + (0 : Int) * 173213757738078046542379436005670121697554257277693404217308448932192565785094703337151295413284567171993219075199953025948067374127006484901025954223641067520) * (173213757738078046542379436005670121697554257277693404217308448932192565785094703337151295413284567171993219075199953025948067374127006484901025954223641067520 : Int) = (15870178326557104642678506598520620497220401029463769905659777763727779777417506820112101251790483391527182046482003334486817511054463612696671896888755142601 : Int) * 173213757738078046542379436005670121697554257277693404217308448932192565785094703337151295413284567171993219075199953025948067374127006484901025954223641067520 * 1 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G016082P03LogY * q11EdgeS005G016082P03LogH0)) + ((2 : Rat) * ((q11EdgeS005G016082P03LogY * q11EdgeS005G016082P03LogP6) / ((1 : Rat) - (q11EdgeS005G016082P03LogY ^ 2))))) + ((q11EdgeS005G016082P03LogUp - q11EdgeS005G016082P03LogDown) / q11EdgeS005G016082P03LogDown)) + ((q11EdgeS005G016082P03LogK : Rat) * L2.hi)) = N3.frac (15870178326557104642678506598520620497220401029463769905659777763727779777417506820112101251790483391527182046482003334486817511054463612696671896888755142601) (173213757738078046542379436005670121697554257277693404217308448932192565785094703337151295413284567171993219075199953025948067374127006484901025954223641067520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (173213757738078046542379436005670121697554257277693404217308448932192565785094703337151295413284567171993219075199953025948067374127006484901025954223641067520 : Nat) := by decide +kernel
  have hInt113 : (100739374473 : Int) * 173213757738078046542379436005670121697554257277693404217308448932192565785094703337151295413284567171993219075199953025948067374127006484901025954223641067520 ≤ (15870178326413357309879869934891663043642670745178529969583709774405846656445050390761127720460972635856165037691424865301300965723152155052626181144374624311 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (15870178326413357309879869934891663043642670745178529969583709774405846656445050390761127720460972635856165037691424865301300965723152155052626181144374624311 : Int) * 1099511627776 < ((100739374473 : Int)+1) * 173213757738078046542379436005670121697554257277693404217308448932192565785094703337151295413284567171993219075199953025948067374127006484901025954223641067520 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G016082P03LogY * q11EdgeS005G016082P03LogH0)) - ((2 : Rat) * ((q11EdgeS005G016082P03LogY * q11EdgeS005G016082P03LogP6) / ((1 : Rat) - (q11EdgeS005G016082P03LogY ^ 2))))) + ((q11EdgeS005G016082P03LogK : Rat) * L2.lo))) = N3.frac (100739374473) 1099511627776 := root129_rdn_cert (100739374473 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (173213757738078046542379436005670121697554257277693404217308448932192565785094703337151295413284567171993219075199953025948067374127006484901025954223641067520 : Nat) := by decide +kernel
  have hInt117 : ((100739374475 : Int)-1) * 173213757738078046542379436005670121697554257277693404217308448932192565785094703337151295413284567171993219075199953025948067374127006484901025954223641067520 < (15870178326557104642678506598520620497220401029463769905659777763727779777417506820112101251790483391527182046482003334486817511054463612696671896888755142601 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (15870178326557104642678506598520620497220401029463769905659777763727779777417506820112101251790483391527182046482003334486817511054463612696671896888755142601 : Int) * 1099511627776 ≤ (100739374475 : Int) * 173213757738078046542379436005670121697554257277693404217308448932192565785094703337151295413284567171993219075199953025948067374127006484901025954223641067520 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G016082P03LogY * q11EdgeS005G016082P03LogH0)) + ((2 : Rat) * ((q11EdgeS005G016082P03LogY * q11EdgeS005G016082P03LogP6) / ((1 : Rat) - (q11EdgeS005G016082P03LogY ^ 2))))) + ((q11EdgeS005G016082P03LogUp - q11EdgeS005G016082P03LogDown) / q11EdgeS005G016082P03LogDown)) + ((q11EdgeS005G016082P03LogK : Rat) * L2.hi))) = N3.frac (100739374475) 1099511627776 := root129_rup_cert (100739374475 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G016082P03LogPositive.lo = N3.frac (100739374473) (1099511627776) := by simp only [q11EdgeS005G016082P03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G016082P03LogPositive.hi = N3.frac (100739374475) (1099511627776) := by simp only [q11EdgeS005G016082P03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (100739374473 : Int) * 1099511627776 = (100739374473 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G016082P03LogY * q11EdgeS005G016082P03LogH0)) - ((2 : Rat) * ((q11EdgeS005G016082P03LogY * q11EdgeS005G016082P03LogP6) / ((1 : Rat) - (q11EdgeS005G016082P03LogY ^ 2))))) + ((q11EdgeS005G016082P03LogK : Rat) * L2.lo))) = q11EdgeS005G016082P03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (100739374475 : Int) * 1099511627776 = (100739374475 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G016082P03LogY * q11EdgeS005G016082P03LogH0)) + ((2 : Rat) * ((q11EdgeS005G016082P03LogY * q11EdgeS005G016082P03LogP6) / ((1 : Rat) - (q11EdgeS005G016082P03LogY ^ 2))))) + ((q11EdgeS005G016082P03LogUp - q11EdgeS005G016082P03LogDown) / q11EdgeS005G016082P03LogDown)) + ((q11EdgeS005G016082P03LogK : Rat) * L2.hi))) = q11EdgeS005G016082P03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G016082P03LogValue : QI := ⟨((100739374473 : Rat) / 1099511627776), ((100739374475 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G016082P03LogValue_exact : logI q11EdgeS005G016082P03LogArgument = q11EdgeS005G016082P03LogValue := by
  refine q11LogI082_exact q11EdgeS005G016082P03LogArgument q11EdgeS005G016082P03LogK q11EdgeS005G016082P03LogPositive q11EdgeS005G016082P03LogValue q11EdgeS005G016082P03LogK_exact q11EdgeS005G016082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G016082P03LogArgument = N3.frac (1936374381954706167954183003262322670801) (1766844914717841597161575905546001562500) := by simp only [q11EdgeS005G016082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (1766844914717841597161575905546001562500 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 1766844914717841597161575905546001562500 < (1936374381954706167954183003262322670801 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G016082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G016082P03LogPositive.lo = N3.frac (100739374473) (1099511627776) := by simp only [q11EdgeS005G016082P03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G016082P03LogPositive.hi = N3.frac (100739374475) (1099511627776) := by simp only [q11EdgeS005G016082P03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G016082P03LogValue.lo = N3.frac (100739374473) (1099511627776) := by simp only [q11EdgeS005G016082P03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G016082P03LogValue.hi = N3.frac (100739374475) (1099511627776) := by simp only [q11EdgeS005G016082P03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (100739374473 : Int) * 1099511627776 = (100739374473 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G016082P03LogPositive.lo = q11EdgeS005G016082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (100739374475 : Int) * 1099511627776 = (100739374475 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G016082P03LogPositive.hi = q11EdgeS005G016082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G016082P03AtanMagnitude : Rat := ((209047973878425283 : Rat) / 14666594971250000000)
def q11EdgeS005G016082P03AtanReduced : Rat := ((209047973878425283 : Rat) / 14666594971250000000)
def q11EdgeS005G016082P03AtanRatio : Rat := ((209047973878425283 : Rat) / 14666594971250000000)
def q11EdgeS005G016082P03AtanDown : Rat := ((15671713747 : Rat) / 1099511627776)
def q11EdgeS005G016082P03AtanUp : Rat := ((3917928437 : Rat) / 274877906944)
def q11EdgeS005G016082P03AtanIndex : Nat := 0
theorem q11EdgeS005G016082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G016082P03AtanArgument = q11EdgeS005G016082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS005G016082P03AtanArgument = N3.frac (-209047973878425283) (14666594971250000000) := by simp only [q11EdgeS005G016082P03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (14666594971250000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-209047973878425283 : Int) * 1 < (0 : Int) * 14666594971250000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G016082P03AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G016082P03AtanArgument) = N3.frac (209047973878425283) (14666594971250000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-209047973878425283) (14666594971250000000))
  have hBridge8 : q11EdgeS005G016082P03AtanMagnitude = N3.frac (209047973878425283) (14666594971250000000) := by simp only [q11EdgeS005G016082P03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (14666594971250000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (14666594971250000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (209047973878425283 : Int) * 14666594971250000000 = (209047973878425283 : Int) * 14666594971250000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G016082P03AtanArgument) = q11EdgeS005G016082P03AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G016082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS005G016082P03AtanMagnitude = q11EdgeS005G016082P03AtanReduced := by
  have hBridge1 : q11EdgeS005G016082P03AtanMagnitude = N3.frac (209047973878425283) (14666594971250000000) := by simp only [q11EdgeS005G016082P03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (14666594971250000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (209047973878425283 : Int) * 1 ≤ (1 : Int) * 14666594971250000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G016082P03AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G016082P03AtanReduced = N3.frac (209047973878425283) (14666594971250000000) := by simp only [q11EdgeS005G016082P03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (14666594971250000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (14666594971250000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (209047973878425283 : Int) * 14666594971250000000 = (209047973878425283 : Int) * 14666594971250000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G016082P03AtanMagnitude = q11EdgeS005G016082P03AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G016082P03AtanIndex_exact : atIdx q11EdgeS005G016082P03AtanReduced = q11EdgeS005G016082P03AtanIndex := by
  have hBridge1 : q11EdgeS005G016082P03AtanReduced = N3.frac (209047973878425283) (14666594971250000000) := by simp only [q11EdgeS005G016082P03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (14666594971250000000 : Int) := by decide +kernel
  have hInt11 : 0 < (8 : Int) := by decide +kernel
  have hInt12 : (209047973878425283 : Int) * 8 < (1 : Int) * 14666594971250000000 := by decide +kernel
  have hBridge13 : q11EdgeS005G016082P03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS005G016082P03AtanIndex]
theorem q11EdgeS005G016082P03AtanRatio_exact : (q11EdgeS005G016082P03AtanReduced - (q11EdgeS005G016082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS005G016082P03AtanReduced * ((q11EdgeS005G016082P03AtanIndex : Rat) / 4)) = q11EdgeS005G016082P03AtanRatio := by
  have hBridge1 : q11EdgeS005G016082P03AtanReduced = N3.frac (209047973878425283) (14666594971250000000) := by simp only [q11EdgeS005G016082P03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS005G016082P03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS005G016082P03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS005G016082P03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G016082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (14666594971250000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (14666594971250000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((209047973878425283 : Int) * 1 - (0 : Int) * 14666594971250000000) * (14666594971250000000 : Int) = (209047973878425283 : Int) * 14666594971250000000 * 1 := by decide +kernel
  have hBridge16 : (q11EdgeS005G016082P03AtanReduced - ((q11EdgeS005G016082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (209047973878425283) (14666594971250000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (14666594971250000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (209047973878425283 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 14666594971250000000 * 1 := by decide +kernel
  have hBridge22 : (q11EdgeS005G016082P03AtanReduced * ((q11EdgeS005G016082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G016082P03AtanReduced * ((q11EdgeS005G016082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (14666594971250000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (14666594971250000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (209047973878425283 : Int) * 1 * (14666594971250000000 : Int) = (209047973878425283 : Int) * 14666594971250000000 * (1 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G016082P03AtanReduced - ((q11EdgeS005G016082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G016082P03AtanReduced * ((q11EdgeS005G016082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (209047973878425283) (14666594971250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G016082P03AtanRatio = N3.frac (209047973878425283) (14666594971250000000) := by simp only [q11EdgeS005G016082P03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (14666594971250000000 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (14666594971250000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (209047973878425283 : Int) * 14666594971250000000 = (209047973878425283 : Int) * 14666594971250000000 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G016082P03AtanReduced - ((q11EdgeS005G016082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G016082P03AtanReduced * ((q11EdgeS005G016082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G016082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G016082P03AtanDown_exact : rdn q11EdgeS005G016082P03AtanRatio = q11EdgeS005G016082P03AtanDown := by
  have hBridge1 : q11EdgeS005G016082P03AtanRatio = N3.frac (209047973878425283) (14666594971250000000) := by simp only [q11EdgeS005G016082P03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (14666594971250000000 : Nat) := by decide +kernel
  have hInt3 : (15671713747 : Int) * 14666594971250000000 ≤ (209047973878425283 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (209047973878425283 : Int) * 1099511627776 < ((15671713747 : Int)+1) * 14666594971250000000 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G016082P03AtanRatio) = N3.frac (15671713747) 1099511627776 := root129_rdn_cert (15671713747 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G016082P03AtanDown = N3.frac (15671713747) (1099511627776) := by simp only [q11EdgeS005G016082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (15671713747 : Int) * 1099511627776 = (15671713747 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G016082P03AtanRatio) = q11EdgeS005G016082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G016082P03AtanUp_exact : rup q11EdgeS005G016082P03AtanRatio = q11EdgeS005G016082P03AtanUp := by
  have hBridge1 : q11EdgeS005G016082P03AtanRatio = N3.frac (209047973878425283) (14666594971250000000) := by simp only [q11EdgeS005G016082P03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (14666594971250000000 : Nat) := by decide +kernel
  have hInt3 : ((15671713748 : Int)-1) * 14666594971250000000 < (209047973878425283 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (209047973878425283 : Int) * 1099511627776 ≤ (15671713748 : Int) * 14666594971250000000 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G016082P03AtanRatio) = N3.frac (15671713748) 1099511627776 := root129_rup_cert (15671713748 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G016082P03AtanUp = N3.frac (3917928437) (274877906944) := by simp only [q11EdgeS005G016082P03AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (15671713748 : Int) * 274877906944 = (3917928437 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G016082P03AtanRatio) = q11EdgeS005G016082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G016082P03AtanH0 : Rat := ((8946889983804619483193457248243241091064142212490366116707959347856611803975636278300756420606666480565288576477853238324973 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS005G016082P03AtanH1 : Rat := ((2466764348138505592491224645444398226559563086618969124304951236247045186395662064637169712278564763 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS005G016082P03AtanH2 : Rat := ((1224247364395659356419141413246200469177824776153695502647823881251150115613 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS005G016082P03AtanH3 : Rat := ((144665803414877604079748430278194069711058860339759 : Rat) / (693 * 2 ^ 160))
def q11EdgeS005G016082P03AtanH4 : Rat := ((13295973592255009742747855 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G016082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G016082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G016082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G016082P03AtanP1 : Rat := ((245602611767908780009 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G016082P03AtanP2 : Rat := ((60320642907218124349753901412910758040081 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G016082P03AtanP3 : Rat := ((14814907441532153391062644243920246138009497819640988633540729 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G016082P03AtanP4 : Rat := ((3638579960740124212670700899148500752700181434636501205354182317196316184402486561 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G016082P03AtanP5 : Rat := ((893644741484149497713387324877999048722694420447865069964301373857233576414791996787546100683527959049 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G016082P03AtanP6 : Rat := ((219481482501164774947297889444399218615758348886834272716361463475155804785051775637359733005364924774668512974359301851441 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G016082P03AtanH6_exact : hsum (-q11EdgeS005G016082P03AtanDown ^ 2) 6 0 = q11EdgeS005G016082P03AtanH6 := by
  have hBridge1 : q11EdgeS005G016082P03AtanDown = N3.frac (15671713747) (1099511627776) := by simp only [q11EdgeS005G016082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15671713747 : Int) * (15671713747 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (245602611767908780009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G016082P03AtanDown * q11EdgeS005G016082P03AtanDown) = N3.frac (245602611767908780009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082P03AtanDown ^ 2) = (q11EdgeS005G016082P03AtanDown * q11EdgeS005G016082P03AtanDown) := pow_two q11EdgeS005G016082P03AtanDown
  have hBridge8 : (q11EdgeS005G016082P03AtanDown ^ 2) = N3.frac (245602611767908780009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G016082P03AtanDown ^ 2)) = N3.frac (-245602611767908780009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (245602611767908780009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G016082P03AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G016082P03AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G016082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G016082P03AtanH5_exact : hsum (-q11EdgeS005G016082P03AtanDown ^ 2) 5 1 = q11EdgeS005G016082P03AtanH5 := by
  have hBridge1 : q11EdgeS005G016082P03AtanDown = N3.frac (15671713747) (1099511627776) := by simp only [q11EdgeS005G016082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15671713747 : Int) * (15671713747 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (245602611767908780009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G016082P03AtanDown * q11EdgeS005G016082P03AtanDown) = N3.frac (245602611767908780009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082P03AtanDown ^ 2) = (q11EdgeS005G016082P03AtanDown * q11EdgeS005G016082P03AtanDown) := pow_two q11EdgeS005G016082P03AtanDown
  have hBridge8 : (q11EdgeS005G016082P03AtanDown ^ 2) = N3.frac (245602611767908780009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G016082P03AtanDown ^ 2)) = N3.frac (-245602611767908780009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (245602611767908780009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G016082P03AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G016082P03AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G016082P03AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G016082P03AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-245602611767908780009 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G016082P03AtanDown ^ 2)) * q11EdgeS005G016082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G016082P03AtanDown ^ 2)) * q11EdgeS005G016082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G016082P03AtanDown ^ 2)) * q11EdgeS005G016082P03AtanH6)) = q11EdgeS005G016082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G016082P03AtanDown ^ 2) 5 0 q11EdgeS005G016082P03AtanH6 q11EdgeS005G016082P03AtanH5 q11EdgeS005G016082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_189e808fa973635d : q11EdgeS005G016082P03AtanH4 = N3.frac (13295973592255009742747855) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G016082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082P03AtanH4_exact : hsum (-q11EdgeS005G016082P03AtanDown ^ 2) 4 2 = q11EdgeS005G016082P03AtanH4 := by
  have hBridge1 : q11EdgeS005G016082P03AtanDown = N3.frac (15671713747) (1099511627776) := by simp only [q11EdgeS005G016082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15671713747 : Int) * (15671713747 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (245602611767908780009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G016082P03AtanDown * q11EdgeS005G016082P03AtanDown) = N3.frac (245602611767908780009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082P03AtanDown ^ 2) = (q11EdgeS005G016082P03AtanDown * q11EdgeS005G016082P03AtanDown) := pow_two q11EdgeS005G016082P03AtanDown
  have hBridge8 : (q11EdgeS005G016082P03AtanDown ^ 2) = N3.frac (245602611767908780009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G016082P03AtanDown ^ 2)) = N3.frac (-245602611767908780009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (245602611767908780009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G016082P03AtanH4 = N3.frac (13295973592255009742747855) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_189e808fa973635d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G016082P03AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G016082P03AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-245602611767908780009 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-245602611767908780009 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G016082P03AtanDown ^ 2)) * q11EdgeS005G016082P03AtanH5) = N3.frac (-245602611767908780009) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-245602611767908780009 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13295973592255009742747855 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G016082P03AtanDown ^ 2)) * q11EdgeS005G016082P03AtanH5)) = N3.frac (13295973592255009742747855) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13295973592255009742747855 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13295973592255009742747855 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G016082P03AtanDown ^ 2)) * q11EdgeS005G016082P03AtanH5)) = q11EdgeS005G016082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G016082P03AtanDown ^ 2) 4 1 q11EdgeS005G016082P03AtanH5 q11EdgeS005G016082P03AtanH4 q11EdgeS005G016082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_548ebff521f53b0e : q11EdgeS005G016082P03AtanH3 = N3.frac (144665803414877604079748430278194069711058860339759) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G016082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082P03AtanH3_exact : hsum (-q11EdgeS005G016082P03AtanDown ^ 2) 3 3 = q11EdgeS005G016082P03AtanH3 := by
  have hBridge1 : q11EdgeS005G016082P03AtanDown = N3.frac (15671713747) (1099511627776) := by simp only [q11EdgeS005G016082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15671713747 : Int) * (15671713747 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (245602611767908780009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G016082P03AtanDown * q11EdgeS005G016082P03AtanDown) = N3.frac (245602611767908780009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082P03AtanDown ^ 2) = (q11EdgeS005G016082P03AtanDown * q11EdgeS005G016082P03AtanDown) := pow_two q11EdgeS005G016082P03AtanDown
  have hBridge8 : (q11EdgeS005G016082P03AtanDown ^ 2) = N3.frac (245602611767908780009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G016082P03AtanDown ^ 2)) = N3.frac (-245602611767908780009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (245602611767908780009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G016082P03AtanH3 = N3.frac (144665803414877604079748430278194069711058860339759) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_548ebff521f53b0e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G016082P03AtanH4 = N3.frac (13295973592255009742747855) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_189e808fa973635d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-245602611767908780009 : Int) * (13295973592255009742747855 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-3265525840254974630909737245421319268351630695 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G016082P03AtanDown ^ 2)) * q11EdgeS005G016082P03AtanH4) = N3.frac (-3265525840254974630909737245421319268351630695) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-3265525840254974630909737245421319268351630695 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144665803414877604079748430278194069711058860339759 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G016082P03AtanDown ^ 2)) * q11EdgeS005G016082P03AtanH4)) = N3.frac (144665803414877604079748430278194069711058860339759) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144665803414877604079748430278194069711058860339759 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144665803414877604079748430278194069711058860339759 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G016082P03AtanDown ^ 2)) * q11EdgeS005G016082P03AtanH4)) = q11EdgeS005G016082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G016082P03AtanDown ^ 2) 3 2 q11EdgeS005G016082P03AtanH4 q11EdgeS005G016082P03AtanH3 q11EdgeS005G016082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_112afa680c746f03 : q11EdgeS005G016082P03AtanH2 = N3.frac (1224247364395659356419141413246200469177824776153695502647823881251150115613) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G016082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082P03AtanH2_exact : hsum (-q11EdgeS005G016082P03AtanDown ^ 2) 2 4 = q11EdgeS005G016082P03AtanH2 := by
  have hBridge1 : q11EdgeS005G016082P03AtanDown = N3.frac (15671713747) (1099511627776) := by simp only [q11EdgeS005G016082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15671713747 : Int) * (15671713747 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (245602611767908780009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G016082P03AtanDown * q11EdgeS005G016082P03AtanDown) = N3.frac (245602611767908780009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082P03AtanDown ^ 2) = (q11EdgeS005G016082P03AtanDown * q11EdgeS005G016082P03AtanDown) := pow_two q11EdgeS005G016082P03AtanDown
  have hBridge8 : (q11EdgeS005G016082P03AtanDown ^ 2) = N3.frac (245602611767908780009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G016082P03AtanDown ^ 2)) = N3.frac (-245602611767908780009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (245602611767908780009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G016082P03AtanH2 = N3.frac (1224247364395659356419141413246200469177824776153695502647823881251150115613) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_112afa680c746f03
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G016082P03AtanH3 = N3.frac (144665803414877604079748430278194069711058860339759) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_548ebff521f53b0e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-245602611767908780009 : Int) * (144665803414877604079748430278194069711058860339759 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-35530299152196796416750953728412458124312876221687066089843248927077831 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G016082P03AtanDown ^ 2)) * q11EdgeS005G016082P03AtanH3) = N3.frac (-35530299152196796416750953728412458124312876221687066089843248927077831) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-35530299152196796416750953728412458124312876221687066089843248927077831 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224247364395659356419141413246200469177824776153695502647823881251150115613 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G016082P03AtanDown ^ 2)) * q11EdgeS005G016082P03AtanH3)) = N3.frac (1224247364395659356419141413246200469177824776153695502647823881251150115613) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224247364395659356419141413246200469177824776153695502647823881251150115613 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224247364395659356419141413246200469177824776153695502647823881251150115613 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G016082P03AtanDown ^ 2)) * q11EdgeS005G016082P03AtanH3)) = q11EdgeS005G016082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G016082P03AtanDown ^ 2) 2 3 q11EdgeS005G016082P03AtanH3 q11EdgeS005G016082P03AtanH2 q11EdgeS005G016082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_c83aa9581f89f7f0 : q11EdgeS005G016082P03AtanH1 = N3.frac (2466764348138505592491224645444398226559563086618969124304951236247045186395662064637169712278564763) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G016082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082P03AtanH1_exact : hsum (-q11EdgeS005G016082P03AtanDown ^ 2) 1 5 = q11EdgeS005G016082P03AtanH1 := by
  have hBridge1 : q11EdgeS005G016082P03AtanDown = N3.frac (15671713747) (1099511627776) := by simp only [q11EdgeS005G016082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15671713747 : Int) * (15671713747 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (245602611767908780009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G016082P03AtanDown * q11EdgeS005G016082P03AtanDown) = N3.frac (245602611767908780009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082P03AtanDown ^ 2) = (q11EdgeS005G016082P03AtanDown * q11EdgeS005G016082P03AtanDown) := pow_two q11EdgeS005G016082P03AtanDown
  have hBridge8 : (q11EdgeS005G016082P03AtanDown ^ 2) = N3.frac (245602611767908780009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G016082P03AtanDown ^ 2)) = N3.frac (-245602611767908780009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (245602611767908780009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G016082P03AtanH1 = N3.frac (2466764348138505592491224645444398226559563086618969124304951236247045186395662064637169712278564763) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c83aa9581f89f7f0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G016082P03AtanH2 = N3.frac (1224247364395659356419141413246200469177824776153695502647823881251150115613) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_112afa680c746f03
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-245602611767908780009 : Int) * (1224247364395659356419141413246200469177824776153695502647823881251150115613 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-300678350145552675025425181434465806560636702964824983881820787618596880977770639351498133180517 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G016082P03AtanDown ^ 2)) * q11EdgeS005G016082P03AtanH2) = N3.frac (-300678350145552675025425181434465806560636702964824983881820787618596880977770639351498133180517) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-300678350145552675025425181434465806560636702964824983881820787618596880977770639351498133180517 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2466764348138505592491224645444398226559563086618969124304951236247045186395662064637169712278564763 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G016082P03AtanDown ^ 2)) * q11EdgeS005G016082P03AtanH2)) = N3.frac (2466764348138505592491224645444398226559563086618969124304951236247045186395662064637169712278564763) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2466764348138505592491224645444398226559563086618969124304951236247045186395662064637169712278564763 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2466764348138505592491224645444398226559563086618969124304951236247045186395662064637169712278564763 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G016082P03AtanDown ^ 2)) * q11EdgeS005G016082P03AtanH2)) = q11EdgeS005G016082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G016082P03AtanDown ^ 2) 1 4 q11EdgeS005G016082P03AtanH2 q11EdgeS005G016082P03AtanH1 q11EdgeS005G016082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_ee3fd81efd84d962 : q11EdgeS005G016082P03AtanH0 = N3.frac (8946889983804619483193457248243241091064142212490366116707959347856611803975636278300756420606666480565288576477853238324973) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G016082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082P03AtanH0_exact : hsum (-q11EdgeS005G016082P03AtanDown ^ 2) 0 6 = q11EdgeS005G016082P03AtanH0 := by
  have hBridge1 : q11EdgeS005G016082P03AtanDown = N3.frac (15671713747) (1099511627776) := by simp only [q11EdgeS005G016082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15671713747 : Int) * (15671713747 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (245602611767908780009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G016082P03AtanDown * q11EdgeS005G016082P03AtanDown) = N3.frac (245602611767908780009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082P03AtanDown ^ 2) = (q11EdgeS005G016082P03AtanDown * q11EdgeS005G016082P03AtanDown) := pow_two q11EdgeS005G016082P03AtanDown
  have hBridge8 : (q11EdgeS005G016082P03AtanDown ^ 2) = N3.frac (245602611767908780009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G016082P03AtanDown ^ 2)) = N3.frac (-245602611767908780009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (245602611767908780009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G016082P03AtanH0 = N3.frac (8946889983804619483193457248243241091064142212490366116707959347856611803975636278300756420606666480565288576477853238324973) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ee3fd81efd84d962
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G016082P03AtanH1 = N3.frac (2466764348138505592491224645444398226559563086618969124304951236247045186395662064637169712278564763) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c83aa9581f89f7f0
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-245602611767908780009 : Int) * (2466764348138505592491224645444398226559563086618969124304951236247045186395662064637169712278564763 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-605843766518779964302682747195053488288359662893355250275322556732206312718461090964728509011105360115914407716826222867 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G016082P03AtanDown ^ 2)) * q11EdgeS005G016082P03AtanH1) = N3.frac (-605843766518779964302682747195053488288359662893355250275322556732206312718461090964728509011105360115914407716826222867) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-605843766518779964302682747195053488288359662893355250275322556732206312718461090964728509011105360115914407716826222867 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8946889983804619483193457248243241091064142212490366116707959347856611803975636278300756420606666480565288576477853238324973 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G016082P03AtanDown ^ 2)) * q11EdgeS005G016082P03AtanH1)) = N3.frac (8946889983804619483193457248243241091064142212490366116707959347856611803975636278300756420606666480565288576477853238324973) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8946889983804619483193457248243241091064142212490366116707959347856611803975636278300756420606666480565288576477853238324973 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8946889983804619483193457248243241091064142212490366116707959347856611803975636278300756420606666480565288576477853238324973 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G016082P03AtanDown ^ 2)) * q11EdgeS005G016082P03AtanH1)) = q11EdgeS005G016082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G016082P03AtanDown ^ 2) 0 5 q11EdgeS005G016082P03AtanH1 q11EdgeS005G016082P03AtanH0 q11EdgeS005G016082P03AtanH1_exact hBridge33
theorem q11EdgeS005G016082P03AtanP0_exact : (q11EdgeS005G016082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G016082P03AtanP0 := by
  have hBridge1 : q11EdgeS005G016082P03AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G016082P03AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G016082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_9d96c9f035f11051 : q11EdgeS005G016082P03AtanP1 = N3.frac (245602611767908780009) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G016082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082P03AtanP1_exact : (q11EdgeS005G016082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G016082P03AtanP1 := by
  have hBridge1 : q11EdgeS005G016082P03AtanP1 = N3.frac (245602611767908780009) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9d96c9f035f11051
  have hBridge2 : q11EdgeS005G016082P03AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G016082P03AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G016082P03AtanDown = N3.frac (15671713747) (1099511627776) := by simp only [q11EdgeS005G016082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15671713747 : Int) * (15671713747 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (245602611767908780009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G016082P03AtanDown * q11EdgeS005G016082P03AtanDown) = N3.frac (245602611767908780009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G016082P03AtanDown ^ 2) = (q11EdgeS005G016082P03AtanDown * q11EdgeS005G016082P03AtanDown) := pow_two q11EdgeS005G016082P03AtanDown
  have hBridge10 : (q11EdgeS005G016082P03AtanDown ^ 2) = N3.frac (245602611767908780009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (245602611767908780009 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (245602611767908780009 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G016082P03AtanP0 * (q11EdgeS005G016082P03AtanDown ^ 2)) = N3.frac (245602611767908780009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (245602611767908780009 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (245602611767908780009 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G016082P03AtanP0 * (q11EdgeS005G016082P03AtanDown ^ 2)) = q11EdgeS005G016082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G016082P03AtanDown ^ 2) 0 q11EdgeS005G016082P03AtanP0 q11EdgeS005G016082P03AtanP1 q11EdgeS005G016082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_4316f9b5ceef66df : q11EdgeS005G016082P03AtanP2 = N3.frac (60320642907218124349753901412910758040081) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G016082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082P03AtanP2_exact : (q11EdgeS005G016082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G016082P03AtanP2 := by
  have hBridge1 : q11EdgeS005G016082P03AtanP2 = N3.frac (60320642907218124349753901412910758040081) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4316f9b5ceef66df
  have hBridge2 : q11EdgeS005G016082P03AtanP1 = N3.frac (245602611767908780009) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9d96c9f035f11051
  have hBridge3 : q11EdgeS005G016082P03AtanDown = N3.frac (15671713747) (1099511627776) := by simp only [q11EdgeS005G016082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15671713747 : Int) * (15671713747 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (245602611767908780009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G016082P03AtanDown * q11EdgeS005G016082P03AtanDown) = N3.frac (245602611767908780009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G016082P03AtanDown ^ 2) = (q11EdgeS005G016082P03AtanDown * q11EdgeS005G016082P03AtanDown) := pow_two q11EdgeS005G016082P03AtanDown
  have hBridge10 : (q11EdgeS005G016082P03AtanDown ^ 2) = N3.frac (245602611767908780009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (245602611767908780009 : Int) * (245602611767908780009 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (60320642907218124349753901412910758040081 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G016082P03AtanP1 * (q11EdgeS005G016082P03AtanDown ^ 2)) = N3.frac (60320642907218124349753901412910758040081) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (60320642907218124349753901412910758040081 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (60320642907218124349753901412910758040081 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G016082P03AtanP1 * (q11EdgeS005G016082P03AtanDown ^ 2)) = q11EdgeS005G016082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G016082P03AtanDown ^ 2) 1 q11EdgeS005G016082P03AtanP1 q11EdgeS005G016082P03AtanP2 q11EdgeS005G016082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_be00c4ba84c4b699 : q11EdgeS005G016082P03AtanP3 = N3.frac (14814907441532153391062644243920246138009497819640988633540729) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G016082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082P03AtanP3_exact : (q11EdgeS005G016082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G016082P03AtanP3 := by
  have hBridge1 : q11EdgeS005G016082P03AtanP3 = N3.frac (14814907441532153391062644243920246138009497819640988633540729) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_be00c4ba84c4b699
  have hBridge2 : q11EdgeS005G016082P03AtanP2 = N3.frac (60320642907218124349753901412910758040081) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4316f9b5ceef66df
  have hBridge3 : q11EdgeS005G016082P03AtanDown = N3.frac (15671713747) (1099511627776) := by simp only [q11EdgeS005G016082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15671713747 : Int) * (15671713747 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (245602611767908780009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G016082P03AtanDown * q11EdgeS005G016082P03AtanDown) = N3.frac (245602611767908780009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G016082P03AtanDown ^ 2) = (q11EdgeS005G016082P03AtanDown * q11EdgeS005G016082P03AtanDown) := pow_two q11EdgeS005G016082P03AtanDown
  have hBridge10 : (q11EdgeS005G016082P03AtanDown ^ 2) = N3.frac (245602611767908780009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (60320642907218124349753901412910758040081 : Int) * (245602611767908780009 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (14814907441532153391062644243920246138009497819640988633540729 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G016082P03AtanP2 * (q11EdgeS005G016082P03AtanDown ^ 2)) = N3.frac (14814907441532153391062644243920246138009497819640988633540729) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14814907441532153391062644243920246138009497819640988633540729 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (14814907441532153391062644243920246138009497819640988633540729 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G016082P03AtanP2 * (q11EdgeS005G016082P03AtanDown ^ 2)) = q11EdgeS005G016082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G016082P03AtanDown ^ 2) 2 q11EdgeS005G016082P03AtanP2 q11EdgeS005G016082P03AtanP3 q11EdgeS005G016082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_12005e7404f65f18 : q11EdgeS005G016082P03AtanP4 = N3.frac (3638579960740124212670700899148500752700181434636501205354182317196316184402486561) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G016082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082P03AtanP4_exact : (q11EdgeS005G016082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G016082P03AtanP4 := by
  have hBridge1 : q11EdgeS005G016082P03AtanP4 = N3.frac (3638579960740124212670700899148500752700181434636501205354182317196316184402486561) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_12005e7404f65f18
  have hBridge2 : q11EdgeS005G016082P03AtanP3 = N3.frac (14814907441532153391062644243920246138009497819640988633540729) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_be00c4ba84c4b699
  have hBridge3 : q11EdgeS005G016082P03AtanDown = N3.frac (15671713747) (1099511627776) := by simp only [q11EdgeS005G016082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15671713747 : Int) * (15671713747 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (245602611767908780009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G016082P03AtanDown * q11EdgeS005G016082P03AtanDown) = N3.frac (245602611767908780009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G016082P03AtanDown ^ 2) = (q11EdgeS005G016082P03AtanDown * q11EdgeS005G016082P03AtanDown) := pow_two q11EdgeS005G016082P03AtanDown
  have hBridge10 : (q11EdgeS005G016082P03AtanDown ^ 2) = N3.frac (245602611767908780009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (14814907441532153391062644243920246138009497819640988633540729 : Int) * (245602611767908780009 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (3638579960740124212670700899148500752700181434636501205354182317196316184402486561 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G016082P03AtanP3 * (q11EdgeS005G016082P03AtanDown ^ 2)) = N3.frac (3638579960740124212670700899148500752700181434636501205354182317196316184402486561) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3638579960740124212670700899148500752700181434636501205354182317196316184402486561 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (3638579960740124212670700899148500752700181434636501205354182317196316184402486561 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G016082P03AtanP3 * (q11EdgeS005G016082P03AtanDown ^ 2)) = q11EdgeS005G016082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G016082P03AtanDown ^ 2) 3 q11EdgeS005G016082P03AtanP3 q11EdgeS005G016082P03AtanP4 q11EdgeS005G016082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_1ed1db28c736454a : q11EdgeS005G016082P03AtanP5 = N3.frac (893644741484149497713387324877999048722694420447865069964301373857233576414791996787546100683527959049) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G016082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082P03AtanP5_exact : (q11EdgeS005G016082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G016082P03AtanP5 := by
  have hBridge1 : q11EdgeS005G016082P03AtanP5 = N3.frac (893644741484149497713387324877999048722694420447865069964301373857233576414791996787546100683527959049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1ed1db28c736454a
  have hBridge2 : q11EdgeS005G016082P03AtanP4 = N3.frac (3638579960740124212670700899148500752700181434636501205354182317196316184402486561) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_12005e7404f65f18
  have hBridge3 : q11EdgeS005G016082P03AtanDown = N3.frac (15671713747) (1099511627776) := by simp only [q11EdgeS005G016082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15671713747 : Int) * (15671713747 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (245602611767908780009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G016082P03AtanDown * q11EdgeS005G016082P03AtanDown) = N3.frac (245602611767908780009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G016082P03AtanDown ^ 2) = (q11EdgeS005G016082P03AtanDown * q11EdgeS005G016082P03AtanDown) := pow_two q11EdgeS005G016082P03AtanDown
  have hBridge10 : (q11EdgeS005G016082P03AtanDown ^ 2) = N3.frac (245602611767908780009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3638579960740124212670700899148500752700181434636501205354182317196316184402486561 : Int) * (245602611767908780009 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (893644741484149497713387324877999048722694420447865069964301373857233576414791996787546100683527959049 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G016082P03AtanP4 * (q11EdgeS005G016082P03AtanDown ^ 2)) = N3.frac (893644741484149497713387324877999048722694420447865069964301373857233576414791996787546100683527959049) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (893644741484149497713387324877999048722694420447865069964301373857233576414791996787546100683527959049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (893644741484149497713387324877999048722694420447865069964301373857233576414791996787546100683527959049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G016082P03AtanP4 * (q11EdgeS005G016082P03AtanDown ^ 2)) = q11EdgeS005G016082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G016082P03AtanDown ^ 2) 4 q11EdgeS005G016082P03AtanP4 q11EdgeS005G016082P03AtanP5 q11EdgeS005G016082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_821395b3c734f82a : q11EdgeS005G016082P03AtanP6 = N3.frac (219481482501164774947297889444399218615758348886834272716361463475155804785051775637359733005364924774668512974359301851441) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G016082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082P03AtanP6_exact : (q11EdgeS005G016082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G016082P03AtanP6 := by
  have hBridge1 : q11EdgeS005G016082P03AtanP6 = N3.frac (219481482501164774947297889444399218615758348886834272716361463475155804785051775637359733005364924774668512974359301851441) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_821395b3c734f82a
  have hBridge2 : q11EdgeS005G016082P03AtanP5 = N3.frac (893644741484149497713387324877999048722694420447865069964301373857233576414791996787546100683527959049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1ed1db28c736454a
  have hBridge3 : q11EdgeS005G016082P03AtanDown = N3.frac (15671713747) (1099511627776) := by simp only [q11EdgeS005G016082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15671713747 : Int) * (15671713747 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (245602611767908780009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G016082P03AtanDown * q11EdgeS005G016082P03AtanDown) = N3.frac (245602611767908780009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G016082P03AtanDown ^ 2) = (q11EdgeS005G016082P03AtanDown * q11EdgeS005G016082P03AtanDown) := pow_two q11EdgeS005G016082P03AtanDown
  have hBridge10 : (q11EdgeS005G016082P03AtanDown ^ 2) = N3.frac (245602611767908780009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (893644741484149497713387324877999048722694420447865069964301373857233576414791996787546100683527959049 : Int) * (245602611767908780009 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (219481482501164774947297889444399218615758348886834272716361463475155804785051775637359733005364924774668512974359301851441 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G016082P03AtanP5 * (q11EdgeS005G016082P03AtanDown ^ 2)) = N3.frac (219481482501164774947297889444399218615758348886834272716361463475155804785051775637359733005364924774668512974359301851441) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (219481482501164774947297889444399218615758348886834272716361463475155804785051775637359733005364924774668512974359301851441 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (219481482501164774947297889444399218615758348886834272716361463475155804785051775637359733005364924774668512974359301851441 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G016082P03AtanP5 * (q11EdgeS005G016082P03AtanDown ^ 2)) = q11EdgeS005G016082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G016082P03AtanDown ^ 2) 5 q11EdgeS005G016082P03AtanP5 q11EdgeS005G016082P03AtanP6 q11EdgeS005G016082P03AtanP5_exact hBridge19
def q11EdgeS005G016082P03AtanSeries : QI := ⟨((2203594059284465571773729190383631642020896100003946678183674955275451477785338259407438835374948622117107647261207900809294157797787354776359830185680124768773 : Rat) / (45045 * 2 ^ 520)), ((2203594059425084735222736897227413710563482358592066434970584479670201866203799074842999402671966210567548717099688959201574174684458996660521714872069179575803 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS005G016082P03AtanShifted : QI := ⟨((2203594059284465571773729190383631642020896100003946678183674955275451477785338259407438835374948622117107647261207900809294157797787354776359830185680124768773 : Rat) / (45045 * 2 ^ 520)), ((2203594059425084735222736897227413710563482358592066434970584479670201866203799074842999402671966210567548717099688959201574174684458996660521714872069179575803 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS005G016082P03AtanPositive : QI := ⟨((2203594059284465571773729190383631642020896100003946678183674955275451477785338259407438835374948622117107647261207900809294157797787354776359830185680124768773 : Rat) / (45045 * 2 ^ 520)), ((2203594059425084735222736897227413710563482358592066434970584479670201866203799074842999402671966210567548717099688959201574174684458996660521714872069179575803 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS005G016082P03AtanValue : QI := ⟨((-15670652601 : Rat) / 1099511627776), ((-15670652599 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_95cee9ac3a17a182 : q11EdgeS005G016082P03AtanSeries.lo = N3.frac (2203594059284465571773729190383631642020896100003946678183674955275451477785338259407438835374948622117107647261207900809294157797787354776359830185680124768773) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G016082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1ae26a457b98ec03 : q11EdgeS005G016082P03AtanSeries.hi = N3.frac (2203594059425084735222736897227413710563482358592066434970584479670201866203799074842999402671966210567548717099688959201574174684458996660521714872069179575803) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G016082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082P03AtanSeries_exact : atser q11EdgeS005G016082P03AtanRatio = q11EdgeS005G016082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G016082P03AtanRatio q11EdgeS005G016082P03AtanDown q11EdgeS005G016082P03AtanUp q11EdgeS005G016082P03AtanH0 q11EdgeS005G016082P03AtanP6 q11EdgeS005G016082P03AtanSeries
    q11EdgeS005G016082P03AtanDown_exact q11EdgeS005G016082P03AtanUp_exact q11EdgeS005G016082P03AtanH0_exact q11EdgeS005G016082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G016082P03AtanDown = N3.frac (15671713747) (1099511627776) := by simp only [q11EdgeS005G016082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G016082P03AtanUp = N3.frac (3917928437) (274877906944) := by simp only [q11EdgeS005G016082P03AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G016082P03AtanH0 = N3.frac (8946889983804619483193457248243241091064142212490366116707959347856611803975636278300756420606666480565288576477853238324973) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ee3fd81efd84d962
  have hBridge7 : q11EdgeS005G016082P03AtanP6 = N3.frac (219481482501164774947297889444399218615758348886834272716361463475155804785051775637359733005364924774668512974359301851441) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_821395b3c734f82a
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1099511627776 ≤ (15671713747 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G016082P03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (15671713747 : Int) * (8946889983804619483193457248243241091064142212490366116707959347856611803975636278300756420606666480565288576477853238324973 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (140213098752087462516866939417750393006665196370248265776275132896121618193207448315717882197320009163319141315010033436105946617503831 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G016082P03AtanDown * q11EdgeS005G016082P03AtanH0) = N3.frac (140213098752087462516866939417750393006665196370248265776275132896121618193207448315717882197320009163319141315010033436105946617503831) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (15671713747 : Int) * (219481482501164774947297889444399218615758348886834272716361463475155804785051775637359733005364924774668512974359301851441 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (3439650966525443947053729534509877426536638427079822819039748978964637618816744292362770214524427116342793412148314529342550471459427 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G016082P03AtanDown * q11EdgeS005G016082P03AtanP6) = N3.frac (3439650966525443947053729534509877426536638427079822819039748978964637618816744292362770214524427116342793412148314529342550471459427) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (3439650966525443947053729534509877426536638427079822819039748978964637618816744292362770214524427116342793412148314529342550471459427 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (3439650966525443947053729534509877426536638427079822819039748978964637618816744292362770214524427116342793412148314529342550471459427 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G016082P03AtanDown * q11EdgeS005G016082P03AtanP6) / (13 : Rat)) = N3.frac (3439650966525443947053729534509877426536638427079822819039748978964637618816744292362770214524427116342793412148314529342550471459427) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((140213098752087462516866939417750393006665196370248265776275132896121618193207448315717882197320009163319141315010033436105946617503831 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (3439650966525443947053729534509877426536638427079822819039748978964637618816744292362770214524427116342793412148314529342550471459427 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2203594059284465571773729190383631642020896100003946678183674955275451477785338259407438835374948622117107647261207900809294157797787354776359830185680124768773 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G016082P03AtanDown * q11EdgeS005G016082P03AtanH0) - ((q11EdgeS005G016082P03AtanDown * q11EdgeS005G016082P03AtanP6) / (13 : Rat))) = N3.frac (2203594059284465571773729190383631642020896100003946678183674955275451477785338259407438835374948622117107647261207900809294157797787354776359830185680124768773) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((140213098752087462516866939417750393006665196370248265776275132896121618193207448315717882197320009163319141315010033436105946617503831 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (3439650966525443947053729534509877426536638427079822819039748978964637618816744292362770214524427116342793412148314529342550471459427 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2203594059284465571773753027164829663347449182349620831634240854179751140957474204867863060313647022155053721258794555089210413356133542596048174060447338597883 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G016082P03AtanDown * q11EdgeS005G016082P03AtanH0) + ((q11EdgeS005G016082P03AtanDown * q11EdgeS005G016082P03AtanP6) / (13 : Rat))) = N3.frac (2203594059284465571773753027164829663347449182349620831634240854179751140957474204867863060313647022155053721258794555089210413356133542596048174060447338597883) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((3917928437 : Int) * 1099511627776 - (15671713747 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := by decide +kernel
  have hBridge43 : (q11EdgeS005G016082P03AtanUp - q11EdgeS005G016082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((2203594059284465571773753027164829663347449182349620831634240854179751140957474204867863060313647022155053721258794555089210413356133542596048174060447338597883 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2203594059425084735222736897227413710563482358592066434970584479670201866203799074842999402671966210567548717099688959201574174684458996660521714872069179575803 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G016082P03AtanDown * q11EdgeS005G016082P03AtanH0) + ((q11EdgeS005G016082P03AtanDown * q11EdgeS005G016082P03AtanP6) / (13 : Rat))) + (q11EdgeS005G016082P03AtanUp - q11EdgeS005G016082P03AtanDown)) = N3.frac (2203594059425084735222736897227413710563482358592066434970584479670201866203799074842999402671966210567548717099688959201574174684458996660521714872069179575803) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G016082P03AtanSeries.lo = N3.frac (2203594059284465571773729190383631642020896100003946678183674955275451477785338259407438835374948622117107647261207900809294157797787354776359830185680124768773) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_95cee9ac3a17a182
  have hBridge52 : q11EdgeS005G016082P03AtanSeries.hi = N3.frac (2203594059425084735222736897227413710563482358592066434970584479670201866203799074842999402671966210567548717099688959201574174684458996660521714872069179575803) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1ae26a457b98ec03
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (2203594059284465571773729190383631642020896100003946678183674955275451477785338259407438835374948622117107647261207900809294157797787354776359830185680124768773 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (2203594059284465571773729190383631642020896100003946678183674955275451477785338259407438835374948622117107647261207900809294157797787354776359830185680124768773 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G016082P03AtanDown * q11EdgeS005G016082P03AtanH0) - ((q11EdgeS005G016082P03AtanDown * q11EdgeS005G016082P03AtanP6) / (13 : Rat))) = q11EdgeS005G016082P03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (2203594059425084735222736897227413710563482358592066434970584479670201866203799074842999402671966210567548717099688959201574174684458996660521714872069179575803 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (2203594059425084735222736897227413710563482358592066434970584479670201866203799074842999402671966210567548717099688959201574174684458996660521714872069179575803 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G016082P03AtanDown * q11EdgeS005G016082P03AtanH0) + ((q11EdgeS005G016082P03AtanDown * q11EdgeS005G016082P03AtanP6) / (13 : Rat))) + (q11EdgeS005G016082P03AtanUp - q11EdgeS005G016082P03AtanDown)) = q11EdgeS005G016082P03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_1c1d19dde20a320f : q11EdgeS005G016082P03AtanShifted.lo = N3.frac (2203594059284465571773729190383631642020896100003946678183674955275451477785338259407438835374948622117107647261207900809294157797787354776359830185680124768773) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G016082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f3c58093c663bf61 : q11EdgeS005G016082P03AtanShifted.hi = N3.frac (2203594059425084735222736897227413710563482358592066434970584479670201866203799074842999402671966210567548717099688959201574174684458996660521714872069179575803) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G016082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082P03AtanShifted_exact : atanS q11EdgeS005G016082P03AtanReduced = q11EdgeS005G016082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G016082P03AtanReduced q11EdgeS005G016082P03AtanRatio q11EdgeS005G016082P03AtanIndex q11EdgeS005G016082P03AtanSeries q11EdgeS005G016082P03AtanShifted
    q11EdgeS005G016082P03AtanIndex_exact q11EdgeS005G016082P03AtanRatio_exact q11EdgeS005G016082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G016082P03AtanSeries.lo = N3.frac (2203594059284465571773729190383631642020896100003946678183674955275451477785338259407438835374948622117107647261207900809294157797787354776359830185680124768773) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_95cee9ac3a17a182
  have hBridge5 : q11EdgeS005G016082P03AtanSeries.hi = N3.frac (2203594059425084735222736897227413710563482358592066434970584479670201866203799074842999402671966210567548717099688959201574174684458996660521714872069179575803) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1ae26a457b98ec03
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (2203594059284465571773729190383631642020896100003946678183674955275451477785338259407438835374948622117107647261207900809294157797787354776359830185680124768773 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2203594059284465571773729190383631642020896100003946678183674955275451477785338259407438835374948622117107647261207900809294157797787354776359830185680124768773 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS005G016082P03AtanSeries.lo) = N3.frac (2203594059284465571773729190383631642020896100003946678183674955275451477785338259407438835374948622117107647261207900809294157797787354776359830185680124768773) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (2203594059425084735222736897227413710563482358592066434970584479670201866203799074842999402671966210567548717099688959201574174684458996660521714872069179575803 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2203594059425084735222736897227413710563482358592066434970584479670201866203799074842999402671966210567548717099688959201574174684458996660521714872069179575803 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS005G016082P03AtanSeries.hi) = N3.frac (2203594059425084735222736897227413710563482358592066434970584479670201866203799074842999402671966210567548717099688959201574174684458996660521714872069179575803) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS005G016082P03AtanShifted.lo = N3.frac (2203594059284465571773729190383631642020896100003946678183674955275451477785338259407438835374948622117107647261207900809294157797787354776359830185680124768773) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1c1d19dde20a320f
  have hBridge17 : q11EdgeS005G016082P03AtanShifted.hi = N3.frac (2203594059425084735222736897227413710563482358592066434970584479670201866203799074842999402671966210567548717099688959201574174684458996660521714872069179575803) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f3c58093c663bf61
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (2203594059284465571773729190383631642020896100003946678183674955275451477785338259407438835374948622117107647261207900809294157797787354776359830185680124768773 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (2203594059284465571773729190383631642020896100003946678183674955275451477785338259407438835374948622117107647261207900809294157797787354776359830185680124768773 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS005G016082P03AtanSeries.lo) = q11EdgeS005G016082P03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (2203594059425084735222736897227413710563482358592066434970584479670201866203799074842999402671966210567548717099688959201574174684458996660521714872069179575803 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (2203594059425084735222736897227413710563482358592066434970584479670201866203799074842999402671966210567548717099688959201574174684458996660521714872069179575803 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS005G016082P03AtanSeries.hi) = q11EdgeS005G016082P03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS005G016082P03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_9f58d766f588d811 : q11EdgeS005G016082P03AtanPositive.lo = N3.frac (2203594059284465571773729190383631642020896100003946678183674955275451477785338259407438835374948622117107647261207900809294157797787354776359830185680124768773) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G016082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1d4ff88d1e3b8114 : q11EdgeS005G016082P03AtanPositive.hi = N3.frac (2203594059425084735222736897227413710563482358592066434970584479670201866203799074842999402671966210567548717099688959201574174684458996660521714872069179575803) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G016082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082P03AtanPositive_exact : atanP q11EdgeS005G016082P03AtanMagnitude = q11EdgeS005G016082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G016082P03AtanMagnitude q11EdgeS005G016082P03AtanReduced q11EdgeS005G016082P03AtanShifted q11EdgeS005G016082P03AtanPositive
    q11EdgeS005G016082P03AtanReduced_exact q11EdgeS005G016082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G016082P03AtanMagnitude = N3.frac (209047973878425283) (14666594971250000000) := by simp only [q11EdgeS005G016082P03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (14666594971250000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (209047973878425283 : Int) * 1 ≤ (1 : Int) * 14666594971250000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G016082P03AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G016082P03AtanShifted.lo = N3.frac (2203594059284465571773729190383631642020896100003946678183674955275451477785338259407438835374948622117107647261207900809294157797787354776359830185680124768773) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1c1d19dde20a320f
  have hBridge10 : q11EdgeS005G016082P03AtanShifted.hi = N3.frac (2203594059425084735222736897227413710563482358592066434970584479670201866203799074842999402671966210567548717099688959201574174684458996660521714872069179575803) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f3c58093c663bf61
  have hBridge11 : q11EdgeS005G016082P03AtanPositive.lo = N3.frac (2203594059284465571773729190383631642020896100003946678183674955275451477785338259407438835374948622117107647261207900809294157797787354776359830185680124768773) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9f58d766f588d811
  have hBridge12 : q11EdgeS005G016082P03AtanPositive.hi = N3.frac (2203594059425084735222736897227413710563482358592066434970584479670201866203799074842999402671966210567548717099688959201574174684458996660521714872069179575803) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1d4ff88d1e3b8114
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt15 : (2203594059284465571773729190383631642020896100003946678183674955275451477785338259407438835374948622117107647261207900809294157797787354776359830185680124768773 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (2203594059284465571773729190383631642020896100003946678183674955275451477785338259407438835374948622117107647261207900809294157797787354776359830185680124768773 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G016082P03AtanShifted.lo = q11EdgeS005G016082P03AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (2203594059425084735222736897227413710563482358592066434970584479670201866203799074842999402671966210567548717099688959201574174684458996660521714872069179575803 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (2203594059425084735222736897227413710563482358592066434970584479670201866203799074842999402671966210567548717099688959201574174684458996660521714872069179575803 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G016082P03AtanShifted.hi = q11EdgeS005G016082P03AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G016082P03AtanValue_exact : atanI q11EdgeS005G016082P03AtanArgument = q11EdgeS005G016082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G016082P03AtanArgument q11EdgeS005G016082P03AtanMagnitude q11EdgeS005G016082P03AtanPositive q11EdgeS005G016082P03AtanValue
    q11EdgeS005G016082P03AtanMagnitude_exact q11EdgeS005G016082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G016082P03AtanArgument = N3.frac (-209047973878425283) (14666594971250000000) := by simp only [q11EdgeS005G016082P03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (14666594971250000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-209047973878425283 : Int) * 1 < (0 : Int) * 14666594971250000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G016082P03AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G016082P03AtanPositive.lo = N3.frac (2203594059284465571773729190383631642020896100003946678183674955275451477785338259407438835374948622117107647261207900809294157797787354776359830185680124768773) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9f58d766f588d811
  have hBridge10 : q11EdgeS005G016082P03AtanPositive.hi = N3.frac (2203594059425084735222736897227413710563482358592066434970584479670201866203799074842999402671966210567548717099688959201574174684458996660521714872069179575803) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1d4ff88d1e3b8114
  have hBridge11 : (-q11EdgeS005G016082P03AtanPositive.hi) = N3.frac (-2203594059425084735222736897227413710563482358592066434970584479670201866203799074842999402671966210567548717099688959201574174684458996660521714872069179575803) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (2203594059425084735222736897227413710563482358592066434970584479670201866203799074842999402671966210567548717099688959201574174684458996660521714872069179575803) (((45045 * 2 ^ 520 : Nat) : Int)))
  have hInt12 : 0 < ((45045 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (-15670652601 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) ≤ (-2203594059425084735222736897227413710563482358592066434970584479670201866203799074842999402671966210567548717099688959201574174684458996660521714872069179575803 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 29883053664371354096872621336369068085284965574611033687053554355826077874017143281487785744469081849375542990245443788938397807674906979324755486686028645793792 rfl
  have hInt14 : (-2203594059425084735222736897227413710563482358592066434970584479670201866203799074842999402671966210567548717099688959201574174684458996660521714872069179575803 : Int) * 1099511627776 < ((-15670652601 : Int)+1) * ((45045 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 124729351635920303208807239410941610650665890972866562396033248903680318474056565152442563762328528365100613183069183836202682167048711130943943065500610228912127 rfl
  have hBridge15 : (rdn (-q11EdgeS005G016082P03AtanPositive.hi)) = N3.frac (-15670652601) 1099511627776 := root129_rdn_cert (-15670652601 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G016082P03AtanPositive.lo) = N3.frac (-2203594059284465571773729190383631642020896100003946678183674955275451477785338259407438835374948622117107647261207900809294157797787354776359830185680124768773) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (2203594059284465571773729190383631642020896100003946678183674955275451477785338259407438835374948622117107647261207900809294157797787354776359830185680124768773) (((45045 * 2 ^ 520 : Nat) : Int)))
  have hInt17 : 0 < ((45045 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt18 : ((-15670652599 : Int)-1) * ((45045 * 2 ^ 520 : Nat) : Int) < (-2203594059284465571773729190383631642020896100003946678183674955275451477785338259407438835374948622117107647261207900809294157797787354776359830185680124768773 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 29883053664397562914968598116517810506447322347133552339676731855509790953968940631339237384917989838170592733169923082858422519824662334083693857007022639153151 rfl
  have hInt19 : (-2203594059284465571773729190383631642020896100003946678183674955275451477785338259407438835374948622117107647261207900809294157797787354776359830185680124768773 : Int) * 1099511627776 ≤ (-15670652599 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 124729351635894094390711262630792868229503534200344043743410071403996605394104767802591112121879620376305563440144704542282657454898955776185004695179616235552768 rfl
  have hBridge20 : (rup (-q11EdgeS005G016082P03AtanPositive.lo)) = N3.frac (-15670652599) 1099511627776 := root129_rup_cert (-15670652599 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G016082P03AtanValue.lo = N3.frac (-15670652601) (1099511627776) := by simp only [q11EdgeS005G016082P03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G016082P03AtanValue.hi = N3.frac (-15670652599) (1099511627776) := by simp only [q11EdgeS005G016082P03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-15670652601 : Int) * 1099511627776 = (-15670652601 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G016082P03AtanPositive.hi)) = q11EdgeS005G016082P03AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-15670652599 : Int) * 1099511627776 = (-15670652599 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G016082P03AtanPositive.lo)) = q11EdgeS005G016082P03AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G016082P03 : EV := ⟨⟨((-46900221 : Rat) / 68719476736), ((-750403533 : Rat) / 1099511627776)⟩, ⟨((100739374473 : Rat) / 2199023255552), ((100739374475 : Rat) / 2199023255552)⟩, ⟨((-15670652601 : Rat) / 1099511627776), ((-15670652599 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G016082P03AtU_exact : edge q11EdgeS005G016082P03U q11EdgeS005G016082Y = q11EdgeS005G016082P03 := by
  refine q11Edge082_exact q11EdgeS005G016082P03U q11EdgeS005G016082Y q11EdgeS005G016082P03LogArgument q11EdgeS005G016082P03AtanArgument q11EdgeS005G016082P03LogValue q11EdgeS005G016082P03AtanValue q11EdgeS005G016082P03
    q11EdgeS005G016082P03LogArgument_exact q11EdgeS005G016082P03AtanArgument_exact q11EdgeS005G016082P03LogValue_exact q11EdgeS005G016082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G016082P03U = N3.frac (-627143921635275849) (42033854388074401250) := by simp only [q11EdgeS005G016082P03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G016082Y = N3.frac (35199827931000000) (33627083510459521) := by simp only [q11EdgeS005G016082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (42033854388074401250 : Int) := by decide +kernel
  have hInt17 : 0 < (1 : Int) := by decide +kernel
  have hInt18 : (-627143921635275849 : Int) * 1 < (0 : Int) * 42033854388074401250 := by decide +kernel
  have hBridge19 : q11EdgeS005G016082P03U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (33627083510459521 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 33627083510459521 ≤ (35199827931000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G016082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G016082P03LogValue.lo = N3.frac (100739374473) (1099511627776) := by simp only [q11EdgeS005G016082P03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G016082P03LogValue.hi = N3.frac (100739374475) (1099511627776) := by simp only [q11EdgeS005G016082P03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (100739374473 : Int) * (2199023255552 : Int) = (100739374473 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082P03LogValue.lo) = N3.frac (100739374473) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (100739374475 : Int) * (2199023255552 : Int) = (100739374475 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082P03LogValue.hi) = N3.frac (100739374475) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G016082P03AtanValue.lo = N3.frac (-15670652601) (1099511627776) := by simp only [q11EdgeS005G016082P03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G016082P03AtanValue.hi = N3.frac (-15670652599) (1099511627776) := by simp only [q11EdgeS005G016082P03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((100739374475 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-2098283881077 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082P03LogValue.hi) - (1 : Rat)) = N3.frac (-2098283881077) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (42033854388074401250 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (92433423319862090641168138240000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-627143921635275849 : Int) * (-2098283881077 : Int) * (92433423319862090641168138240000 : Int) = (1315925981882716556911206209373 : Int) * 42033854388074401250 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G016082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082P03LogValue.hi) - (1 : Rat))) = N3.frac (1315925981882716556911206209373) (92433423319862090641168138240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (33627083510459521 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (577708895749138066507300864 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (35199827931000000 : Int) * (-15670652601 : Int) * (577708895749138066507300864 : Int) = (-8618816798776212477046875 : Int) * 33627083510459521 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G016082Y * q11EdgeS005G016082P03AtanValue.lo) = N3.frac (-8618816798776212477046875) (577708895749138066507300864) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (92433423319862090641168138240000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (577708895749138066507300864 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (92433423319862090641168138240000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((1315925981882716556911206209373 : Int) * 577708895749138066507300864 + (-8618816798776212477046875 : Int) * 92433423319862090641168138240000) * (92433423319862090641168138240000 : Int) = (-63084705921477439416293790627 : Int) * 92433423319862090641168138240000 * 577708895749138066507300864 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G016082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G016082Y * q11EdgeS005G016082P03AtanValue.lo)) = N3.frac (-63084705921477439416293790627) (92433423319862090641168138240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((100739374473 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-2098283881079 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082P03LogValue.lo) - (1 : Rat)) = N3.frac (-2098283881079) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (42033854388074401250 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (92433423319862090641168138240000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-627143921635275849 : Int) * (-2098283881079 : Int) * (92433423319862090641168138240000 : Int) = (1315925981883970844754476761071 : Int) * 42033854388074401250 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G016082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082P03LogValue.lo) - (1 : Rat))) = N3.frac (1315925981883970844754476761071) (92433423319862090641168138240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (33627083510459521 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (19920996405142691948527616 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (35199827931000000 : Int) * (-15670652599 : Int) * (19920996405142691948527616 : Int) = (-297200579230214408765625 : Int) * 33627083510459521 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G016082Y * q11EdgeS005G016082P03AtanValue.hi) = N3.frac (-297200579230214408765625) (19920996405142691948527616) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (92433423319862090641168138240000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (19920996405142691948527616 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (92433423319862090641168138240000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((1315925981883970844754476761071 : Int) * 19920996405142691948527616 + (-297200579230214408765625 : Int) * 92433423319862090641168138240000) * (92433423319862090641168138240000 : Int) = (-63084705744224011918023238929 : Int) * 92433423319862090641168138240000 * 19920996405142691948527616 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G016082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G016082Y * q11EdgeS005G016082P03AtanValue.hi)) = N3.frac (-63084705744224011918023238929) (92433423319862090641168138240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (92433423319862090641168138240000 : Nat) := by decide +kernel
  have hInt79 : (-750403536 : Int) * 92433423319862090641168138240000 ≤ (-63084705921477439416293790627 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (-63084705921477439416293790627 : Int) * 1099511627776 < ((-750403536 : Int)+1) * 92433423319862090641168138240000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G016082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G016082Y * q11EdgeS005G016082P03AtanValue.lo))) = N3.frac (-750403536) 1099511627776 := root129_rdn_cert (-750403536 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (92433423319862090641168138240000 : Nat) := by decide +kernel
  have hInt83 : ((-750403533 : Int)-1) * 92433423319862090641168138240000 < (-63084705744224011918023238929 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (-63084705744224011918023238929 : Int) * 1099511627776 ≤ (-750403533 : Int) * 92433423319862090641168138240000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G016082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G016082Y * q11EdgeS005G016082P03AtanValue.hi))) = N3.frac (-750403533) 1099511627776 := root129_rup_cert (-750403533 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G016082P03.g.lo = N3.frac (-46900221) (68719476736) := by simp only [q11EdgeS005G016082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (-750403536 : Int) * 68719476736 = (-46900221 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G016082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G016082Y * q11EdgeS005G016082P03AtanValue.lo))) = q11EdgeS005G016082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G016082P03.g.hi = N3.frac (-750403533) (1099511627776) := by simp only [q11EdgeS005G016082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (-750403533 : Int) * 1099511627776 = (-750403533 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G016082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G016082Y * q11EdgeS005G016082P03AtanValue.hi))) = q11EdgeS005G016082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G016082P03.l.lo = N3.frac (100739374473) (2199023255552) := by simp only [q11EdgeS005G016082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (100739374473 : Int) * 2199023255552 = (100739374473 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082P03LogValue.lo) = q11EdgeS005G016082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G016082P03.l.hi = N3.frac (100739374475) (2199023255552) := by simp only [q11EdgeS005G016082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (100739374475 : Int) * 2199023255552 = (100739374475 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082P03LogValue.hi) = q11EdgeS005G016082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G016082P03.a.lo = N3.frac (-15670652601) (1099511627776) := by simp only [q11EdgeS005G016082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-15670652601 : Int) * 1099511627776 = (-15670652601 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G016082P03AtanValue.lo = q11EdgeS005G016082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G016082P03.a.hi = N3.frac (-15670652599) (1099511627776) := by simp only [q11EdgeS005G016082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-15670652599 : Int) * 1099511627776 = (-15670652599 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G016082P03AtanValue.hi = q11EdgeS005G016082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G016082P03_exact : edge (q11EdgeS005G016082X - pinnedEdge 3) q11EdgeS005G016082Y = q11EdgeS005G016082P03 := by
  rw [q11EdgeS005G016082P03U_exact]
  exact q11EdgeS005G016082P03AtU_exact

end Li2Lean.P0.Q11Data
end
