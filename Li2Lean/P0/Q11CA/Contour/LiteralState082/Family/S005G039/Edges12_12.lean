/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S005G039.Coordinates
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

def q11EdgeS005G039082F03U : Rat := ((111234826261645696836317901 : Rat) / 33202592173158307014245000)
def q11EdgeS005G039082F03LogArgument : Rat := ((12374057030924079488320682080825327268235823533045801 : Rat) / 1102412127017073268393229134119529166632920025000000)
def q11EdgeS005G039082F03AtanArgument : Rat := ((37078275420548565612105967 : Rat) / 310994366790050000000000)
theorem q11EdgeS005G039082F03U_exact : q11EdgeS005G039082X + frequencyEdge 3 = q11EdgeS005G039082F03U := by
  have hBridge1 : q11EdgeS005G039082X = N3.frac (-4974246344408377713539599) (33202592173158307014245000) := by simp only [q11EdgeS005G039082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (33202592173158307014245000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (33202592173158307014245000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((-4974246344408377713539599 : Int) * 2 + (7 : Int) * 33202592173158307014245000) * (33202592173158307014245000 : Int) = (111234826261645696836317901 : Int) * 33202592173158307014245000 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeS005G039082X + frequencyEdge 3) = N3.frac (111234826261645696836317901) (33202592173158307014245000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G039082F03U = N3.frac (111234826261645696836317901) (33202592173158307014245000) := by simp only [q11EdgeS005G039082F03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (33202592173158307014245000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (33202592173158307014245000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (111234826261645696836317901 : Int) * 33202592173158307014245000 = (111234826261645696836317901 : Int) * 33202592173158307014245000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G039082X + frequencyEdge 3) = q11EdgeS005G039082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G039082F03LogArgument_exact : q11EdgeS005G039082F03U ^ 2 + q11EdgeS005G039082Y ^ 2 = q11EdgeS005G039082F03LogArgument := by
  have hBridge1 : q11EdgeS005G039082F03U = N3.frac (111234826261645696836317901) (33202592173158307014245000) := by simp only [q11EdgeS005G039082F03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (33202592173158307014245000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (33202592173158307014245000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1102412127017073268393229134119529166632920025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (111234826261645696836317901 : Int) * (111234826261645696836317901 : Int) * (1102412127017073268393229134119529166632920025000000 : Int) = (12373186573458503190931615069802827268235823533045801 : Int) * 33202592173158307014245000 * 33202592173158307014245000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G039082F03U * q11EdgeS005G039082F03U) = N3.frac (12373186573458503190931615069802827268235823533045801) (1102412127017073268393229134119529166632920025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082F03U ^ 2) = (q11EdgeS005G039082F03U * q11EdgeS005G039082F03U) := pow_two q11EdgeS005G039082F03U
  have hBridge8 : (q11EdgeS005G039082F03U ^ 2) = N3.frac (12373186573458503190931615069802827268235823533045801) (1102412127017073268393229134119529166632920025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G039082Y = N3.frac (186596620074030000000) (6640518434631661402849) := by simp only [q11EdgeS005G039082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (6640518434631661402849 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (6640518434631661402849 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (44096485080682930735729165364781166665316801 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (186596620074030000000 : Int) * (186596620074030000000 : Int) * (44096485080682930735729165364781166665316801 : Int) = (34818298623051895562680440900000000000000 : Int) * 6640518434631661402849 * 6640518434631661402849 := by decide +kernel
  have hBridge14 : (q11EdgeS005G039082Y * q11EdgeS005G039082Y) = N3.frac (34818298623051895562680440900000000000000) (44096485080682930735729165364781166665316801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G039082Y ^ 2) = (q11EdgeS005G039082Y * q11EdgeS005G039082Y) := pow_two q11EdgeS005G039082Y
  have hBridge16 : (q11EdgeS005G039082Y ^ 2) = N3.frac (34818298623051895562680440900000000000000) (44096485080682930735729165364781166665316801) := hBridge15.trans hBridge14
  have hInt17 : (1102412127017073268393229134119529166632920025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (44096485080682930735729165364781166665316801 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1102412127017073268393229134119529166632920025000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((12373186573458503190931615069802827268235823533045801 : Int) * 44096485080682930735729165364781166665316801 + (34818298623051895562680440900000000000000 : Int) * 1102412127017073268393229134119529166632920025000000) * (1102412127017073268393229134119529166632920025000000 : Int) = (12374057030924079488320682080825327268235823533045801 : Int) * 1102412127017073268393229134119529166632920025000000 * 44096485080682930735729165364781166665316801 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G039082F03U ^ 2) + (q11EdgeS005G039082Y ^ 2)) = N3.frac (12374057030924079488320682080825327268235823533045801) (1102412127017073268393229134119529166632920025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G039082F03LogArgument = N3.frac (12374057030924079488320682080825327268235823533045801) (1102412127017073268393229134119529166632920025000000) := by simp only [q11EdgeS005G039082F03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1102412127017073268393229134119529166632920025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1102412127017073268393229134119529166632920025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (12374057030924079488320682080825327268235823533045801 : Int) * 1102412127017073268393229134119529166632920025000000 = (12374057030924079488320682080825327268235823533045801 : Int) * 1102412127017073268393229134119529166632920025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G039082F03U ^ 2) + (q11EdgeS005G039082Y ^ 2)) = q11EdgeS005G039082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G039082F03AtanArgument_exact : q11EdgeS005G039082F03U / q11EdgeS005G039082Y = q11EdgeS005G039082F03AtanArgument := by
  have hBridge1 : q11EdgeS005G039082F03U = N3.frac (111234826261645696836317901) (33202592173158307014245000) := by simp only [q11EdgeS005G039082F03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G039082Y = N3.frac (186596620074030000000) (6640518434631661402849) := by simp only [q11EdgeS005G039082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (33202592173158307014245000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6640518434631661402849 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (310994366790050000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (186596620074030000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (111234826261645696836317901 : Int) * 6640518434631661402849 * (310994366790050000000000 : Int) = (37078275420548565612105967 : Int) * 33202592173158307014245000 * (186596620074030000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G039082F03U / q11EdgeS005G039082Y) = N3.frac (37078275420548565612105967) (310994366790050000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G039082F03AtanArgument = N3.frac (37078275420548565612105967) (310994366790050000000000) := by simp only [q11EdgeS005G039082F03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (310994366790050000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (310994366790050000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (37078275420548565612105967 : Int) * 310994366790050000000000 = (37078275420548565612105967 : Int) * 310994366790050000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G039082F03U / q11EdgeS005G039082Y) = q11EdgeS005G039082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G039082F03LogK : Int := 4
def q11EdgeS005G039082F03LogDown : Rat := ((385671884147 : Rat) / 549755813888)
def q11EdgeS005G039082F03LogUp : Rat := ((771343768295 : Rat) / 1099511627776)
def q11EdgeS005G039082F03LogY : Rat := ((-164083929741 : Rat) / 935427698035)
theorem q11EdgeS005G039082F03LogK_exact : logRed q11EdgeS005G039082F03LogArgument = q11EdgeS005G039082F03LogK := by
  have hBridge1 : q11EdgeS005G039082F03LogArgument = N3.frac (12374057030924079488320682080825327268235823533045801) (1102412127017073268393229134119529166632920025000000) := by simp only [q11EdgeS005G039082F03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1102412127017073268393229134119529166632920025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-55059553298651768971238074303202701427916747405799 : Int) * 12374057030924079488320682080825327268235823533045801 + (618017559783401616671400480122088596377697650655032 : Int) * 1102412127017073268393229134119529166632920025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G039082F03LogArgument.num = (12374057030924079488320682080825327268235823533045801 : Int) ∧ q11EdgeS005G039082F03LogArgument.den = (1102412127017073268393229134119529166632920025000000 : Nat) := N3.canonical hInt2 (-55059553298651768971238074303202701427916747405799) (618017559783401616671400480122088596377697650655032) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 173 ≤ 12374057030924079488320682080825327268235823533045801 := by decide +kernel
  have hInt6 : (12374057030924079488320682080825327268235823533045801 : Nat) < 2 ^ (173 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 12374057030924079488320682080825327268235823533045801 = 173 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 169 ≤ 1102412127017073268393229134119529166632920025000000 := by decide +kernel
  have hInt9 : (1102412127017073268393229134119529166632920025000000 : Nat) < 2 ^ (169 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 1102412127017073268393229134119529166632920025000000 = 169 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 4) = 16 := by decide +kernel
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (1102412127017073268393229134119529166632920025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (17638594032273172294291666145912466666126720400000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (16 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (12374057030924079488320682080825327268235823533045801 : Int) * 1 * (17638594032273172294291666145912466666126720400000000 : Int) = (12374057030924079488320682080825327268235823533045801 : Int) * 1102412127017073268393229134119529166632920025000000 * (16 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G039082F03LogArgument / pow2z (4 : Int)) = N3.frac (12374057030924079488320682080825327268235823533045801) (17638594032273172294291666145912466666126720400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (17638594032273172294291666145912466666126720400000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (12374057030924079488320682080825327268235823533045801 : Int) * 3 ≤ (4 : Int) * 17638594032273172294291666145912466666126720400000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G039082F03LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (17638594032273172294291666145912466666126720400000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 17638594032273172294291666145912466666126720400000000 ≤ (12374057030924079488320682080825327268235823533045801 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G039082F03LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (173 : Int) - 169 = 4 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G039082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G039082F03LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 12374057030924079488320682080825327268235823533045801 : Int) - (Nat.log2 1102412127017073268393229134119529166632920025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G039082F03LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS005G039082F03LogDown_exact : rdn (q11EdgeS005G039082F03LogArgument / pow2z q11EdgeS005G039082F03LogK) = q11EdgeS005G039082F03LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 4) = 16 := by decide +kernel
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G039082F03LogK = pow2z (4 : Int) := by simp only [q11EdgeS005G039082F03LogK]
  have hBridge8 : pow2z q11EdgeS005G039082F03LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G039082F03LogArgument = N3.frac (12374057030924079488320682080825327268235823533045801) (1102412127017073268393229134119529166632920025000000) := by simp only [q11EdgeS005G039082F03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1102412127017073268393229134119529166632920025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (17638594032273172294291666145912466666126720400000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (16 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (12374057030924079488320682080825327268235823533045801 : Int) * 1 * (17638594032273172294291666145912466666126720400000000 : Int) = (12374057030924079488320682080825327268235823533045801 : Int) * 1102412127017073268393229134119529166632920025000000 * (16 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G039082F03LogArgument / pow2z q11EdgeS005G039082F03LogK) = N3.frac (12374057030924079488320682080825327268235823533045801) (17638594032273172294291666145912466666126720400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (17638594032273172294291666145912466666126720400000000 : Nat) := by decide +kernel
  have hInt17 : (771343768294 : Int) * 17638594032273172294291666145912466666126720400000000 ≤ (12374057030924079488320682080825327268235823533045801 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (12374057030924079488320682080825327268235823533045801 : Int) * 1099511627776 < ((771343768294 : Int)+1) * 17638594032273172294291666145912466666126720400000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G039082F03LogArgument / pow2z q11EdgeS005G039082F03LogK)) = N3.frac (771343768294) 1099511627776 := root129_rdn_cert (771343768294 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G039082F03LogDown = N3.frac (385671884147) (549755813888) := by simp only [q11EdgeS005G039082F03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (771343768294 : Int) * 549755813888 = (385671884147 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G039082F03LogArgument / pow2z q11EdgeS005G039082F03LogK)) = q11EdgeS005G039082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G039082F03LogUp_exact : rup (q11EdgeS005G039082F03LogArgument / pow2z q11EdgeS005G039082F03LogK) = q11EdgeS005G039082F03LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 4) = 16 := by decide +kernel
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G039082F03LogK = pow2z (4 : Int) := by simp only [q11EdgeS005G039082F03LogK]
  have hBridge8 : pow2z q11EdgeS005G039082F03LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G039082F03LogArgument = N3.frac (12374057030924079488320682080825327268235823533045801) (1102412127017073268393229134119529166632920025000000) := by simp only [q11EdgeS005G039082F03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1102412127017073268393229134119529166632920025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (17638594032273172294291666145912466666126720400000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (16 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (12374057030924079488320682080825327268235823533045801 : Int) * 1 * (17638594032273172294291666145912466666126720400000000 : Int) = (12374057030924079488320682080825327268235823533045801 : Int) * 1102412127017073268393229134119529166632920025000000 * (16 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G039082F03LogArgument / pow2z q11EdgeS005G039082F03LogK) = N3.frac (12374057030924079488320682080825327268235823533045801) (17638594032273172294291666145912466666126720400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (17638594032273172294291666145912466666126720400000000 : Nat) := by decide +kernel
  have hInt17 : ((771343768295 : Int)-1) * 17638594032273172294291666145912466666126720400000000 < (12374057030924079488320682080825327268235823533045801 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (12374057030924079488320682080825327268235823533045801 : Int) * 1099511627776 ≤ (771343768295 : Int) * 17638594032273172294291666145912466666126720400000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G039082F03LogArgument / pow2z q11EdgeS005G039082F03LogK)) = N3.frac (771343768295) 1099511627776 := root129_rup_cert (771343768295 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G039082F03LogUp = N3.frac (771343768295) (1099511627776) := by simp only [q11EdgeS005G039082F03LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (771343768295 : Int) * 1099511627776 = (771343768295 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G039082F03LogArgument / pow2z q11EdgeS005G039082F03LogK)) = q11EdgeS005G039082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G039082F03LogY_exact : logCoordinate q11EdgeS005G039082F03LogDown = q11EdgeS005G039082F03LogY := by
  have hBridge1 : q11EdgeS005G039082F03LogDown = N3.frac (385671884147) (549755813888) := by simp only [q11EdgeS005G039082F03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((385671884147 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-164083929741 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G039082F03LogDown - (1 : Rat)) = N3.frac (-164083929741) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((385671884147 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (935427698035 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G039082F03LogDown + (1 : Rat)) = N3.frac (935427698035) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (935427698035 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (935427698035 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-164083929741 : Int) * 549755813888 * (935427698035 : Int) = (-164083929741 : Int) * 549755813888 * (935427698035 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G039082F03LogDown - (1 : Rat)) / (q11EdgeS005G039082F03LogDown + (1 : Rat))) = N3.frac (-164083929741) (935427698035) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G039082F03LogDown = ((q11EdgeS005G039082F03LogDown - (1 : Rat)) / (q11EdgeS005G039082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G039082F03LogDown = N3.frac (-164083929741) (935427698035) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G039082F03LogY = N3.frac (-164083929741) (935427698035) := by simp only [q11EdgeS005G039082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (935427698035 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (935427698035 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-164083929741 : Int) * 935427698035 = (-164083929741 : Int) * 935427698035 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G039082F03LogDown = q11EdgeS005G039082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G039082F03LogH0 : Rat := ((39912392608224778021273139392717986608284081602834581085778109512976268691220136074250387889789041650464989594587073476732 : Rat) / 39499625448949290098896177012029022724975398831472705898836823829430945596087967639257916082773468107795635689825908203125)
def q11EdgeS005G039082F03LogH1 : Rat := ((45993270641010348610673173499698941620118772119533567369315084536763728789740846525816176983270541 : Rat) / 135423421379005002759979546723665513163180167569561159728540208134750262448210982261126704465234375)
def q11EdgeS005G039082F03LogH2 : Rat := ((10550003305234127801006886862000901803561783404748261134690403522816172512 : Rat) / 51588402138980533457107639798104052840465092839763172923599179191958953125)
def q11EdgeS005G039082F03LogH3 : Rat := ((8628988311360655535505017316490444499474006674727 : Rat) / 58956490867371522500515071829914099758729854548125)
def q11EdgeS005G039082F03LogH4 : Rat := ((9867586584754895390417204 : Rat) / 86627472846854855143261275)
def q11EdgeS005G039082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G039082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G039082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G039082F03LogP1 : Rat := ((26923535999249424327081 : Rat) / 875024978251059142861225)
def q11EdgeS005G039082F03LogP2 : Rat := ((724876790702879697699445520672777809669980561 : Rat) / 765668712563266525980715218570312983879608500625)
def q11EdgeS005G039082F03LogP3 : Rat := ((19516246369509371959714959603780412960758719223285679435113775872441 : Rat) / 669979248558188746196203114261091595330715491425495752254534794700765625)
def q11EdgeS005G039082F03LogP4 : Rat := ((525446361699706458543128777048387558879815579247690843733931178941410029253215650117874721 : Rat) / 586248577398290055238006695773443779927186872595502855967706528721862608000913343121760625390625)
def q11EdgeS005G039082F03LogP5 : Rat := ((14146874034896680769502837737772456925236067406605932035900415190939024544132820836930576482701610119615285619401 : Rat) / 512982148687653118167482818338039256168511673136009167517361348434168124624519060250102806269785300101242021945791015625)
def q11EdgeS005G039082F03LogP6 : Rat := ((380883872355387741479774449077866184666933939799418446015475630184490567320833042365940556219777345103436091345610098850819710703298481 : Rat) / 448872193498595257148764722275897702057468682917742219282914805129260803234855869113124153112745687903592005323117480883610904494384961181640625)
theorem q11EdgeS005G039082F03LogH6_exact : hsum (q11EdgeS005G039082F03LogY ^ 2) 6 0 = q11EdgeS005G039082F03LogH6 := by
  have hBridge1 : q11EdgeS005G039082F03LogY = N3.frac (-164083929741) (935427698035) := by simp only [q11EdgeS005G039082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (935427698035 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (935427698035 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (875024978251059142861225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-164083929741 : Int) * (-164083929741 : Int) * (875024978251059142861225 : Int) = (26923535999249424327081 : Int) * 935427698035 * 935427698035 := by decide +kernel
  have hBridge6 : (q11EdgeS005G039082F03LogY * q11EdgeS005G039082F03LogY) = N3.frac (26923535999249424327081) (875024978251059142861225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082F03LogY ^ 2) = (q11EdgeS005G039082F03LogY * q11EdgeS005G039082F03LogY) := pow_two q11EdgeS005G039082F03LogY
  have hBridge8 : (q11EdgeS005G039082F03LogY ^ 2) = N3.frac (26923535999249424327081) (875024978251059142861225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G039082F03LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G039082F03LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G039082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G039082F03LogH5_exact : hsum (q11EdgeS005G039082F03LogY ^ 2) 5 1 = q11EdgeS005G039082F03LogH5 := by
  have hBridge1 : q11EdgeS005G039082F03LogY = N3.frac (-164083929741) (935427698035) := by simp only [q11EdgeS005G039082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (935427698035 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (935427698035 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (875024978251059142861225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-164083929741 : Int) * (-164083929741 : Int) * (875024978251059142861225 : Int) = (26923535999249424327081 : Int) * 935427698035 * 935427698035 := by decide +kernel
  have hBridge6 : (q11EdgeS005G039082F03LogY * q11EdgeS005G039082F03LogY) = N3.frac (26923535999249424327081) (875024978251059142861225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082F03LogY ^ 2) = (q11EdgeS005G039082F03LogY * q11EdgeS005G039082F03LogY) := pow_two q11EdgeS005G039082F03LogY
  have hBridge8 : (q11EdgeS005G039082F03LogY ^ 2) = N3.frac (26923535999249424327081) (875024978251059142861225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G039082F03LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G039082F03LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G039082F03LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G039082F03LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (875024978251059142861225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (26923535999249424327081 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 875024978251059142861225 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G039082F03LogY ^ 2) * q11EdgeS005G039082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G039082F03LogY ^ 2) * q11EdgeS005G039082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G039082F03LogY ^ 2) * q11EdgeS005G039082F03LogH6)) = q11EdgeS005G039082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G039082F03LogY ^ 2) 5 0 q11EdgeS005G039082F03LogH6 q11EdgeS005G039082F03LogH5 q11EdgeS005G039082F03LogH6_exact hBridge32
theorem q11EdgeS005G039082F03LogH4_exact : hsum (q11EdgeS005G039082F03LogY ^ 2) 4 2 = q11EdgeS005G039082F03LogH4 := by
  have hBridge1 : q11EdgeS005G039082F03LogY = N3.frac (-164083929741) (935427698035) := by simp only [q11EdgeS005G039082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (935427698035 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (935427698035 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (875024978251059142861225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-164083929741 : Int) * (-164083929741 : Int) * (875024978251059142861225 : Int) = (26923535999249424327081 : Int) * 935427698035 * 935427698035 := by decide +kernel
  have hBridge6 : (q11EdgeS005G039082F03LogY * q11EdgeS005G039082F03LogY) = N3.frac (26923535999249424327081) (875024978251059142861225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082F03LogY ^ 2) = (q11EdgeS005G039082F03LogY * q11EdgeS005G039082F03LogY) := pow_two q11EdgeS005G039082F03LogY
  have hBridge8 : (q11EdgeS005G039082F03LogY ^ 2) = N3.frac (26923535999249424327081) (875024978251059142861225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G039082F03LogH4 = N3.frac (9867586584754895390417204) (86627472846854855143261275) := by simp only [q11EdgeS005G039082F03LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G039082F03LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G039082F03LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (875024978251059142861225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (9625274760761650571473475 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (26923535999249424327081 : Int) * (1 : Int) * (9625274760761650571473475 : Int) = (26923535999249424327081 : Int) * 875024978251059142861225 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G039082F03LogY ^ 2) * q11EdgeS005G039082F03LogH5) = N3.frac (26923535999249424327081) (9625274760761650571473475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (9625274760761650571473475 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (86627472846854855143261275 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 9625274760761650571473475 + (26923535999249424327081 : Int) * 9) * (86627472846854855143261275 : Int) = (9867586584754895390417204 : Int) * 9 * 9625274760761650571473475 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G039082F03LogY ^ 2) * q11EdgeS005G039082F03LogH5)) = N3.frac (9867586584754895390417204) (86627472846854855143261275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (86627472846854855143261275 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (86627472846854855143261275 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (9867586584754895390417204 : Int) * 86627472846854855143261275 = (9867586584754895390417204 : Int) * 86627472846854855143261275 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G039082F03LogY ^ 2) * q11EdgeS005G039082F03LogH5)) = q11EdgeS005G039082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G039082F03LogY ^ 2) 4 1 q11EdgeS005G039082F03LogH5 q11EdgeS005G039082F03LogH4 q11EdgeS005G039082F03LogH5_exact hBridge32
theorem q11EdgeS005G039082F03LogH3_exact : hsum (q11EdgeS005G039082F03LogY ^ 2) 3 3 = q11EdgeS005G039082F03LogH3 := by
  have hBridge1 : q11EdgeS005G039082F03LogY = N3.frac (-164083929741) (935427698035) := by simp only [q11EdgeS005G039082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (935427698035 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (935427698035 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (875024978251059142861225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-164083929741 : Int) * (-164083929741 : Int) * (875024978251059142861225 : Int) = (26923535999249424327081 : Int) * 935427698035 * 935427698035 := by decide +kernel
  have hBridge6 : (q11EdgeS005G039082F03LogY * q11EdgeS005G039082F03LogY) = N3.frac (26923535999249424327081) (875024978251059142861225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082F03LogY ^ 2) = (q11EdgeS005G039082F03LogY * q11EdgeS005G039082F03LogY) := pow_two q11EdgeS005G039082F03LogY
  have hBridge8 : (q11EdgeS005G039082F03LogY ^ 2) = N3.frac (26923535999249424327081) (875024978251059142861225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G039082F03LogH3 = N3.frac (8628988311360655535505017316490444499474006674727) (58956490867371522500515071829914099758729854548125) := by simp only [q11EdgeS005G039082F03LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G039082F03LogH4 = N3.frac (9867586584754895390417204) (86627472846854855143261275) := by simp only [q11EdgeS005G039082F03LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (875024978251059142861225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (86627472846854855143261275 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (8422355838195931785787867404273442822675693506875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (26923535999249424327081 : Int) * (9867586584754895390417204 : Int) * (8422355838195931785787867404273442822675693506875 : Int) = (29518924737817678531021416031000239542616166836 : Int) * 875024978251059142861225 * 86627472846854855143261275 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G039082F03LogY ^ 2) * q11EdgeS005G039082F03LogH4) = N3.frac (29518924737817678531021416031000239542616166836) (8422355838195931785787867404273442822675693506875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (8422355838195931785787867404273442822675693506875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (58956490867371522500515071829914099758729854548125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 8422355838195931785787867404273442822675693506875 + (29518924737817678531021416031000239542616166836 : Int) * 7) * (58956490867371522500515071829914099758729854548125 : Int) = (8628988311360655535505017316490444499474006674727 : Int) * 7 * 8422355838195931785787867404273442822675693506875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G039082F03LogY ^ 2) * q11EdgeS005G039082F03LogH4)) = N3.frac (8628988311360655535505017316490444499474006674727) (58956490867371522500515071829914099758729854548125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (58956490867371522500515071829914099758729854548125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (58956490867371522500515071829914099758729854548125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8628988311360655535505017316490444499474006674727 : Int) * 58956490867371522500515071829914099758729854548125 = (8628988311360655535505017316490444499474006674727 : Int) * 58956490867371522500515071829914099758729854548125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G039082F03LogY ^ 2) * q11EdgeS005G039082F03LogH4)) = q11EdgeS005G039082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G039082F03LogY ^ 2) 3 2 q11EdgeS005G039082F03LogH4 q11EdgeS005G039082F03LogH3 q11EdgeS005G039082F03LogH4_exact hBridge32
theorem q11EdgeS005G039082F03LogH2_exact : hsum (q11EdgeS005G039082F03LogY ^ 2) 2 4 = q11EdgeS005G039082F03LogH2 := by
  have hBridge1 : q11EdgeS005G039082F03LogY = N3.frac (-164083929741) (935427698035) := by simp only [q11EdgeS005G039082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (935427698035 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (935427698035 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (875024978251059142861225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-164083929741 : Int) * (-164083929741 : Int) * (875024978251059142861225 : Int) = (26923535999249424327081 : Int) * 935427698035 * 935427698035 := by decide +kernel
  have hBridge6 : (q11EdgeS005G039082F03LogY * q11EdgeS005G039082F03LogY) = N3.frac (26923535999249424327081) (875024978251059142861225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082F03LogY ^ 2) = (q11EdgeS005G039082F03LogY * q11EdgeS005G039082F03LogY) := pow_two q11EdgeS005G039082F03LogY
  have hBridge8 : (q11EdgeS005G039082F03LogY ^ 2) = N3.frac (26923535999249424327081) (875024978251059142861225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G039082F03LogH2 = N3.frac (10550003305234127801006886862000901803561783404748261134690403522816172512) (51588402138980533457107639798104052840465092839763172923599179191958953125) := by simp only [q11EdgeS005G039082F03LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G039082F03LogH3 = N3.frac (8628988311360655535505017316490444499474006674727) (58956490867371522500515071829914099758729854548125) := by simp only [q11EdgeS005G039082F03LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (875024978251059142861225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (58956490867371522500515071829914099758729854548125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (51588402138980533457107639798104052840465092839763172923599179191958953125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (26923535999249424327081 : Int) * (8628988311360655535505017316490444499474006674727 : Int) * (51588402138980533457107639798104052840465092839763172923599179191958953125 : Int) = (232322877438021109585358902380091235468764836795626549970567684424381887 : Int) * 875024978251059142861225 * 58956490867371522500515071829914099758729854548125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G039082F03LogY ^ 2) * q11EdgeS005G039082F03LogH3) = N3.frac (232322877438021109585358902380091235468764836795626549970567684424381887) (51588402138980533457107639798104052840465092839763172923599179191958953125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (51588402138980533457107639798104052840465092839763172923599179191958953125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (51588402138980533457107639798104052840465092839763172923599179191958953125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 51588402138980533457107639798104052840465092839763172923599179191958953125 + (232322877438021109585358902380091235468764836795626549970567684424381887 : Int) * 5) * (51588402138980533457107639798104052840465092839763172923599179191958953125 : Int) = (10550003305234127801006886862000901803561783404748261134690403522816172512 : Int) * 5 * 51588402138980533457107639798104052840465092839763172923599179191958953125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G039082F03LogY ^ 2) * q11EdgeS005G039082F03LogH3)) = N3.frac (10550003305234127801006886862000901803561783404748261134690403522816172512) (51588402138980533457107639798104052840465092839763172923599179191958953125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (51588402138980533457107639798104052840465092839763172923599179191958953125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (51588402138980533457107639798104052840465092839763172923599179191958953125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (10550003305234127801006886862000901803561783404748261134690403522816172512 : Int) * 51588402138980533457107639798104052840465092839763172923599179191958953125 = (10550003305234127801006886862000901803561783404748261134690403522816172512 : Int) * 51588402138980533457107639798104052840465092839763172923599179191958953125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G039082F03LogY ^ 2) * q11EdgeS005G039082F03LogH3)) = q11EdgeS005G039082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G039082F03LogY ^ 2) 2 3 q11EdgeS005G039082F03LogH3 q11EdgeS005G039082F03LogH2 q11EdgeS005G039082F03LogH3_exact hBridge32
theorem q11EdgeS005G039082F03LogH1_exact : hsum (q11EdgeS005G039082F03LogY ^ 2) 1 5 = q11EdgeS005G039082F03LogH1 := by
  have hBridge1 : q11EdgeS005G039082F03LogY = N3.frac (-164083929741) (935427698035) := by simp only [q11EdgeS005G039082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (935427698035 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (935427698035 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (875024978251059142861225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-164083929741 : Int) * (-164083929741 : Int) * (875024978251059142861225 : Int) = (26923535999249424327081 : Int) * 935427698035 * 935427698035 := by decide +kernel
  have hBridge6 : (q11EdgeS005G039082F03LogY * q11EdgeS005G039082F03LogY) = N3.frac (26923535999249424327081) (875024978251059142861225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082F03LogY ^ 2) = (q11EdgeS005G039082F03LogY * q11EdgeS005G039082F03LogY) := pow_two q11EdgeS005G039082F03LogY
  have hBridge8 : (q11EdgeS005G039082F03LogY ^ 2) = N3.frac (26923535999249424327081) (875024978251059142861225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G039082F03LogH1 = N3.frac (45993270641010348610673173499698941620118772119533567369315084536763728789740846525816176983270541) (135423421379005002759979546723665513163180167569561159728540208134750262448210982261126704465234375) := by simp only [q11EdgeS005G039082F03LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G039082F03LogH2 = N3.frac (10550003305234127801006886862000901803561783404748261134690403522816172512) (51588402138980533457107639798104052840465092839763172923599179191958953125) := by simp only [q11EdgeS005G039082F03LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (875024978251059142861225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (51588402138980533457107639798104052840465092839763172923599179191958953125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (45141140459668334253326515574555171054393389189853719909513402711583420816070327420375568155078125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (26923535999249424327081 : Int) * (10550003305234127801006886862000901803561783404748261134690403522816172512 : Int) * (45141140459668334253326515574555171054393389189853719909513402711583420816070327420375568155078125 : Int) = (284043393780671452448885975047923521908460976559949153267227275060102657890173035146869609397472 : Int) * 875024978251059142861225 * 51588402138980533457107639798104052840465092839763172923599179191958953125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G039082F03LogY ^ 2) * q11EdgeS005G039082F03LogH2) = N3.frac (284043393780671452448885975047923521908460976559949153267227275060102657890173035146869609397472) (45141140459668334253326515574555171054393389189853719909513402711583420816070327420375568155078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (45141140459668334253326515574555171054393389189853719909513402711583420816070327420375568155078125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (135423421379005002759979546723665513163180167569561159728540208134750262448210982261126704465234375 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 45141140459668334253326515574555171054393389189853719909513402711583420816070327420375568155078125 + (284043393780671452448885975047923521908460976559949153267227275060102657890173035146869609397472 : Int) * 3) * (135423421379005002759979546723665513163180167569561159728540208134750262448210982261126704465234375 : Int) = (45993270641010348610673173499698941620118772119533567369315084536763728789740846525816176983270541 : Int) * 3 * 45141140459668334253326515574555171054393389189853719909513402711583420816070327420375568155078125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G039082F03LogY ^ 2) * q11EdgeS005G039082F03LogH2)) = N3.frac (45993270641010348610673173499698941620118772119533567369315084536763728789740846525816176983270541) (135423421379005002759979546723665513163180167569561159728540208134750262448210982261126704465234375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (135423421379005002759979546723665513163180167569561159728540208134750262448210982261126704465234375 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (135423421379005002759979546723665513163180167569561159728540208134750262448210982261126704465234375 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (45993270641010348610673173499698941620118772119533567369315084536763728789740846525816176983270541 : Int) * 135423421379005002759979546723665513163180167569561159728540208134750262448210982261126704465234375 = (45993270641010348610673173499698941620118772119533567369315084536763728789740846525816176983270541 : Int) * 135423421379005002759979546723665513163180167569561159728540208134750262448210982261126704465234375 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G039082F03LogY ^ 2) * q11EdgeS005G039082F03LogH2)) = q11EdgeS005G039082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G039082F03LogY ^ 2) 1 4 q11EdgeS005G039082F03LogH2 q11EdgeS005G039082F03LogH1 q11EdgeS005G039082F03LogH2_exact hBridge32
theorem q11EdgeS005G039082F03LogH0_exact : hsum (q11EdgeS005G039082F03LogY ^ 2) 0 6 = q11EdgeS005G039082F03LogH0 := by
  have hBridge1 : q11EdgeS005G039082F03LogY = N3.frac (-164083929741) (935427698035) := by simp only [q11EdgeS005G039082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (935427698035 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (935427698035 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (875024978251059142861225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-164083929741 : Int) * (-164083929741 : Int) * (875024978251059142861225 : Int) = (26923535999249424327081 : Int) * 935427698035 * 935427698035 := by decide +kernel
  have hBridge6 : (q11EdgeS005G039082F03LogY * q11EdgeS005G039082F03LogY) = N3.frac (26923535999249424327081) (875024978251059142861225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082F03LogY ^ 2) = (q11EdgeS005G039082F03LogY * q11EdgeS005G039082F03LogY) := pow_two q11EdgeS005G039082F03LogY
  have hBridge8 : (q11EdgeS005G039082F03LogY ^ 2) = N3.frac (26923535999249424327081) (875024978251059142861225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G039082F03LogH0 = N3.frac (39912392608224778021273139392717986608284081602834581085778109512976268691220136074250387889789041650464989594587073476732) (39499625448949290098896177012029022724975398831472705898836823829430945596087967639257916082773468107795635689825908203125) := by simp only [q11EdgeS005G039082F03LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G039082F03LogH1 = N3.frac (45993270641010348610673173499698941620118772119533567369315084536763728789740846525816176983270541) (135423421379005002759979546723665513163180167569561159728540208134750262448210982261126704465234375) := by simp only [q11EdgeS005G039082F03LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (875024978251059142861225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (135423421379005002759979546723665513163180167569561159728540208134750262448210982261126704465234375 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (39499625448949290098896177012029022724975398831472705898836823829430945596087967639257916082773468107795635689825908203125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (26923535999249424327081 : Int) * (45993270641010348610673173499698941620118772119533567369315084536763728789740846525816176983270541 : Int) * (39499625448949290098896177012029022724975398831472705898836823829430945596087967639257916082773468107795635689825908203125 : Int) = (412767159275487922376962380688963883308682771361875186941285683545323095132168434992471807015573542669353904761165273607 : Int) * 875024978251059142861225 * 135423421379005002759979546723665513163180167569561159728540208134750262448210982261126704465234375 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G039082F03LogY ^ 2) * q11EdgeS005G039082F03LogH1) = N3.frac (412767159275487922376962380688963883308682771361875186941285683545323095132168434992471807015573542669353904761165273607) (39499625448949290098896177012029022724975398831472705898836823829430945596087967639257916082773468107795635689825908203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (39499625448949290098896177012029022724975398831472705898836823829430945596087967639257916082773468107795635689825908203125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (39499625448949290098896177012029022724975398831472705898836823829430945596087967639257916082773468107795635689825908203125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 39499625448949290098896177012029022724975398831472705898836823829430945596087967639257916082773468107795635689825908203125 + (412767159275487922376962380688963883308682771361875186941285683545323095132168434992471807015573542669353904761165273607 : Int) * 1) * (39499625448949290098896177012029022724975398831472705898836823829430945596087967639257916082773468107795635689825908203125 : Int) = (39912392608224778021273139392717986608284081602834581085778109512976268691220136074250387889789041650464989594587073476732 : Int) * 1 * 39499625448949290098896177012029022724975398831472705898836823829430945596087967639257916082773468107795635689825908203125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G039082F03LogY ^ 2) * q11EdgeS005G039082F03LogH1)) = N3.frac (39912392608224778021273139392717986608284081602834581085778109512976268691220136074250387889789041650464989594587073476732) (39499625448949290098896177012029022724975398831472705898836823829430945596087967639257916082773468107795635689825908203125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (39499625448949290098896177012029022724975398831472705898836823829430945596087967639257916082773468107795635689825908203125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (39499625448949290098896177012029022724975398831472705898836823829430945596087967639257916082773468107795635689825908203125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (39912392608224778021273139392717986608284081602834581085778109512976268691220136074250387889789041650464989594587073476732 : Int) * 39499625448949290098896177012029022724975398831472705898836823829430945596087967639257916082773468107795635689825908203125 = (39912392608224778021273139392717986608284081602834581085778109512976268691220136074250387889789041650464989594587073476732 : Int) * 39499625448949290098896177012029022724975398831472705898836823829430945596087967639257916082773468107795635689825908203125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G039082F03LogY ^ 2) * q11EdgeS005G039082F03LogH1)) = q11EdgeS005G039082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G039082F03LogY ^ 2) 0 5 q11EdgeS005G039082F03LogH1 q11EdgeS005G039082F03LogH0 q11EdgeS005G039082F03LogH1_exact hBridge32
theorem q11EdgeS005G039082F03LogP0_exact : (q11EdgeS005G039082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G039082F03LogP0 := by
  have hBridge1 : q11EdgeS005G039082F03LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G039082F03LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G039082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G039082F03LogP1_exact : (q11EdgeS005G039082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G039082F03LogP1 := by
  have hBridge1 : q11EdgeS005G039082F03LogP1 = N3.frac (26923535999249424327081) (875024978251059142861225) := by simp only [q11EdgeS005G039082F03LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G039082F03LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G039082F03LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G039082F03LogY = N3.frac (-164083929741) (935427698035) := by simp only [q11EdgeS005G039082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (935427698035 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (935427698035 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (875024978251059142861225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-164083929741 : Int) * (-164083929741 : Int) * (875024978251059142861225 : Int) = (26923535999249424327081 : Int) * 935427698035 * 935427698035 := by decide +kernel
  have hBridge8 : (q11EdgeS005G039082F03LogY * q11EdgeS005G039082F03LogY) = N3.frac (26923535999249424327081) (875024978251059142861225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G039082F03LogY ^ 2) = (q11EdgeS005G039082F03LogY * q11EdgeS005G039082F03LogY) := pow_two q11EdgeS005G039082F03LogY
  have hBridge10 : (q11EdgeS005G039082F03LogY ^ 2) = N3.frac (26923535999249424327081) (875024978251059142861225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (875024978251059142861225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (875024978251059142861225 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (26923535999249424327081 : Int) * (875024978251059142861225 : Int) = (26923535999249424327081 : Int) * 1 * 875024978251059142861225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G039082F03LogP0 * (q11EdgeS005G039082F03LogY ^ 2)) = N3.frac (26923535999249424327081) (875024978251059142861225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (875024978251059142861225 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (875024978251059142861225 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (26923535999249424327081 : Int) * 875024978251059142861225 = (26923535999249424327081 : Int) * 875024978251059142861225 := by decide +kernel
  have hBridge19 : (q11EdgeS005G039082F03LogP0 * (q11EdgeS005G039082F03LogY ^ 2)) = q11EdgeS005G039082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G039082F03LogY ^ 2) 0 q11EdgeS005G039082F03LogP0 q11EdgeS005G039082F03LogP1 q11EdgeS005G039082F03LogP0_exact hBridge19
theorem q11EdgeS005G039082F03LogP2_exact : (q11EdgeS005G039082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G039082F03LogP2 := by
  have hBridge1 : q11EdgeS005G039082F03LogP2 = N3.frac (724876790702879697699445520672777809669980561) (765668712563266525980715218570312983879608500625) := by simp only [q11EdgeS005G039082F03LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G039082F03LogP1 = N3.frac (26923535999249424327081) (875024978251059142861225) := by simp only [q11EdgeS005G039082F03LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G039082F03LogY = N3.frac (-164083929741) (935427698035) := by simp only [q11EdgeS005G039082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (935427698035 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (935427698035 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (875024978251059142861225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-164083929741 : Int) * (-164083929741 : Int) * (875024978251059142861225 : Int) = (26923535999249424327081 : Int) * 935427698035 * 935427698035 := by decide +kernel
  have hBridge8 : (q11EdgeS005G039082F03LogY * q11EdgeS005G039082F03LogY) = N3.frac (26923535999249424327081) (875024978251059142861225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G039082F03LogY ^ 2) = (q11EdgeS005G039082F03LogY * q11EdgeS005G039082F03LogY) := pow_two q11EdgeS005G039082F03LogY
  have hBridge10 : (q11EdgeS005G039082F03LogY ^ 2) = N3.frac (26923535999249424327081) (875024978251059142861225) := hBridge9.trans hBridge8
  have hInt11 : (875024978251059142861225 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (875024978251059142861225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (765668712563266525980715218570312983879608500625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (26923535999249424327081 : Int) * (26923535999249424327081 : Int) * (765668712563266525980715218570312983879608500625 : Int) = (724876790702879697699445520672777809669980561 : Int) * 875024978251059142861225 * 875024978251059142861225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G039082F03LogP1 * (q11EdgeS005G039082F03LogY ^ 2)) = N3.frac (724876790702879697699445520672777809669980561) (765668712563266525980715218570312983879608500625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (765668712563266525980715218570312983879608500625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (765668712563266525980715218570312983879608500625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (724876790702879697699445520672777809669980561 : Int) * 765668712563266525980715218570312983879608500625 = (724876790702879697699445520672777809669980561 : Int) * 765668712563266525980715218570312983879608500625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G039082F03LogP1 * (q11EdgeS005G039082F03LogY ^ 2)) = q11EdgeS005G039082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G039082F03LogY ^ 2) 1 q11EdgeS005G039082F03LogP1 q11EdgeS005G039082F03LogP2 q11EdgeS005G039082F03LogP1_exact hBridge19
theorem q11EdgeS005G039082F03LogP3_exact : (q11EdgeS005G039082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G039082F03LogP3 := by
  have hBridge1 : q11EdgeS005G039082F03LogP3 = N3.frac (19516246369509371959714959603780412960758719223285679435113775872441) (669979248558188746196203114261091595330715491425495752254534794700765625) := by simp only [q11EdgeS005G039082F03LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G039082F03LogP2 = N3.frac (724876790702879697699445520672777809669980561) (765668712563266525980715218570312983879608500625) := by simp only [q11EdgeS005G039082F03LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G039082F03LogY = N3.frac (-164083929741) (935427698035) := by simp only [q11EdgeS005G039082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (935427698035 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (935427698035 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (875024978251059142861225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-164083929741 : Int) * (-164083929741 : Int) * (875024978251059142861225 : Int) = (26923535999249424327081 : Int) * 935427698035 * 935427698035 := by decide +kernel
  have hBridge8 : (q11EdgeS005G039082F03LogY * q11EdgeS005G039082F03LogY) = N3.frac (26923535999249424327081) (875024978251059142861225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G039082F03LogY ^ 2) = (q11EdgeS005G039082F03LogY * q11EdgeS005G039082F03LogY) := pow_two q11EdgeS005G039082F03LogY
  have hBridge10 : (q11EdgeS005G039082F03LogY ^ 2) = N3.frac (26923535999249424327081) (875024978251059142861225) := hBridge9.trans hBridge8
  have hInt11 : (765668712563266525980715218570312983879608500625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (875024978251059142861225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (669979248558188746196203114261091595330715491425495752254534794700765625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (724876790702879697699445520672777809669980561 : Int) * (26923535999249424327081 : Int) * (669979248558188746196203114261091595330715491425495752254534794700765625 : Int) = (19516246369509371959714959603780412960758719223285679435113775872441 : Int) * 765668712563266525980715218570312983879608500625 * 875024978251059142861225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G039082F03LogP2 * (q11EdgeS005G039082F03LogY ^ 2)) = N3.frac (19516246369509371959714959603780412960758719223285679435113775872441) (669979248558188746196203114261091595330715491425495752254534794700765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (669979248558188746196203114261091595330715491425495752254534794700765625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (669979248558188746196203114261091595330715491425495752254534794700765625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (19516246369509371959714959603780412960758719223285679435113775872441 : Int) * 669979248558188746196203114261091595330715491425495752254534794700765625 = (19516246369509371959714959603780412960758719223285679435113775872441 : Int) * 669979248558188746196203114261091595330715491425495752254534794700765625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G039082F03LogP2 * (q11EdgeS005G039082F03LogY ^ 2)) = q11EdgeS005G039082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G039082F03LogY ^ 2) 2 q11EdgeS005G039082F03LogP2 q11EdgeS005G039082F03LogP3 q11EdgeS005G039082F03LogP2_exact hBridge19
theorem q11EdgeS005G039082F03LogP4_exact : (q11EdgeS005G039082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G039082F03LogP4 := by
  have hBridge1 : q11EdgeS005G039082F03LogP4 = N3.frac (525446361699706458543128777048387558879815579247690843733931178941410029253215650117874721) (586248577398290055238006695773443779927186872595502855967706528721862608000913343121760625390625) := by simp only [q11EdgeS005G039082F03LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G039082F03LogP3 = N3.frac (19516246369509371959714959603780412960758719223285679435113775872441) (669979248558188746196203114261091595330715491425495752254534794700765625) := by simp only [q11EdgeS005G039082F03LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G039082F03LogY = N3.frac (-164083929741) (935427698035) := by simp only [q11EdgeS005G039082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (935427698035 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (935427698035 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (875024978251059142861225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-164083929741 : Int) * (-164083929741 : Int) * (875024978251059142861225 : Int) = (26923535999249424327081 : Int) * 935427698035 * 935427698035 := by decide +kernel
  have hBridge8 : (q11EdgeS005G039082F03LogY * q11EdgeS005G039082F03LogY) = N3.frac (26923535999249424327081) (875024978251059142861225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G039082F03LogY ^ 2) = (q11EdgeS005G039082F03LogY * q11EdgeS005G039082F03LogY) := pow_two q11EdgeS005G039082F03LogY
  have hBridge10 : (q11EdgeS005G039082F03LogY ^ 2) = N3.frac (26923535999249424327081) (875024978251059142861225) := hBridge9.trans hBridge8
  have hInt11 : (669979248558188746196203114261091595330715491425495752254534794700765625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (875024978251059142861225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (586248577398290055238006695773443779927186872595502855967706528721862608000913343121760625390625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (19516246369509371959714959603780412960758719223285679435113775872441 : Int) * (26923535999249424327081 : Int) * (586248577398290055238006695773443779927186872595502855967706528721862608000913343121760625390625 : Int) = (525446361699706458543128777048387558879815579247690843733931178941410029253215650117874721 : Int) * 669979248558188746196203114261091595330715491425495752254534794700765625 * 875024978251059142861225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G039082F03LogP3 * (q11EdgeS005G039082F03LogY ^ 2)) = N3.frac (525446361699706458543128777048387558879815579247690843733931178941410029253215650117874721) (586248577398290055238006695773443779927186872595502855967706528721862608000913343121760625390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (586248577398290055238006695773443779927186872595502855967706528721862608000913343121760625390625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (586248577398290055238006695773443779927186872595502855967706528721862608000913343121760625390625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (525446361699706458543128777048387558879815579247690843733931178941410029253215650117874721 : Int) * 586248577398290055238006695773443779927186872595502855967706528721862608000913343121760625390625 = (525446361699706458543128777048387558879815579247690843733931178941410029253215650117874721 : Int) * 586248577398290055238006695773443779927186872595502855967706528721862608000913343121760625390625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G039082F03LogP3 * (q11EdgeS005G039082F03LogY ^ 2)) = q11EdgeS005G039082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G039082F03LogY ^ 2) 3 q11EdgeS005G039082F03LogP3 q11EdgeS005G039082F03LogP4 q11EdgeS005G039082F03LogP3_exact hBridge19
theorem q11EdgeS005G039082F03LogP5_exact : (q11EdgeS005G039082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G039082F03LogP5 := by
  have hBridge1 : q11EdgeS005G039082F03LogP5 = N3.frac (14146874034896680769502837737772456925236067406605932035900415190939024544132820836930576482701610119615285619401) (512982148687653118167482818338039256168511673136009167517361348434168124624519060250102806269785300101242021945791015625) := by simp only [q11EdgeS005G039082F03LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G039082F03LogP4 = N3.frac (525446361699706458543128777048387558879815579247690843733931178941410029253215650117874721) (586248577398290055238006695773443779927186872595502855967706528721862608000913343121760625390625) := by simp only [q11EdgeS005G039082F03LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G039082F03LogY = N3.frac (-164083929741) (935427698035) := by simp only [q11EdgeS005G039082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (935427698035 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (935427698035 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (875024978251059142861225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-164083929741 : Int) * (-164083929741 : Int) * (875024978251059142861225 : Int) = (26923535999249424327081 : Int) * 935427698035 * 935427698035 := by decide +kernel
  have hBridge8 : (q11EdgeS005G039082F03LogY * q11EdgeS005G039082F03LogY) = N3.frac (26923535999249424327081) (875024978251059142861225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G039082F03LogY ^ 2) = (q11EdgeS005G039082F03LogY * q11EdgeS005G039082F03LogY) := pow_two q11EdgeS005G039082F03LogY
  have hBridge10 : (q11EdgeS005G039082F03LogY ^ 2) = N3.frac (26923535999249424327081) (875024978251059142861225) := hBridge9.trans hBridge8
  have hInt11 : (586248577398290055238006695773443779927186872595502855967706528721862608000913343121760625390625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (875024978251059142861225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (512982148687653118167482818338039256168511673136009167517361348434168124624519060250102806269785300101242021945791015625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (525446361699706458543128777048387558879815579247690843733931178941410029253215650117874721 : Int) * (26923535999249424327081 : Int) * (512982148687653118167482818338039256168511673136009167517361348434168124624519060250102806269785300101242021945791015625 : Int) = (14146874034896680769502837737772456925236067406605932035900415190939024544132820836930576482701610119615285619401 : Int) * 586248577398290055238006695773443779927186872595502855967706528721862608000913343121760625390625 * 875024978251059142861225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G039082F03LogP4 * (q11EdgeS005G039082F03LogY ^ 2)) = N3.frac (14146874034896680769502837737772456925236067406605932035900415190939024544132820836930576482701610119615285619401) (512982148687653118167482818338039256168511673136009167517361348434168124624519060250102806269785300101242021945791015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (512982148687653118167482818338039256168511673136009167517361348434168124624519060250102806269785300101242021945791015625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (512982148687653118167482818338039256168511673136009167517361348434168124624519060250102806269785300101242021945791015625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (14146874034896680769502837737772456925236067406605932035900415190939024544132820836930576482701610119615285619401 : Int) * 512982148687653118167482818338039256168511673136009167517361348434168124624519060250102806269785300101242021945791015625 = (14146874034896680769502837737772456925236067406605932035900415190939024544132820836930576482701610119615285619401 : Int) * 512982148687653118167482818338039256168511673136009167517361348434168124624519060250102806269785300101242021945791015625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G039082F03LogP4 * (q11EdgeS005G039082F03LogY ^ 2)) = q11EdgeS005G039082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G039082F03LogY ^ 2) 4 q11EdgeS005G039082F03LogP4 q11EdgeS005G039082F03LogP5 q11EdgeS005G039082F03LogP4_exact hBridge19
theorem q11EdgeS005G039082F03LogP6_exact : (q11EdgeS005G039082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G039082F03LogP6 := by
  have hBridge1 : q11EdgeS005G039082F03LogP6 = N3.frac (380883872355387741479774449077866184666933939799418446015475630184490567320833042365940556219777345103436091345610098850819710703298481) (448872193498595257148764722275897702057468682917742219282914805129260803234855869113124153112745687903592005323117480883610904494384961181640625) := by simp only [q11EdgeS005G039082F03LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G039082F03LogP5 = N3.frac (14146874034896680769502837737772456925236067406605932035900415190939024544132820836930576482701610119615285619401) (512982148687653118167482818338039256168511673136009167517361348434168124624519060250102806269785300101242021945791015625) := by simp only [q11EdgeS005G039082F03LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G039082F03LogY = N3.frac (-164083929741) (935427698035) := by simp only [q11EdgeS005G039082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (935427698035 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (935427698035 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (875024978251059142861225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-164083929741 : Int) * (-164083929741 : Int) * (875024978251059142861225 : Int) = (26923535999249424327081 : Int) * 935427698035 * 935427698035 := by decide +kernel
  have hBridge8 : (q11EdgeS005G039082F03LogY * q11EdgeS005G039082F03LogY) = N3.frac (26923535999249424327081) (875024978251059142861225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G039082F03LogY ^ 2) = (q11EdgeS005G039082F03LogY * q11EdgeS005G039082F03LogY) := pow_two q11EdgeS005G039082F03LogY
  have hBridge10 : (q11EdgeS005G039082F03LogY ^ 2) = N3.frac (26923535999249424327081) (875024978251059142861225) := hBridge9.trans hBridge8
  have hInt11 : (512982148687653118167482818338039256168511673136009167517361348434168124624519060250102806269785300101242021945791015625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (875024978251059142861225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (448872193498595257148764722275897702057468682917742219282914805129260803234855869113124153112745687903592005323117480883610904494384961181640625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (14146874034896680769502837737772456925236067406605932035900415190939024544132820836930576482701610119615285619401 : Int) * (26923535999249424327081 : Int) * (448872193498595257148764722275897702057468682917742219282914805129260803234855869113124153112745687903592005323117480883610904494384961181640625 : Int) = (380883872355387741479774449077866184666933939799418446015475630184490567320833042365940556219777345103436091345610098850819710703298481 : Int) * 512982148687653118167482818338039256168511673136009167517361348434168124624519060250102806269785300101242021945791015625 * 875024978251059142861225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G039082F03LogP5 * (q11EdgeS005G039082F03LogY ^ 2)) = N3.frac (380883872355387741479774449077866184666933939799418446015475630184490567320833042365940556219777345103436091345610098850819710703298481) (448872193498595257148764722275897702057468682917742219282914805129260803234855869113124153112745687903592005323117480883610904494384961181640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (448872193498595257148764722275897702057468682917742219282914805129260803234855869113124153112745687903592005323117480883610904494384961181640625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (448872193498595257148764722275897702057468682917742219282914805129260803234855869113124153112745687903592005323117480883610904494384961181640625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (380883872355387741479774449077866184666933939799418446015475630184490567320833042365940556219777345103436091345610098850819710703298481 : Int) * 448872193498595257148764722275897702057468682917742219282914805129260803234855869113124153112745687903592005323117480883610904494384961181640625 = (380883872355387741479774449077866184666933939799418446015475630184490567320833042365940556219777345103436091345610098850819710703298481 : Int) * 448872193498595257148764722275897702057468682917742219282914805129260803234855869113124153112745687903592005323117480883610904494384961181640625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G039082F03LogP5 * (q11EdgeS005G039082F03LogY ^ 2)) = q11EdgeS005G039082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G039082F03LogY ^ 2) 5 q11EdgeS005G039082F03LogP5 q11EdgeS005G039082F03LogP6 q11EdgeS005G039082F03LogP5_exact hBridge19
def q11EdgeS005G039082F03LogPositive : QI := ⟨((2658730698767 : Rat) / 1099511627776), ((2658730699445 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G039082F03LogPositive_exact : logPos q11EdgeS005G039082F03LogArgument q11EdgeS005G039082F03LogK = q11EdgeS005G039082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G039082F03LogArgument q11EdgeS005G039082F03LogK q11EdgeS005G039082F03LogDown q11EdgeS005G039082F03LogUp q11EdgeS005G039082F03LogY q11EdgeS005G039082F03LogH0 q11EdgeS005G039082F03LogP6 q11EdgeS005G039082F03LogPositive
    q11EdgeS005G039082F03LogDown_exact q11EdgeS005G039082F03LogUp_exact q11EdgeS005G039082F03LogY_exact q11EdgeS005G039082F03LogH0_exact q11EdgeS005G039082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G039082F03LogDown = N3.frac (385671884147) (549755813888) := by simp only [q11EdgeS005G039082F03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G039082F03LogUp = N3.frac (771343768295) (1099511627776) := by simp only [q11EdgeS005G039082F03LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G039082F03LogY = N3.frac (-164083929741) (935427698035) := by simp only [q11EdgeS005G039082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G039082F03LogH0 = N3.frac (39912392608224778021273139392717986608284081602834581085778109512976268691220136074250387889789041650464989594587073476732) (39499625448949290098896177012029022724975398831472705898836823829430945596087967639257916082773468107795635689825908203125) := by simp only [q11EdgeS005G039082F03LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G039082F03LogP6 = N3.frac (380883872355387741479774449077866184666933939799418446015475630184490567320833042365940556219777345103436091345610098850819710703298481) (448872193498595257148764722275897702057468682917742219282914805129260803234855869113124153112745687903592005323117480883610904494384961181640625) := by simp only [q11EdgeS005G039082F03LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 549755813888 < (385671884147 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G039082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (935427698035 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-164083929741 : Int) * 1 < (0 : Int) * 935427698035 := by decide +kernel
  have hBridge16 : q11EdgeS005G039082F03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G039082F03LogY) = N3.frac (164083929741) (935427698035) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-164083929741) (935427698035))
  have hInt18 : (935427698035 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (39499625448949290098896177012029022724975398831472705898836823829430945596087967639257916082773468107795635689825908203125 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (36949043706955337846657868356824193232234440230930542187881495698855422922941888470152605736959989790448758731553338580352441943359375 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-164083929741 : Int) * (39912392608224778021273139392717986608284081602834581085778109512976268691220136074250387889789041650464989594587073476732 : Int) * (36949043706955337846657868356824193232234440230930542187881495698855422922941888470152605736959989790448758731553338580352441943359375 : Int) = (-6548982224523162215577902807485237521660664134288220069323982815643001799730502831171760205750142361486620032618521438262898086286412 : Int) * 935427698035 * 39499625448949290098896177012029022724975398831472705898836823829430945596087967639257916082773468107795635689825908203125 := by decide +kernel
  have hBridge22 : (q11EdgeS005G039082F03LogY * q11EdgeS005G039082F03LogH0) = N3.frac (-6548982224523162215577902807485237521660664134288220069323982815643001799730502831171760205750142361486620032618521438262898086286412) (36949043706955337846657868356824193232234440230930542187881495698855422922941888470152605736959989790448758731553338580352441943359375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (36949043706955337846657868356824193232234440230930542187881495698855422922941888470152605736959989790448758731553338580352441943359375 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (36949043706955337846657868356824193232234440230930542187881495698855422922941888470152605736959989790448758731553338580352441943359375 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-6548982224523162215577902807485237521660664134288220069323982815643001799730502831171760205750142361486620032618521438262898086286412 : Int) * (36949043706955337846657868356824193232234440230930542187881495698855422922941888470152605736959989790448758731553338580352441943359375 : Int) = (-13097964449046324431155805614970475043321328268576440138647965631286003599461005662343520411500284722973240065237042876525796172572824 : Int) * 1 * 36949043706955337846657868356824193232234440230930542187881495698855422922941888470152605736959989790448758731553338580352441943359375 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G039082F03LogY * q11EdgeS005G039082F03LogH0)) = N3.frac (-13097964449046324431155805614970475043321328268576440138647965631286003599461005662343520411500284722973240065237042876525796172572824) (36949043706955337846657868356824193232234440230930542187881495698855422922941888470152605736959989790448758731553338580352441943359375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (935427698035 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (448872193498595257148764722275897702057468682917742219282914805129260803234855869113124153112745687903592005323117480883610904494384961181640625 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (419887482676312054400837861702359073598764213340846931443349184567085043791136307119498983553414578654029614547233251512824266149806759821264923348388671875 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (164083929741 : Int) * (380883872355387741479774449077866184666933939799418446015475630184490567320833042365940556219777345103436091345610098850819710703298481 : Int) * (419887482676312054400837861702359073598764213340846931443349184567085043791136307119498983553414578654029614547233251512824266149806759821264923348388671875 : Int) = (62496922551041454355779982075019577283088920063936099928662704701889649116148799529164266638148406448615717990036745608617966251297973653356023421 : Int) * 935427698035 * 448872193498595257148764722275897702057468682917742219282914805129260803234855869113124153112745687903592005323117480883610904494384961181640625 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G039082F03LogY) * q11EdgeS005G039082F03LogP6) = N3.frac (62496922551041454355779982075019577283088920063936099928662704701889649116148799529164266638148406448615717990036745608617966251297973653356023421) (419887482676312054400837861702359073598764213340846931443349184567085043791136307119498983553414578654029614547233251512824266149806759821264923348388671875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (935427698035 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (935427698035 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (875024978251059142861225 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-164083929741 : Int) * (-164083929741 : Int) * (875024978251059142861225 : Int) = (26923535999249424327081 : Int) * 935427698035 * 935427698035 := by decide +kernel
  have hBridge37 : (q11EdgeS005G039082F03LogY * q11EdgeS005G039082F03LogY) = N3.frac (26923535999249424327081) (875024978251059142861225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G039082F03LogY ^ 2) = (q11EdgeS005G039082F03LogY * q11EdgeS005G039082F03LogY) := pow_two q11EdgeS005G039082F03LogY
  have hBridge39 : (q11EdgeS005G039082F03LogY ^ 2) = N3.frac (26923535999249424327081) (875024978251059142861225) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (875024978251059142861225 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (875024978251059142861225 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 875024978251059142861225 - (26923535999249424327081 : Int) * 1) * (875024978251059142861225 : Int) = (848101442251809718534144 : Int) * 1 * 875024978251059142861225 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G039082F03LogY ^ 2)) = N3.frac (848101442251809718534144) (875024978251059142861225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (419887482676312054400837861702359073598764213340846931443349184567085043791136307119498983553414578654029614547233251512824266149806759821264923348388671875 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (875024978251059142861225 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (406968016333687996796128848021277478869128747414142475398197908778490752028800533783191721732229755586690139643104093067312786417769655724041830400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (848101442251809718534144 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (62496922551041454355779982075019577283088920063936099928662704701889649116148799529164266638148406448615717990036745608617966251297973653356023421 : Int) * 875024978251059142861225 * (406968016333687996796128848021277478869128747414142475398197908778490752028800533783191721732229755586690139643104093067312786417769655724041830400000000000 : Int) = (62496922551041454355779982075019577283088920063936099928662704701889649116148799529164266638148406448615717990036745608617966251297973653356023421 : Int) * 419887482676312054400837861702359073598764213340846931443349184567085043791136307119498983553414578654029614547233251512824266149806759821264923348388671875 * (848101442251809718534144 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G039082F03LogY) * q11EdgeS005G039082F03LogP6) / ((1 : Rat) - (q11EdgeS005G039082F03LogY ^ 2))) = N3.frac (62496922551041454355779982075019577283088920063936099928662704701889649116148799529164266638148406448615717990036745608617966251297973653356023421) (406968016333687996796128848021277478869128747414142475398197908778490752028800533783191721732229755586690139643104093067312786417769655724041830400000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (406968016333687996796128848021277478869128747414142475398197908778490752028800533783191721732229755586690139643104093067312786417769655724041830400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (203484008166843998398064424010638739434564373707071237699098954389245376014400266891595860866114877793345069821552046533656393208884827862020915200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (62496922551041454355779982075019577283088920063936099928662704701889649116148799529164266638148406448615717990036745608617966251297973653356023421 : Int) * (203484008166843998398064424010638739434564373707071237699098954389245376014400266891595860866114877793345069821552046533656393208884827862020915200000000000 : Int) = (62496922551041454355779982075019577283088920063936099928662704701889649116148799529164266638148406448615717990036745608617966251297973653356023421 : Int) * 1 * 406968016333687996796128848021277478869128747414142475398197908778490752028800533783191721732229755586690139643104093067312786417769655724041830400000000000 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G039082F03LogY) * q11EdgeS005G039082F03LogP6) / ((1 : Rat) - (q11EdgeS005G039082F03LogY ^ 2)))) = N3.frac (62496922551041454355779982075019577283088920063936099928662704701889649116148799529164266638148406448615717990036745608617966251297973653356023421) (203484008166843998398064424010638739434564373707071237699098954389245376014400266891595860866114877793345069821552046533656393208884827862020915200000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS005G039082F03LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS005G039082F03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS005G039082F03LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G039082F03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((771343768295 : Int) * 549755813888 - (385671884147 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge71 : (q11EdgeS005G039082F03LogUp - q11EdgeS005G039082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (771343768294 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (385671884147 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 549755813888 * (771343768294 : Int) = (1 : Int) * 1099511627776 * (385671884147 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G039082F03LogUp - q11EdgeS005G039082F03LogDown) / q11EdgeS005G039082F03LogDown) = N3.frac (1) (771343768294) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (36949043706955337846657868356824193232234440230930542187881495698855422922941888470152605736959989790448758731553338580352441943359375 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (203484008166843998398064424010638739434564373707071237699098954389245376014400266891595860866114877793345069821552046533656393208884827862020915200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (25897964675780145250662744874081294109853647562718157525339866922267593310923670331657655019323711719153008886379351377010813681130796273348116480000000000 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-13097964449046324431155805614970475043321328268576440138647965631286003599461005662343520411500284722973240065237042876525796172572824 : Int) * 203484008166843998398064424010638739434564373707071237699098954389245376014400266891595860866114877793345069821552046533656393208884827862020915200000000000 - (62496922551041454355779982075019577283088920063936099928662704701889649116148799529164266638148406448615717990036745608617966251297973653356023421 : Int) * 36949043706955337846657868356824193232234440230930542187881495698855422922941888470152605736959989790448758731553338580352441943359375) * (25897964675780145250662744874081294109853647562718157525339866922267593310923670331657655019323711719153008886379351377010813681130796273348116480000000000 : Int) = (-9180497974730284371081018087715312110861706123072980772641048091505351784724689906426042795291525968341304164891354125045020015852978736605068561424130669 : Int) * 36949043706955337846657868356824193232234440230930542187881495698855422922941888470152605736959989790448758731553338580352441943359375 * 203484008166843998398064424010638739434564373707071237699098954389245376014400266891595860866114877793345069821552046533656393208884827862020915200000000000 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G039082F03LogY * q11EdgeS005G039082F03LogH0)) - ((2 : Rat) * (((-q11EdgeS005G039082F03LogY) * q11EdgeS005G039082F03LogP6) / ((1 : Rat) - (q11EdgeS005G039082F03LogY ^ 2))))) = N3.frac (-9180497974730284371081018087715312110861706123072980772641048091505351784724689906426042795291525968341304164891354125045020015852978736605068561424130669) (25897964675780145250662744874081294109853647562718157525339866922267593310923670331657655019323711719153008886379351377010813681130796273348116480000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G039082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (25897964675780145250662744874081294109853647562718157525339866922267593310923670331657655019323711719153008886379351377010813681130796273348116480000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (1264549056434577404817516839554750688957697634898347535416985689563847329634944840412971436490415611286768012030241766455606136773964661784576000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-9180497974730284371081018087715312110861706123072980772641048091505351784724689906426042795291525968341304164891354125045020015852978736605068561424130669 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 25897964675780145250662744874081294109853647562718157525339866922267593310923670331657655019323711719153008886379351377010813681130796273348116480000000000) * (1264549056434577404817516839554750688957697634898347535416985689563847329634944840412971436490415611286768012030241766455606136773964661784576000000000000000000000 : Int) = (3057807949917088814720169870478052691037543051562011543636158575187363743075617936091549154914754578806717369053123017967410904737904502169962783163085024550343143 : Int) * 25897964675780145250662744874081294109853647562718157525339866922267593310923670331657655019323711719153008886379351377010813681130796273348116480000000000 * 250000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G039082F03LogY * q11EdgeS005G039082F03LogH0)) - ((2 : Rat) * (((-q11EdgeS005G039082F03LogY) * q11EdgeS005G039082F03LogP6) / ((1 : Rat) - (q11EdgeS005G039082F03LogY ^ 2))))) + ((q11EdgeS005G039082F03LogK : Rat) * L2.lo)) = N3.frac (3057807949917088814720169870478052691037543051562011543636158575187363743075617936091549154914754578806717369053123017967410904737904502169962783163085024550343143) (1264549056434577404817516839554750688957697634898347535416985689563847329634944840412971436490415611286768012030241766455606136773964661784576000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (36949043706955337846657868356824193232234440230930542187881495698855422922941888470152605736959989790448758731553338580352441943359375 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (203484008166843998398064424010638739434564373707071237699098954389245376014400266891595860866114877793345069821552046533656393208884827862020915200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (1424388057167907988786450968074471176041950615949498663893692680724717632100801868241171026062804144553415488750864325735594752462193795034146406400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-13097964449046324431155805614970475043321328268576440138647965631286003599461005662343520411500284722973240065237042876525796172572824 : Int) * 203484008166843998398064424010638739434564373707071237699098954389245376014400266891595860866114877793345069821552046533656393208884827862020915200000000000 + (62496922551041454355779982075019577283088920063936099928662704701889649116148799529164266638148406448615717990036745608617966251297973653356023421 : Int) * 36949043706955337846657868356824193232234440230930542187881495698855422922941888470152605736959989790448758731553338580352441943359375) * (1424388057167907988786450968074471176041950615949498663893692680724717632100801868241171026062804144553415488750864325735594752462193795034146406400000000000 : Int) = (-504927387735208724694875633843422417047119754805769061600152246031516482333402857227349160332734195324694038788404425016961662351262302995107139731342858901 : Int) * 36949043706955337846657868356824193232234440230930542187881495698855422922941888470152605736959989790448758731553338580352441943359375 * 203484008166843998398064424010638739434564373707071237699098954389245376014400266891595860866114877793345069821552046533656393208884827862020915200000000000 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G039082F03LogY * q11EdgeS005G039082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G039082F03LogY) * q11EdgeS005G039082F03LogP6) / ((1 : Rat) - (q11EdgeS005G039082F03LogY ^ 2))))) = N3.frac (-504927387735208724694875633843422417047119754805769061600152246031516482333402857227349160332734195324694038788404425016961662351262302995107139731342858901) (1424388057167907988786450968074471176041950615949498663893692680724717632100801868241171026062804144553415488750864325735594752462193795034146406400000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (1424388057167907988786450968074471176041950615949498663893692680724717632100801868241171026062804144553415488750864325735594752462193795034146406400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (771343768294 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (1424388057167907988786450968074471176041950615949498663893692680724717632100801868241171026062804144553415488750864325735594752462193795034146406400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-504927387735208724694875633843422417047119754805769061600152246031516482333402857227349160332734195324694038788404425016961662351262302995107139731342858901 : Int) * 771343768294 + (1 : Int) * 1424388057167907988786450968074471176041950615949498663893692680724717632100801868241171026062804144553415488750864325735594752462193795034146406400000000000) * (1424388057167907988786450968074471176041950615949498663893692680724717632100801868241171026062804144553415488750864325735594752462193795034146406400000000000 : Int) = (-504927387733362092731648314177571925614466568846740331955972308677689581253546581374708763077894516328104364494755304296486712155105458703610794131342858901 : Int) * 1424388057167907988786450968074471176041950615949498663893692680724717632100801868241171026062804144553415488750864325735594752462193795034146406400000000000 * 771343768294 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G039082F03LogY * q11EdgeS005G039082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G039082F03LogY) * q11EdgeS005G039082F03LogP6) / ((1 : Rat) - (q11EdgeS005G039082F03LogY ^ 2))))) + ((q11EdgeS005G039082F03LogUp - q11EdgeS005G039082F03LogDown) / q11EdgeS005G039082F03LogDown)) = N3.frac (-504927387733362092731648314177571925614466568846740331955972308677689581253546581374708763077894516328104364494755304296486712155105458703610794131342858901) (1424388057167907988786450968074471176041950615949498663893692680724717632100801868241171026062804144553415488750864325735594752462193795034146406400000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G039082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (1424388057167907988786450968074471176041950615949498663893692680724717632100801868241171026062804144553415488750864325735594752462193795034146406400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (13910039620780351452992685235102257578534673983881822889586842585202320625984393244542685801394571724154448132332659431011667504513611279630336000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-504927387733362092731648314177571925614466568846740331955972308677689581253546581374708763077894516328104364494755304296486712155105458703610794131342858901 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 1424388057167907988786450968074471176041950615949498663893692680724717632100801868241171026062804144553415488750864325735594752462193795034146406400000000000) * (13910039620780351452992685235102257578534673983881822889586842585202320625984393244542685801394571724154448132332659431011667504513611279630336000000000000000000000 : Int) = (33635887457650511607268599365057816636941030908925989238234591385839348454709591576319760051635958759487485284960528873024362243833861917547426120231758542262139667 : Int) * 1424388057167907988786450968074471176041950615949498663893692680724717632100801868241171026062804144553415488750864325735594752462193795034146406400000000000 * 125000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G039082F03LogY * q11EdgeS005G039082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G039082F03LogY) * q11EdgeS005G039082F03LogP6) / ((1 : Rat) - (q11EdgeS005G039082F03LogY ^ 2))))) + ((q11EdgeS005G039082F03LogUp - q11EdgeS005G039082F03LogDown) / q11EdgeS005G039082F03LogDown)) + ((q11EdgeS005G039082F03LogK : Rat) * L2.hi)) = N3.frac (33635887457650511607268599365057816636941030908925989238234591385839348454709591576319760051635958759487485284960528873024362243833861917547426120231758542262139667) (13910039620780351452992685235102257578534673983881822889586842585202320625984393244542685801394571724154448132332659431011667504513611279630336000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1264549056434577404817516839554750688957697634898347535416985689563847329634944840412971436490415611286768012030241766455606136773964661784576000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (2658730698767 : Int) * 1264549056434577404817516839554750688957697634898347535416985689563847329634944840412971436490415611286768012030241766455606136773964661784576000000000000000000000 ≤ (3057807949917088814720169870478052691037543051562011543636158575187363743075617936091549154914754578806717369053123017967410904737904502169962783163085024550343143 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (3057807949917088814720169870478052691037543051562011543636158575187363743075617936091549154914754578806717369053123017967410904737904502169962783163085024550343143 : Int) * 1099511627776 < ((2658730698767 : Int)+1) * 1264549056434577404817516839554750688957697634898347535416985689563847329634944840412971436490415611286768012030241766455606136773964661784576000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G039082F03LogY * q11EdgeS005G039082F03LogH0)) - ((2 : Rat) * (((-q11EdgeS005G039082F03LogY) * q11EdgeS005G039082F03LogP6) / ((1 : Rat) - (q11EdgeS005G039082F03LogY ^ 2))))) + ((q11EdgeS005G039082F03LogK : Rat) * L2.lo))) = N3.frac (2658730698767) 1099511627776 := root129_rdn_cert (2658730698767 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (13910039620780351452992685235102257578534673983881822889586842585202320625984393244542685801394571724154448132332659431011667504513611279630336000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((2658730699445 : Int)-1) * 13910039620780351452992685235102257578534673983881822889586842585202320625984393244542685801394571724154448132332659431011667504513611279630336000000000000000000000 < (33635887457650511607268599365057816636941030908925989238234591385839348454709591576319760051635958759487485284960528873024362243833861917547426120231758542262139667 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (33635887457650511607268599365057816636941030908925989238234591385839348454709591576319760051635958759487485284960528873024362243833861917547426120231758542262139667 : Int) * 1099511627776 ≤ (2658730699445 : Int) * 13910039620780351452992685235102257578534673983881822889586842585202320625984393244542685801394571724154448132332659431011667504513611279630336000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G039082F03LogY * q11EdgeS005G039082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G039082F03LogY) * q11EdgeS005G039082F03LogP6) / ((1 : Rat) - (q11EdgeS005G039082F03LogY ^ 2))))) + ((q11EdgeS005G039082F03LogUp - q11EdgeS005G039082F03LogDown) / q11EdgeS005G039082F03LogDown)) + ((q11EdgeS005G039082F03LogK : Rat) * L2.hi))) = N3.frac (2658730699445) 1099511627776 := root129_rup_cert (2658730699445 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G039082F03LogPositive.lo = N3.frac (2658730698767) (1099511627776) := by simp only [q11EdgeS005G039082F03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G039082F03LogPositive.hi = N3.frac (2658730699445) (1099511627776) := by simp only [q11EdgeS005G039082F03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (2658730698767 : Int) * 1099511627776 = (2658730698767 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G039082F03LogY * q11EdgeS005G039082F03LogH0)) - ((2 : Rat) * (((-q11EdgeS005G039082F03LogY) * q11EdgeS005G039082F03LogP6) / ((1 : Rat) - (q11EdgeS005G039082F03LogY ^ 2))))) + ((q11EdgeS005G039082F03LogK : Rat) * L2.lo))) = q11EdgeS005G039082F03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (2658730699445 : Int) * 1099511627776 = (2658730699445 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G039082F03LogY * q11EdgeS005G039082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G039082F03LogY) * q11EdgeS005G039082F03LogP6) / ((1 : Rat) - (q11EdgeS005G039082F03LogY ^ 2))))) + ((q11EdgeS005G039082F03LogUp - q11EdgeS005G039082F03LogDown) / q11EdgeS005G039082F03LogDown)) + ((q11EdgeS005G039082F03LogK : Rat) * L2.hi))) = q11EdgeS005G039082F03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G039082F03LogValue : QI := ⟨((2658730698767 : Rat) / 1099511627776), ((2658730699445 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G039082F03LogValue_exact : logI q11EdgeS005G039082F03LogArgument = q11EdgeS005G039082F03LogValue := by
  refine q11LogI082_exact q11EdgeS005G039082F03LogArgument q11EdgeS005G039082F03LogK q11EdgeS005G039082F03LogPositive q11EdgeS005G039082F03LogValue q11EdgeS005G039082F03LogK_exact q11EdgeS005G039082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G039082F03LogArgument = N3.frac (12374057030924079488320682080825327268235823533045801) (1102412127017073268393229134119529166632920025000000) := by simp only [q11EdgeS005G039082F03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (1102412127017073268393229134119529166632920025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 1102412127017073268393229134119529166632920025000000 < (12374057030924079488320682080825327268235823533045801 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G039082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G039082F03LogPositive.lo = N3.frac (2658730698767) (1099511627776) := by simp only [q11EdgeS005G039082F03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G039082F03LogPositive.hi = N3.frac (2658730699445) (1099511627776) := by simp only [q11EdgeS005G039082F03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G039082F03LogValue.lo = N3.frac (2658730698767) (1099511627776) := by simp only [q11EdgeS005G039082F03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G039082F03LogValue.hi = N3.frac (2658730699445) (1099511627776) := by simp only [q11EdgeS005G039082F03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (2658730698767 : Int) * 1099511627776 = (2658730698767 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G039082F03LogPositive.lo = q11EdgeS005G039082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2658730699445 : Int) * 1099511627776 = (2658730699445 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G039082F03LogPositive.hi = q11EdgeS005G039082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G039082F03AtanMagnitude : Rat := ((37078275420548565612105967 : Rat) / 310994366790050000000000)
def q11EdgeS005G039082F03AtanReduced : Rat := ((310994366790050000000000 : Rat) / 37078275420548565612105967)
def q11EdgeS005G039082F03AtanRatio : Rat := ((310994366790050000000000 : Rat) / 37078275420548565612105967)
def q11EdgeS005G039082F03AtanDown : Rat := ((4611081807 : Rat) / 549755813888)
def q11EdgeS005G039082F03AtanUp : Rat := ((9222163615 : Rat) / 1099511627776)
def q11EdgeS005G039082F03AtanIndex : Nat := 0
theorem q11EdgeS005G039082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G039082F03AtanArgument = q11EdgeS005G039082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS005G039082F03AtanArgument = N3.frac (37078275420548565612105967) (310994366790050000000000) := by simp only [q11EdgeS005G039082F03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (310994366790050000000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 310994366790050000000000 ≤ (37078275420548565612105967 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G039082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G039082F03AtanMagnitude = N3.frac (37078275420548565612105967) (310994366790050000000000) := by simp only [q11EdgeS005G039082F03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (310994366790050000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (310994366790050000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (37078275420548565612105967 : Int) * 310994366790050000000000 = (37078275420548565612105967 : Int) * 310994366790050000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G039082F03AtanArgument = q11EdgeS005G039082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G039082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS005G039082F03AtanMagnitude = q11EdgeS005G039082F03AtanReduced := by
  have hBridge1 : q11EdgeS005G039082F03AtanMagnitude = N3.frac (37078275420548565612105967) (310994366790050000000000) := by simp only [q11EdgeS005G039082F03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (310994366790050000000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 310994366790050000000000 < (37078275420548565612105967 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G039082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (310994366790050000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (37078275420548565612105967 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (37078275420548565612105967 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 310994366790050000000000 * (37078275420548565612105967 : Int) = (310994366790050000000000 : Int) * 1 * (37078275420548565612105967 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G039082F03AtanMagnitude) = N3.frac (310994366790050000000000) (37078275420548565612105967) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G039082F03AtanReduced = N3.frac (310994366790050000000000) (37078275420548565612105967) := by simp only [q11EdgeS005G039082F03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (37078275420548565612105967 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (37078275420548565612105967 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (310994366790050000000000 : Int) * 37078275420548565612105967 = (310994366790050000000000 : Int) * 37078275420548565612105967 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G039082F03AtanMagnitude) = q11EdgeS005G039082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G039082F03AtanIndex_exact : atIdx q11EdgeS005G039082F03AtanReduced = q11EdgeS005G039082F03AtanIndex := by
  have hBridge1 : q11EdgeS005G039082F03AtanReduced = N3.frac (310994366790050000000000) (37078275420548565612105967) := by simp only [q11EdgeS005G039082F03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (37078275420548565612105967 : Int) := by decide +kernel
  have hInt11 : 0 < (8 : Int) := by decide +kernel
  have hInt12 : (310994366790050000000000 : Int) * 8 < (1 : Int) * 37078275420548565612105967 := by decide +kernel
  have hBridge13 : q11EdgeS005G039082F03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS005G039082F03AtanIndex]
theorem q11EdgeS005G039082F03AtanRatio_exact : (q11EdgeS005G039082F03AtanReduced - (q11EdgeS005G039082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS005G039082F03AtanReduced * ((q11EdgeS005G039082F03AtanIndex : Rat) / 4)) = q11EdgeS005G039082F03AtanRatio := by
  have hBridge1 : q11EdgeS005G039082F03AtanReduced = N3.frac (310994366790050000000000) (37078275420548565612105967) := by simp only [q11EdgeS005G039082F03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS005G039082F03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS005G039082F03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS005G039082F03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G039082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (37078275420548565612105967 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (37078275420548565612105967 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((310994366790050000000000 : Int) * 1 - (0 : Int) * 37078275420548565612105967) * (37078275420548565612105967 : Int) = (310994366790050000000000 : Int) * 37078275420548565612105967 * 1 := by decide +kernel
  have hBridge16 : (q11EdgeS005G039082F03AtanReduced - ((q11EdgeS005G039082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (310994366790050000000000) (37078275420548565612105967) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (37078275420548565612105967 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (310994366790050000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 37078275420548565612105967 * 1 := by decide +kernel
  have hBridge22 : (q11EdgeS005G039082F03AtanReduced * ((q11EdgeS005G039082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G039082F03AtanReduced * ((q11EdgeS005G039082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (37078275420548565612105967 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (37078275420548565612105967 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (310994366790050000000000 : Int) * 1 * (37078275420548565612105967 : Int) = (310994366790050000000000 : Int) * 37078275420548565612105967 * (1 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G039082F03AtanReduced - ((q11EdgeS005G039082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G039082F03AtanReduced * ((q11EdgeS005G039082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (310994366790050000000000) (37078275420548565612105967) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G039082F03AtanRatio = N3.frac (310994366790050000000000) (37078275420548565612105967) := by simp only [q11EdgeS005G039082F03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (37078275420548565612105967 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (37078275420548565612105967 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (310994366790050000000000 : Int) * 37078275420548565612105967 = (310994366790050000000000 : Int) * 37078275420548565612105967 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G039082F03AtanReduced - ((q11EdgeS005G039082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G039082F03AtanReduced * ((q11EdgeS005G039082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G039082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G039082F03AtanDown_exact : rdn q11EdgeS005G039082F03AtanRatio = q11EdgeS005G039082F03AtanDown := by
  have hBridge1 : q11EdgeS005G039082F03AtanRatio = N3.frac (310994366790050000000000) (37078275420548565612105967) := by simp only [q11EdgeS005G039082F03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (37078275420548565612105967 : Nat) := by decide +kernel
  have hInt3 : (9222163614 : Int) * 37078275420548565612105967 ≤ (310994366790050000000000 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (310994366790050000000000 : Int) * 1099511627776 < ((9222163614 : Int)+1) * 37078275420548565612105967 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G039082F03AtanRatio) = N3.frac (9222163614) 1099511627776 := root129_rdn_cert (9222163614 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G039082F03AtanDown = N3.frac (4611081807) (549755813888) := by simp only [q11EdgeS005G039082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (9222163614 : Int) * 549755813888 = (4611081807 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G039082F03AtanRatio) = q11EdgeS005G039082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G039082F03AtanUp_exact : rup q11EdgeS005G039082F03AtanRatio = q11EdgeS005G039082F03AtanUp := by
  have hBridge1 : q11EdgeS005G039082F03AtanRatio = N3.frac (310994366790050000000000) (37078275420548565612105967) := by simp only [q11EdgeS005G039082F03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (37078275420548565612105967 : Nat) := by decide +kernel
  have hInt3 : ((9222163615 : Int)-1) * 37078275420548565612105967 < (310994366790050000000000 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (310994366790050000000000 : Int) * 1099511627776 ≤ (9222163615 : Int) * 37078275420548565612105967 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G039082F03AtanRatio) = N3.frac (9222163615) 1099511627776 := root129_rup_cert (9222163615 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G039082F03AtanUp = N3.frac (9222163615) (1099511627776) := by simp only [q11EdgeS005G039082F03AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (9222163615 : Int) * 1099511627776 = (9222163615 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G039082F03AtanRatio) = q11EdgeS005G039082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G039082F03AtanH0 : Rat := ((970842666746579528549078239546879015972199544170951910547702305351095895348829327688387211236385763382178436828230062653 : Rat) / (385 * 2 ^ 390))
def q11EdgeS005G039082F03AtanH1 : Rat := ((3212188667256504758197760144633616271788212757183231077511932379684104403451231540197333636736489 : Rat) / (1155 * 2 ^ 312))
def q11EdgeS005G039082F03AtanH2 : Rat := ((2125631061862636109887947651366245414952563072477744645987607725794388093 : Rat) / (385 * 2 ^ 234))
def q11EdgeS005G039082F03AtanH3 : Rat := ((1004727400247819642910323807722148362965743249735 : Rat) / (77 * 2 ^ 156))
def q11EdgeS005G039082F03AtanH4 : Rat := ((3324354645261352612974743 : Rat) / (99 * 2 ^ 78))
def q11EdgeS005G039082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G039082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G039082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G039082F03AtanP1 : Rat := ((21262075430846385249 : Rat) / (1 * 2 ^ 78))
def q11EdgeS005G039082F03AtanP2 : Rat := ((452075851627001498914871032129724792001 : Rat) / (1 * 2 ^ 156))
def q11EdgeS005G039082F03AtanP3 : Rat := ((9612070857757424426897257752646598420998326753809239593249 : Rat) / (1 * 2 ^ 234))
def q11EdgeS005G039082F03AtanP4 : Rat := ((204372575624278673793562676452082375560576290956838767680708951723702713584001 : Rat) / (1 * 2 ^ 312))
def q11EdgeS005G039082F03AtanP5 : Rat := ((4345385118919770434847620310921014570248563810601282631380480316061885613719910003634200368801249 : Rat) / (1 * 2 ^ 390))
def q11EdgeS005G039082F03AtanP6 : Rat := ((92391906174549548969891808117324005958670337926545163635888812949418395512994207144659786213869498500275806966376001 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS005G039082F03AtanH6_exact : hsum (-q11EdgeS005G039082F03AtanDown ^ 2) 6 0 = q11EdgeS005G039082F03AtanH6 := by
  have hBridge1 : q11EdgeS005G039082F03AtanDown = N3.frac (4611081807) (549755813888) := by simp only [q11EdgeS005G039082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4611081807 : Int) * (4611081807 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (21262075430846385249 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G039082F03AtanDown * q11EdgeS005G039082F03AtanDown) = N3.frac (21262075430846385249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082F03AtanDown ^ 2) = (q11EdgeS005G039082F03AtanDown * q11EdgeS005G039082F03AtanDown) := pow_two q11EdgeS005G039082F03AtanDown
  have hBridge8 : (q11EdgeS005G039082F03AtanDown ^ 2) = N3.frac (21262075430846385249) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G039082F03AtanDown ^ 2)) = N3.frac (-21262075430846385249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (21262075430846385249) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G039082F03AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G039082F03AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G039082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G039082F03AtanH5_exact : hsum (-q11EdgeS005G039082F03AtanDown ^ 2) 5 1 = q11EdgeS005G039082F03AtanH5 := by
  have hBridge1 : q11EdgeS005G039082F03AtanDown = N3.frac (4611081807) (549755813888) := by simp only [q11EdgeS005G039082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4611081807 : Int) * (4611081807 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (21262075430846385249 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G039082F03AtanDown * q11EdgeS005G039082F03AtanDown) = N3.frac (21262075430846385249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082F03AtanDown ^ 2) = (q11EdgeS005G039082F03AtanDown * q11EdgeS005G039082F03AtanDown) := pow_two q11EdgeS005G039082F03AtanDown
  have hBridge8 : (q11EdgeS005G039082F03AtanDown ^ 2) = N3.frac (21262075430846385249) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G039082F03AtanDown ^ 2)) = N3.frac (-21262075430846385249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (21262075430846385249) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G039082F03AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G039082F03AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G039082F03AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G039082F03AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-21262075430846385249 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G039082F03AtanDown ^ 2)) * q11EdgeS005G039082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G039082F03AtanDown ^ 2)) * q11EdgeS005G039082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G039082F03AtanDown ^ 2)) * q11EdgeS005G039082F03AtanH6)) = q11EdgeS005G039082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G039082F03AtanDown ^ 2) 5 0 q11EdgeS005G039082F03AtanH6 q11EdgeS005G039082F03AtanH5 q11EdgeS005G039082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_2c4ec2f58bf9865b : q11EdgeS005G039082F03AtanH4 = N3.frac (3324354645261352612974743) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G039082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082F03AtanH4_exact : hsum (-q11EdgeS005G039082F03AtanDown ^ 2) 4 2 = q11EdgeS005G039082F03AtanH4 := by
  have hBridge1 : q11EdgeS005G039082F03AtanDown = N3.frac (4611081807) (549755813888) := by simp only [q11EdgeS005G039082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4611081807 : Int) * (4611081807 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (21262075430846385249 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G039082F03AtanDown * q11EdgeS005G039082F03AtanDown) = N3.frac (21262075430846385249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082F03AtanDown ^ 2) = (q11EdgeS005G039082F03AtanDown * q11EdgeS005G039082F03AtanDown) := pow_two q11EdgeS005G039082F03AtanDown
  have hBridge8 : (q11EdgeS005G039082F03AtanDown ^ 2) = N3.frac (21262075430846385249) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G039082F03AtanDown ^ 2)) = N3.frac (-21262075430846385249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (21262075430846385249) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G039082F03AtanH4 = N3.frac (3324354645261352612974743) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_2c4ec2f58bf9865b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G039082F03AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G039082F03AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-21262075430846385249 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-21262075430846385249 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G039082F03AtanDown ^ 2)) * q11EdgeS005G039082F03AtanH5) = N3.frac (-21262075430846385249) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-21262075430846385249 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3324354645261352612974743 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G039082F03AtanDown ^ 2)) * q11EdgeS005G039082F03AtanH5)) = N3.frac (3324354645261352612974743) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3324354645261352612974743 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3324354645261352612974743 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G039082F03AtanDown ^ 2)) * q11EdgeS005G039082F03AtanH5)) = q11EdgeS005G039082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G039082F03AtanDown ^ 2) 4 1 q11EdgeS005G039082F03AtanH5 q11EdgeS005G039082F03AtanH4 q11EdgeS005G039082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_f6baf60915b16826 : q11EdgeS005G039082F03AtanH3 = N3.frac (1004727400247819642910323807722148362965743249735) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G039082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082F03AtanH3_exact : hsum (-q11EdgeS005G039082F03AtanDown ^ 2) 3 3 = q11EdgeS005G039082F03AtanH3 := by
  have hBridge1 : q11EdgeS005G039082F03AtanDown = N3.frac (4611081807) (549755813888) := by simp only [q11EdgeS005G039082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4611081807 : Int) * (4611081807 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (21262075430846385249 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G039082F03AtanDown * q11EdgeS005G039082F03AtanDown) = N3.frac (21262075430846385249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082F03AtanDown ^ 2) = (q11EdgeS005G039082F03AtanDown * q11EdgeS005G039082F03AtanDown) := pow_two q11EdgeS005G039082F03AtanDown
  have hBridge8 : (q11EdgeS005G039082F03AtanDown ^ 2) = N3.frac (21262075430846385249) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G039082F03AtanDown ^ 2)) = N3.frac (-21262075430846385249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (21262075430846385249) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G039082F03AtanH3 = N3.frac (1004727400247819642910323807722148362965743249735) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_f6baf60915b16826
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G039082F03AtanH4 = N3.frac (3324354645261352612974743) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_2c4ec2f58bf9865b
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-21262075430846385249 : Int) * (3324354645261352612974743 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-7853631025159050672787824328030435387196223 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G039082F03AtanDown ^ 2)) * q11EdgeS005G039082F03AtanH4) = N3.frac (-7853631025159050672787824328030435387196223) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-7853631025159050672787824328030435387196223 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (1004727400247819642910323807722148362965743249735 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G039082F03AtanDown ^ 2)) * q11EdgeS005G039082F03AtanH4)) = N3.frac (1004727400247819642910323807722148362965743249735) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (1004727400247819642910323807722148362965743249735 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (1004727400247819642910323807722148362965743249735 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G039082F03AtanDown ^ 2)) * q11EdgeS005G039082F03AtanH4)) = q11EdgeS005G039082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G039082F03AtanDown ^ 2) 3 2 q11EdgeS005G039082F03AtanH4 q11EdgeS005G039082F03AtanH3 q11EdgeS005G039082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_211b14b638149ce4 : q11EdgeS005G039082F03AtanH2 = N3.frac (2125631061862636109887947651366245414952563072477744645987607725794388093) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G039082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082F03AtanH2_exact : hsum (-q11EdgeS005G039082F03AtanDown ^ 2) 2 4 = q11EdgeS005G039082F03AtanH2 := by
  have hBridge1 : q11EdgeS005G039082F03AtanDown = N3.frac (4611081807) (549755813888) := by simp only [q11EdgeS005G039082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4611081807 : Int) * (4611081807 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (21262075430846385249 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G039082F03AtanDown * q11EdgeS005G039082F03AtanDown) = N3.frac (21262075430846385249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082F03AtanDown ^ 2) = (q11EdgeS005G039082F03AtanDown * q11EdgeS005G039082F03AtanDown) := pow_two q11EdgeS005G039082F03AtanDown
  have hBridge8 : (q11EdgeS005G039082F03AtanDown ^ 2) = N3.frac (21262075430846385249) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G039082F03AtanDown ^ 2)) = N3.frac (-21262075430846385249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (21262075430846385249) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G039082F03AtanH2 = N3.frac (2125631061862636109887947651366245414952563072477744645987607725794388093) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_211b14b638149ce4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G039082F03AtanH3 = N3.frac (1004727400247819642910323807722148362965743249735) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_f6baf60915b16826
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-21262075430846385249 : Int) * (1004727400247819642910323807722148362965743249735 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-21362589771507328391430843015684880475698190146882600489947027159015 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G039082F03AtanDown ^ 2)) * q11EdgeS005G039082F03AtanH3) = N3.frac (-21362589771507328391430843015684880475698190146882600489947027159015) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-21362589771507328391430843015684880475698190146882600489947027159015 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2125631061862636109887947651366245414952563072477744645987607725794388093 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G039082F03AtanDown ^ 2)) * q11EdgeS005G039082F03AtanH3)) = N3.frac (2125631061862636109887947651366245414952563072477744645987607725794388093) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2125631061862636109887947651366245414952563072477744645987607725794388093 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2125631061862636109887947651366245414952563072477744645987607725794388093 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G039082F03AtanDown ^ 2)) * q11EdgeS005G039082F03AtanH3)) = q11EdgeS005G039082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G039082F03AtanDown ^ 2) 2 3 q11EdgeS005G039082F03AtanH3 q11EdgeS005G039082F03AtanH2 q11EdgeS005G039082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_c16d2d29f80f4961 : q11EdgeS005G039082F03AtanH1 = N3.frac (3212188667256504758197760144633616271788212757183231077511932379684104403451231540197333636736489) (((1155 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G039082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082F03AtanH1_exact : hsum (-q11EdgeS005G039082F03AtanDown ^ 2) 1 5 = q11EdgeS005G039082F03AtanH1 := by
  have hBridge1 : q11EdgeS005G039082F03AtanDown = N3.frac (4611081807) (549755813888) := by simp only [q11EdgeS005G039082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4611081807 : Int) * (4611081807 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (21262075430846385249 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G039082F03AtanDown * q11EdgeS005G039082F03AtanDown) = N3.frac (21262075430846385249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082F03AtanDown ^ 2) = (q11EdgeS005G039082F03AtanDown * q11EdgeS005G039082F03AtanDown) := pow_two q11EdgeS005G039082F03AtanDown
  have hBridge8 : (q11EdgeS005G039082F03AtanDown ^ 2) = N3.frac (21262075430846385249) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G039082F03AtanDown ^ 2)) = N3.frac (-21262075430846385249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (21262075430846385249) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G039082F03AtanH1 = N3.frac (3212188667256504758197760144633616271788212757183231077511932379684104403451231540197333636736489) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_c16d2d29f80f4961
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G039082F03AtanH2 = N3.frac (2125631061862636109887947651366245414952563072477744645987607725794388093) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_211b14b638149ce4
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-21262075430846385249 : Int) * (2125631061862636109887947651366245414952563072477744645987607725794388093 : Int) * (((385 * 2 ^ 312 : Nat) : Int) : Int) = (-45195327975473468042656053478904354503613630734584097078554443260243674519970661878896440157 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G039082F03AtanDown ^ 2)) * q11EdgeS005G039082F03AtanH2) = N3.frac (-45195327975473468042656053478904354503613630734584097078554443260243674519970661878896440157) (((385 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 312 : Nat) : Int) + (-45195327975473468042656053478904354503613630734584097078554443260243674519970661878896440157 : Int) * 3) * (((1155 * 2 ^ 312 : Nat) : Int) : Int) = (3212188667256504758197760144633616271788212757183231077511932379684104403451231540197333636736489 : Int) * 3 * ((385 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G039082F03AtanDown ^ 2)) * q11EdgeS005G039082F03AtanH2)) = N3.frac (3212188667256504758197760144633616271788212757183231077511932379684104403451231540197333636736489) (((1155 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (3212188667256504758197760144633616271788212757183231077511932379684104403451231540197333636736489 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) = (3212188667256504758197760144633616271788212757183231077511932379684104403451231540197333636736489 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G039082F03AtanDown ^ 2)) * q11EdgeS005G039082F03AtanH2)) = q11EdgeS005G039082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G039082F03AtanDown ^ 2) 1 4 q11EdgeS005G039082F03AtanH2 q11EdgeS005G039082F03AtanH1 q11EdgeS005G039082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_7e9a29eba9a7ddd3 : q11EdgeS005G039082F03AtanH0 = N3.frac (970842666746579528549078239546879015972199544170951910547702305351095895348829327688387211236385763382178436828230062653) (((385 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G039082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082F03AtanH0_exact : hsum (-q11EdgeS005G039082F03AtanDown ^ 2) 0 6 = q11EdgeS005G039082F03AtanH0 := by
  have hBridge1 : q11EdgeS005G039082F03AtanDown = N3.frac (4611081807) (549755813888) := by simp only [q11EdgeS005G039082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4611081807 : Int) * (4611081807 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (21262075430846385249 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G039082F03AtanDown * q11EdgeS005G039082F03AtanDown) = N3.frac (21262075430846385249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082F03AtanDown ^ 2) = (q11EdgeS005G039082F03AtanDown * q11EdgeS005G039082F03AtanDown) := pow_two q11EdgeS005G039082F03AtanDown
  have hBridge8 : (q11EdgeS005G039082F03AtanDown ^ 2) = N3.frac (21262075430846385249) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G039082F03AtanDown ^ 2)) = N3.frac (-21262075430846385249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (21262075430846385249) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G039082F03AtanH0 = N3.frac (970842666746579528549078239546879015972199544170951910547702305351095895348829327688387211236385763382178436828230062653) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_7e9a29eba9a7ddd3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G039082F03AtanH1 = N3.frac (3212188667256504758197760144633616271788212757183231077511932379684104403451231540197333636736489) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_c16d2d29f80f4961
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-21262075430846385249 : Int) * (3212188667256504758197760144633616271788212757183231077511932379684104403451231540197333636736489 : Int) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (-22765932580439241477308520659628184965231453316695350543644129518689100861941776860309283978558007296876852929883587 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G039082F03AtanDown ^ 2)) * q11EdgeS005G039082F03AtanH1) = N3.frac (-22765932580439241477308520659628184965231453316695350543644129518689100861941776860309283978558007296876852929883587) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 390 : Nat) : Int) + (-22765932580439241477308520659628184965231453316695350543644129518689100861941776860309283978558007296876852929883587 : Int) * 1) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (970842666746579528549078239546879015972199544170951910547702305351095895348829327688387211236385763382178436828230062653 : Int) * 1 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G039082F03AtanDown ^ 2)) * q11EdgeS005G039082F03AtanH1)) = N3.frac (970842666746579528549078239546879015972199544170951910547702305351095895348829327688387211236385763382178436828230062653) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (970842666746579528549078239546879015972199544170951910547702305351095895348829327688387211236385763382178436828230062653 : Int) * ((385 * 2 ^ 390 : Nat) : Int) = (970842666746579528549078239546879015972199544170951910547702305351095895348829327688387211236385763382178436828230062653 : Int) * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G039082F03AtanDown ^ 2)) * q11EdgeS005G039082F03AtanH1)) = q11EdgeS005G039082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G039082F03AtanDown ^ 2) 0 5 q11EdgeS005G039082F03AtanH1 q11EdgeS005G039082F03AtanH0 q11EdgeS005G039082F03AtanH1_exact hBridge33
theorem q11EdgeS005G039082F03AtanP0_exact : (q11EdgeS005G039082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G039082F03AtanP0 := by
  have hBridge1 : q11EdgeS005G039082F03AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G039082F03AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G039082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_9e8fffc06cdb03e0 : q11EdgeS005G039082F03AtanP1 = N3.frac (21262075430846385249) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G039082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082F03AtanP1_exact : (q11EdgeS005G039082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G039082F03AtanP1 := by
  have hBridge1 : q11EdgeS005G039082F03AtanP1 = N3.frac (21262075430846385249) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_9e8fffc06cdb03e0
  have hBridge2 : q11EdgeS005G039082F03AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G039082F03AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G039082F03AtanDown = N3.frac (4611081807) (549755813888) := by simp only [q11EdgeS005G039082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4611081807 : Int) * (4611081807 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (21262075430846385249 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G039082F03AtanDown * q11EdgeS005G039082F03AtanDown) = N3.frac (21262075430846385249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G039082F03AtanDown ^ 2) = (q11EdgeS005G039082F03AtanDown * q11EdgeS005G039082F03AtanDown) := pow_two q11EdgeS005G039082F03AtanDown
  have hBridge10 : (q11EdgeS005G039082F03AtanDown ^ 2) = N3.frac (21262075430846385249) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (21262075430846385249 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (21262075430846385249 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G039082F03AtanP0 * (q11EdgeS005G039082F03AtanDown ^ 2)) = N3.frac (21262075430846385249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (21262075430846385249 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (21262075430846385249 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G039082F03AtanP0 * (q11EdgeS005G039082F03AtanDown ^ 2)) = q11EdgeS005G039082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G039082F03AtanDown ^ 2) 0 q11EdgeS005G039082F03AtanP0 q11EdgeS005G039082F03AtanP1 q11EdgeS005G039082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_b27695b7f886e7b7 : q11EdgeS005G039082F03AtanP2 = N3.frac (452075851627001498914871032129724792001) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G039082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082F03AtanP2_exact : (q11EdgeS005G039082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G039082F03AtanP2 := by
  have hBridge1 : q11EdgeS005G039082F03AtanP2 = N3.frac (452075851627001498914871032129724792001) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_b27695b7f886e7b7
  have hBridge2 : q11EdgeS005G039082F03AtanP1 = N3.frac (21262075430846385249) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_9e8fffc06cdb03e0
  have hBridge3 : q11EdgeS005G039082F03AtanDown = N3.frac (4611081807) (549755813888) := by simp only [q11EdgeS005G039082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4611081807 : Int) * (4611081807 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (21262075430846385249 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G039082F03AtanDown * q11EdgeS005G039082F03AtanDown) = N3.frac (21262075430846385249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G039082F03AtanDown ^ 2) = (q11EdgeS005G039082F03AtanDown * q11EdgeS005G039082F03AtanDown) := pow_two q11EdgeS005G039082F03AtanDown
  have hBridge10 : (q11EdgeS005G039082F03AtanDown ^ 2) = N3.frac (21262075430846385249) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (21262075430846385249 : Int) * (21262075430846385249 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (452075851627001498914871032129724792001 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G039082F03AtanP1 * (q11EdgeS005G039082F03AtanDown ^ 2)) = N3.frac (452075851627001498914871032129724792001) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (452075851627001498914871032129724792001 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (452075851627001498914871032129724792001 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G039082F03AtanP1 * (q11EdgeS005G039082F03AtanDown ^ 2)) = q11EdgeS005G039082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G039082F03AtanDown ^ 2) 1 q11EdgeS005G039082F03AtanP1 q11EdgeS005G039082F03AtanP2 q11EdgeS005G039082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_0a48bc6f5fbf6935 : q11EdgeS005G039082F03AtanP3 = N3.frac (9612070857757424426897257752646598420998326753809239593249) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G039082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082F03AtanP3_exact : (q11EdgeS005G039082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G039082F03AtanP3 := by
  have hBridge1 : q11EdgeS005G039082F03AtanP3 = N3.frac (9612070857757424426897257752646598420998326753809239593249) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_0a48bc6f5fbf6935
  have hBridge2 : q11EdgeS005G039082F03AtanP2 = N3.frac (452075851627001498914871032129724792001) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_b27695b7f886e7b7
  have hBridge3 : q11EdgeS005G039082F03AtanDown = N3.frac (4611081807) (549755813888) := by simp only [q11EdgeS005G039082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4611081807 : Int) * (4611081807 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (21262075430846385249 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G039082F03AtanDown * q11EdgeS005G039082F03AtanDown) = N3.frac (21262075430846385249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G039082F03AtanDown ^ 2) = (q11EdgeS005G039082F03AtanDown * q11EdgeS005G039082F03AtanDown) := pow_two q11EdgeS005G039082F03AtanDown
  have hBridge10 : (q11EdgeS005G039082F03AtanDown ^ 2) = N3.frac (21262075430846385249) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (452075851627001498914871032129724792001 : Int) * (21262075430846385249 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (9612070857757424426897257752646598420998326753809239593249 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G039082F03AtanP2 * (q11EdgeS005G039082F03AtanDown ^ 2)) = N3.frac (9612070857757424426897257752646598420998326753809239593249) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9612070857757424426897257752646598420998326753809239593249 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (9612070857757424426897257752646598420998326753809239593249 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G039082F03AtanP2 * (q11EdgeS005G039082F03AtanDown ^ 2)) = q11EdgeS005G039082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G039082F03AtanDown ^ 2) 2 q11EdgeS005G039082F03AtanP2 q11EdgeS005G039082F03AtanP3 q11EdgeS005G039082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_dbdd1f5099ff5032 : q11EdgeS005G039082F03AtanP4 = N3.frac (204372575624278673793562676452082375560576290956838767680708951723702713584001) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G039082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082F03AtanP4_exact : (q11EdgeS005G039082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G039082F03AtanP4 := by
  have hBridge1 : q11EdgeS005G039082F03AtanP4 = N3.frac (204372575624278673793562676452082375560576290956838767680708951723702713584001) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_dbdd1f5099ff5032
  have hBridge2 : q11EdgeS005G039082F03AtanP3 = N3.frac (9612070857757424426897257752646598420998326753809239593249) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_0a48bc6f5fbf6935
  have hBridge3 : q11EdgeS005G039082F03AtanDown = N3.frac (4611081807) (549755813888) := by simp only [q11EdgeS005G039082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4611081807 : Int) * (4611081807 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (21262075430846385249 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G039082F03AtanDown * q11EdgeS005G039082F03AtanDown) = N3.frac (21262075430846385249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G039082F03AtanDown ^ 2) = (q11EdgeS005G039082F03AtanDown * q11EdgeS005G039082F03AtanDown) := pow_two q11EdgeS005G039082F03AtanDown
  have hBridge10 : (q11EdgeS005G039082F03AtanDown ^ 2) = N3.frac (21262075430846385249) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9612070857757424426897257752646598420998326753809239593249 : Int) * (21262075430846385249 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (204372575624278673793562676452082375560576290956838767680708951723702713584001 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G039082F03AtanP3 * (q11EdgeS005G039082F03AtanDown ^ 2)) = N3.frac (204372575624278673793562676452082375560576290956838767680708951723702713584001) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (204372575624278673793562676452082375560576290956838767680708951723702713584001 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (204372575624278673793562676452082375560576290956838767680708951723702713584001 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G039082F03AtanP3 * (q11EdgeS005G039082F03AtanDown ^ 2)) = q11EdgeS005G039082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G039082F03AtanDown ^ 2) 3 q11EdgeS005G039082F03AtanP3 q11EdgeS005G039082F03AtanP4 q11EdgeS005G039082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_a2908df3d6226cc5 : q11EdgeS005G039082F03AtanP5 = N3.frac (4345385118919770434847620310921014570248563810601282631380480316061885613719910003634200368801249) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G039082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082F03AtanP5_exact : (q11EdgeS005G039082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G039082F03AtanP5 := by
  have hBridge1 : q11EdgeS005G039082F03AtanP5 = N3.frac (4345385118919770434847620310921014570248563810601282631380480316061885613719910003634200368801249) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_a2908df3d6226cc5
  have hBridge2 : q11EdgeS005G039082F03AtanP4 = N3.frac (204372575624278673793562676452082375560576290956838767680708951723702713584001) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_dbdd1f5099ff5032
  have hBridge3 : q11EdgeS005G039082F03AtanDown = N3.frac (4611081807) (549755813888) := by simp only [q11EdgeS005G039082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4611081807 : Int) * (4611081807 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (21262075430846385249 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G039082F03AtanDown * q11EdgeS005G039082F03AtanDown) = N3.frac (21262075430846385249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G039082F03AtanDown ^ 2) = (q11EdgeS005G039082F03AtanDown * q11EdgeS005G039082F03AtanDown) := pow_two q11EdgeS005G039082F03AtanDown
  have hBridge10 : (q11EdgeS005G039082F03AtanDown ^ 2) = N3.frac (21262075430846385249) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (204372575624278673793562676452082375560576290956838767680708951723702713584001 : Int) * (21262075430846385249 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (4345385118919770434847620310921014570248563810601282631380480316061885613719910003634200368801249 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G039082F03AtanP4 * (q11EdgeS005G039082F03AtanDown ^ 2)) = N3.frac (4345385118919770434847620310921014570248563810601282631380480316061885613719910003634200368801249) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4345385118919770434847620310921014570248563810601282631380480316061885613719910003634200368801249 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (4345385118919770434847620310921014570248563810601282631380480316061885613719910003634200368801249 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G039082F03AtanP4 * (q11EdgeS005G039082F03AtanDown ^ 2)) = q11EdgeS005G039082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G039082F03AtanDown ^ 2) 4 q11EdgeS005G039082F03AtanP4 q11EdgeS005G039082F03AtanP5 q11EdgeS005G039082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_dabff7da7cf6e1b5 : q11EdgeS005G039082F03AtanP6 = N3.frac (92391906174549548969891808117324005958670337926545163635888812949418395512994207144659786213869498500275806966376001) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G039082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082F03AtanP6_exact : (q11EdgeS005G039082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G039082F03AtanP6 := by
  have hBridge1 : q11EdgeS005G039082F03AtanP6 = N3.frac (92391906174549548969891808117324005958670337926545163635888812949418395512994207144659786213869498500275806966376001) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_dabff7da7cf6e1b5
  have hBridge2 : q11EdgeS005G039082F03AtanP5 = N3.frac (4345385118919770434847620310921014570248563810601282631380480316061885613719910003634200368801249) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_a2908df3d6226cc5
  have hBridge3 : q11EdgeS005G039082F03AtanDown = N3.frac (4611081807) (549755813888) := by simp only [q11EdgeS005G039082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4611081807 : Int) * (4611081807 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (21262075430846385249 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G039082F03AtanDown * q11EdgeS005G039082F03AtanDown) = N3.frac (21262075430846385249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G039082F03AtanDown ^ 2) = (q11EdgeS005G039082F03AtanDown * q11EdgeS005G039082F03AtanDown) := pow_two q11EdgeS005G039082F03AtanDown
  have hBridge10 : (q11EdgeS005G039082F03AtanDown ^ 2) = N3.frac (21262075430846385249) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4345385118919770434847620310921014570248563810601282631380480316061885613719910003634200368801249 : Int) * (21262075430846385249 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (92391906174549548969891808117324005958670337926545163635888812949418395512994207144659786213869498500275806966376001 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G039082F03AtanP5 * (q11EdgeS005G039082F03AtanDown ^ 2)) = N3.frac (92391906174549548969891808117324005958670337926545163635888812949418395512994207144659786213869498500275806966376001) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (92391906174549548969891808117324005958670337926545163635888812949418395512994207144659786213869498500275806966376001 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (92391906174549548969891808117324005958670337926545163635888812949418395512994207144659786213869498500275806966376001 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G039082F03AtanP5 * (q11EdgeS005G039082F03AtanDown ^ 2)) = q11EdgeS005G039082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G039082F03AtanDown ^ 2) 5 q11EdgeS005G039082F03AtanP5 q11EdgeS005G039082F03AtanP6 q11EdgeS005G039082F03AtanP5_exact hBridge19
def q11EdgeS005G039082F03AtanSeries : QI := ⟨((17588738653947223046003155975892132390649018113169011774790419262086293029109329968024915150354232414772259275630521680010651449878172765360573799924815217 : Rat) / (5005 * 2 ^ 507)), ((17588738655854492515526049506821424423149520240156811912417429439382526631715735050581688791065231474468806634365651799722774207033119444773166697388911247 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS005G039082F03AtanShifted : QI := ⟨((17588738653947223046003155975892132390649018113169011774790419262086293029109329968024915150354232414772259275630521680010651449878172765360573799924815217 : Rat) / (5005 * 2 ^ 507)), ((17588738655854492515526049506821424423149520240156811912417429439382526631715735050581688791065231474468806634365651799722774207033119444773166697388911247 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS005G039082F03AtanPositive : QI := ⟨((62493766709490342961895551465577691830659078639711707829124884103534501854941000408350161264072563863611702553575221368254742999448053586998270517680119254389149765983469 : Rat) / (95462799072265625 * 2 ^ 507)), ((62493766709526721240246538295834005415378293105117476523850061066943570510647010921519303213103524949768521670519982002026598219932831935899433954829775094710279029662483 : Rat) / (95462799072265625 * 2 ^ 507))⟩
def q11EdgeS005G039082F03AtanValue : QI := ⟨((1717886878815 : Rat) / 1099511627776), ((1717886878817 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_1a63af559a28e098 : q11EdgeS005G039082F03AtanSeries.lo = N3.frac (17588738653947223046003155975892132390649018113169011774790419262086293029109329968024915150354232414772259275630521680010651449878172765360573799924815217) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G039082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_35162e7b8c2c7774 : q11EdgeS005G039082F03AtanSeries.hi = N3.frac (17588738655854492515526049506821424423149520240156811912417429439382526631715735050581688791065231474468806634365651799722774207033119444773166697388911247) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G039082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082F03AtanSeries_exact : atser q11EdgeS005G039082F03AtanRatio = q11EdgeS005G039082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G039082F03AtanRatio q11EdgeS005G039082F03AtanDown q11EdgeS005G039082F03AtanUp q11EdgeS005G039082F03AtanH0 q11EdgeS005G039082F03AtanP6 q11EdgeS005G039082F03AtanSeries
    q11EdgeS005G039082F03AtanDown_exact q11EdgeS005G039082F03AtanUp_exact q11EdgeS005G039082F03AtanH0_exact q11EdgeS005G039082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G039082F03AtanDown = N3.frac (4611081807) (549755813888) := by simp only [q11EdgeS005G039082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G039082F03AtanUp = N3.frac (9222163615) (1099511627776) := by simp only [q11EdgeS005G039082F03AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G039082F03AtanH0 = N3.frac (970842666746579528549078239546879015972199544170951910547702305351095895348829327688387211236385763382178436828230062653) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_7e9a29eba9a7ddd3
  have hBridge7 : q11EdgeS005G039082F03AtanP6 = N3.frac (92391906174549548969891808117324005958670337926545163635888812949418395512994207144659786213869498500275806966376001) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_dabff7da7cf6e1b5
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 549755813888 ≤ (4611081807 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G039082F03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (4611081807 : Int) * (970842666746579528549078239546879015972199544170951910547702305351095895348829327688387211236385763382178436828230062653 : Int) * (((385 * 2 ^ 429 : Nat) : Int) : Int) = (4476634958094516743571291776994201754179471735900369252598401505856397030555362831651963634903564369965369778086350425909718453971 : Int) * 549755813888 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G039082F03AtanDown * q11EdgeS005G039082F03AtanH0) = N3.frac (4476634958094516743571291776994201754179471735900369252598401505856397030555362831651963634903564369965369778086350425909718453971) (((385 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (4611081807 : Int) * (92391906174549548969891808117324005958670337926545163635888812949418395512994207144659786213869498500275806966376001 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (426026637675516391675123707168127645400384389123634506405284877665889174781098020661130157415283055606835557984900238932513807 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G039082F03AtanDown * q11EdgeS005G039082F03AtanP6) = N3.frac (426026637675516391675123707168127645400384389123634506405284877665889174781098020661130157415283055606835557984900238932513807) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (426026637675516391675123707168127645400384389123634506405284877665889174781098020661130157415283055606835557984900238932513807 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (426026637675516391675123707168127645400384389123634506405284877665889174781098020661130157415283055606835557984900238932513807 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G039082F03AtanDown * q11EdgeS005G039082F03AtanP6) / (13 : Rat)) = N3.frac (426026637675516391675123707168127645400384389123634506405284877665889174781098020661130157415283055606835557984900238932513807) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((4476634958094516743571291776994201754179471735900369252598401505856397030555362831651963634903564369965369778086350425909718453971 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (426026637675516391675123707168127645400384389123634506405284877665889174781098020661130157415283055606835557984900238932513807 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (17588738653947223046003155975892132390649018113169011774790419262086293029109329968024915150354232414772259275630521680010651449878172765360573799924815217 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G039082F03AtanDown * q11EdgeS005G039082F03AtanH0) - ((q11EdgeS005G039082F03AtanDown * q11EdgeS005G039082F03AtanP6) / (13 : Rat))) = N3.frac (17588738653947223046003155975892132390649018113169011774790419262086293029109329968024915150354232414772259275630521680010651449878172765360573799924815217) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((4476634958094516743571291776994201754179471735900369252598401505856397030555362831651963634903564369965369778086350425909718453971 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (426026637675516391675123707168127645400384389123634506405284877665889174781098020661130157415283055606835557984900238932513807 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (17588738653947223046003156303932643400796639703014266294248706220382272654307899900094270953088896996217735184700742889778604267141552413733757777960446607 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G039082F03AtanDown * q11EdgeS005G039082F03AtanH0) + ((q11EdgeS005G039082F03AtanDown * q11EdgeS005G039082F03AtanP6) / (13 : Rat))) = N3.frac (17588738653947223046003156303932643400796639703014266294248706220382272654307899900094270953088896996217735184700742889778604267141552413733757777960446607) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((9222163615 : Int) * 549755813888 - (4611081807 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge43 : (q11EdgeS005G039082F03AtanUp - q11EdgeS005G039082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((17588738653947223046003156303932643400796639703014266294248706220382272654307899900094270953088896996217735184700742889778604267141552413733757777960446607 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 507 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (17588738655854492515526049506821424423149520240156811912417429439382526631715735050581688791065231474468806634365651799722774207033119444773166697388911247 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G039082F03AtanDown * q11EdgeS005G039082F03AtanH0) + ((q11EdgeS005G039082F03AtanDown * q11EdgeS005G039082F03AtanP6) / (13 : Rat))) + (q11EdgeS005G039082F03AtanUp - q11EdgeS005G039082F03AtanDown)) = N3.frac (17588738655854492515526049506821424423149520240156811912417429439382526631715735050581688791065231474468806634365651799722774207033119444773166697388911247) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G039082F03AtanSeries.lo = N3.frac (17588738653947223046003155975892132390649018113169011774790419262086293029109329968024915150354232414772259275630521680010651449878172765360573799924815217) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1a63af559a28e098
  have hBridge52 : q11EdgeS005G039082F03AtanSeries.hi = N3.frac (17588738655854492515526049506821424423149520240156811912417429439382526631715735050581688791065231474468806634365651799722774207033119444773166697388911247) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_35162e7b8c2c7774
  have hInt53 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (17588738653947223046003155975892132390649018113169011774790419262086293029109329968024915150354232414772259275630521680010651449878172765360573799924815217 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (17588738653947223046003155975892132390649018113169011774790419262086293029109329968024915150354232414772259275630521680010651449878172765360573799924815217 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G039082F03AtanDown * q11EdgeS005G039082F03AtanH0) - ((q11EdgeS005G039082F03AtanDown * q11EdgeS005G039082F03AtanP6) / (13 : Rat))) = q11EdgeS005G039082F03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (17588738655854492515526049506821424423149520240156811912417429439382526631715735050581688791065231474468806634365651799722774207033119444773166697388911247 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (17588738655854492515526049506821424423149520240156811912417429439382526631715735050581688791065231474468806634365651799722774207033119444773166697388911247 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G039082F03AtanDown * q11EdgeS005G039082F03AtanH0) + ((q11EdgeS005G039082F03AtanDown * q11EdgeS005G039082F03AtanP6) / (13 : Rat))) + (q11EdgeS005G039082F03AtanUp - q11EdgeS005G039082F03AtanDown)) = q11EdgeS005G039082F03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_5609f605a6ca5cc5 : q11EdgeS005G039082F03AtanShifted.lo = N3.frac (17588738653947223046003155975892132390649018113169011774790419262086293029109329968024915150354232414772259275630521680010651449878172765360573799924815217) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G039082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5bfcf9c9b2eac94e : q11EdgeS005G039082F03AtanShifted.hi = N3.frac (17588738655854492515526049506821424423149520240156811912417429439382526631715735050581688791065231474468806634365651799722774207033119444773166697388911247) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G039082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082F03AtanShifted_exact : atanS q11EdgeS005G039082F03AtanReduced = q11EdgeS005G039082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G039082F03AtanReduced q11EdgeS005G039082F03AtanRatio q11EdgeS005G039082F03AtanIndex q11EdgeS005G039082F03AtanSeries q11EdgeS005G039082F03AtanShifted
    q11EdgeS005G039082F03AtanIndex_exact q11EdgeS005G039082F03AtanRatio_exact q11EdgeS005G039082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G039082F03AtanSeries.lo = N3.frac (17588738653947223046003155975892132390649018113169011774790419262086293029109329968024915150354232414772259275630521680010651449878172765360573799924815217) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1a63af559a28e098
  have hBridge5 : q11EdgeS005G039082F03AtanSeries.hi = N3.frac (17588738655854492515526049506821424423149520240156811912417429439382526631715735050581688791065231474468806634365651799722774207033119444773166697388911247) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_35162e7b8c2c7774
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (17588738653947223046003155975892132390649018113169011774790419262086293029109329968024915150354232414772259275630521680010651449878172765360573799924815217 : Int) * 1) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (17588738653947223046003155975892132390649018113169011774790419262086293029109329968024915150354232414772259275630521680010651449878172765360573799924815217 : Int) * 1 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS005G039082F03AtanSeries.lo) = N3.frac (17588738653947223046003155975892132390649018113169011774790419262086293029109329968024915150354232414772259275630521680010651449878172765360573799924815217) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (17588738655854492515526049506821424423149520240156811912417429439382526631715735050581688791065231474468806634365651799722774207033119444773166697388911247 : Int) * 1) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (17588738655854492515526049506821424423149520240156811912417429439382526631715735050581688791065231474468806634365651799722774207033119444773166697388911247 : Int) * 1 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS005G039082F03AtanSeries.hi) = N3.frac (17588738655854492515526049506821424423149520240156811912417429439382526631715735050581688791065231474468806634365651799722774207033119444773166697388911247) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS005G039082F03AtanShifted.lo = N3.frac (17588738653947223046003155975892132390649018113169011774790419262086293029109329968024915150354232414772259275630521680010651449878172765360573799924815217) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5609f605a6ca5cc5
  have hBridge17 : q11EdgeS005G039082F03AtanShifted.hi = N3.frac (17588738655854492515526049506821424423149520240156811912417429439382526631715735050581688791065231474468806634365651799722774207033119444773166697388911247) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5bfcf9c9b2eac94e
  have hInt18 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (17588738653947223046003155975892132390649018113169011774790419262086293029109329968024915150354232414772259275630521680010651449878172765360573799924815217 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (17588738653947223046003155975892132390649018113169011774790419262086293029109329968024915150354232414772259275630521680010651449878172765360573799924815217 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS005G039082F03AtanSeries.lo) = q11EdgeS005G039082F03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (17588738655854492515526049506821424423149520240156811912417429439382526631715735050581688791065231474468806634365651799722774207033119444773166697388911247 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (17588738655854492515526049506821424423149520240156811912417429439382526631715735050581688791065231474468806634365651799722774207033119444773166697388911247 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS005G039082F03AtanSeries.hi) = q11EdgeS005G039082F03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS005G039082F03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_04ce070963f3df88 : q11EdgeS005G039082F03AtanPositive.lo = N3.frac (62493766709490342961895551465577691830659078639711707829124884103534501854941000408350161264072563863611702553575221368254742999448053586998270517680119254389149765983469) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G039082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_eae32b332284c3e5 : q11EdgeS005G039082F03AtanPositive.hi = N3.frac (62493766709526721240246538295834005415378293105117476523850061066943570510647010921519303213103524949768521670519982002026598219932831935899433954829775094710279029662483) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G039082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082F03AtanPositive_exact : atanP q11EdgeS005G039082F03AtanMagnitude = q11EdgeS005G039082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G039082F03AtanMagnitude q11EdgeS005G039082F03AtanReduced q11EdgeS005G039082F03AtanShifted q11EdgeS005G039082F03AtanPositive
    q11EdgeS005G039082F03AtanReduced_exact q11EdgeS005G039082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G039082F03AtanMagnitude = N3.frac (37078275420548565612105967) (310994366790050000000000) := by simp only [q11EdgeS005G039082F03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (310994366790050000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 310994366790050000000000 < (37078275420548565612105967 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G039082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G039082F03AtanShifted.lo = N3.frac (17588738653947223046003155975892132390649018113169011774790419262086293029109329968024915150354232414772259275630521680010651449878172765360573799924815217) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5609f605a6ca5cc5
  have hBridge24 : q11EdgeS005G039082F03AtanShifted.hi = N3.frac (17588738655854492515526049506821424423149520240156811912417429439382526631715735050581688791065231474468806634365651799722774207033119444773166697388911247) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5bfcf9c9b2eac94e
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) - (17588738655854492515526049506821424423149520240156811912417429439382526631715735050581688791065231474468806634365651799722774207033119444773166697388911247 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (62493766709490342961895551465577691830659078639711707829124884103534501854941000408350161264072563863611702553575221368254742999448053586998270517680119254389149765983469 : Int) * 100000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G039082F03AtanShifted.hi) = N3.frac (62493766709490342961895551465577691830659078639711707829124884103534501854941000408350161264072563863611702553575221368254742999448053586998270517680119254389149765983469) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) - (17588738653947223046003155975892132390649018113169011774790419262086293029109329968024915150354232414772259275630521680010651449878172765360573799924815217 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (62493766709526721240246538295834005415378293105117476523850061066943570510647010921519303213103524949768521670519982002026598219932831935899433954829775094710279029662483 : Int) * 200000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G039082F03AtanShifted.lo) = N3.frac (62493766709526721240246538295834005415378293105117476523850061066943570510647010921519303213103524949768521670519982002026598219932831935899433954829775094710279029662483) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G039082F03AtanPositive.lo = N3.frac (62493766709490342961895551465577691830659078639711707829124884103534501854941000408350161264072563863611702553575221368254742999448053586998270517680119254389149765983469) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_04ce070963f3df88
  have hBridge46 : q11EdgeS005G039082F03AtanPositive.hi = N3.frac (62493766709526721240246538295834005415378293105117476523850061066943570510647010921519303213103524949768521670519982002026598219932831935899433954829775094710279029662483) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_eae32b332284c3e5
  have hInt47 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (62493766709490342961895551465577691830659078639711707829124884103534501854941000408350161264072563863611702553575221368254742999448053586998270517680119254389149765983469 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (62493766709490342961895551465577691830659078639711707829124884103534501854941000408350161264072563863611702553575221368254742999448053586998270517680119254389149765983469 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G039082F03AtanShifted.hi) = q11EdgeS005G039082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (62493766709526721240246538295834005415378293105117476523850061066943570510647010921519303213103524949768521670519982002026598219932831935899433954829775094710279029662483 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (62493766709526721240246538295834005415378293105117476523850061066943570510647010921519303213103524949768521670519982002026598219932831935899433954829775094710279029662483 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G039082F03AtanShifted.lo) = q11EdgeS005G039082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G039082F03AtanValue_exact : atanI q11EdgeS005G039082F03AtanArgument = q11EdgeS005G039082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G039082F03AtanArgument q11EdgeS005G039082F03AtanMagnitude q11EdgeS005G039082F03AtanPositive q11EdgeS005G039082F03AtanValue
    q11EdgeS005G039082F03AtanMagnitude_exact q11EdgeS005G039082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G039082F03AtanArgument = N3.frac (37078275420548565612105967) (310994366790050000000000) := by simp only [q11EdgeS005G039082F03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (310994366790050000000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 310994366790050000000000 ≤ (37078275420548565612105967 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G039082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G039082F03AtanPositive.lo = N3.frac (62493766709490342961895551465577691830659078639711707829124884103534501854941000408350161264072563863611702553575221368254742999448053586998270517680119254389149765983469) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_04ce070963f3df88
  have hBridge10 : q11EdgeS005G039082F03AtanPositive.hi = N3.frac (62493766709526721240246538295834005415378293105117476523850061066943570510647010921519303213103524949768521670519982002026598219932831935899433954829775094710279029662483) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_eae32b332284c3e5
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1717886878815 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) ≤ (62493766709490342961895551465577691830659078639711707829124884103534501854941000408350161264072563863611702553575221368254742999448053586998270517680119254389149765983469 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 14753916915661754517369566787332083728399743103149565457554260213464649682404186880275984115144818019229806114825007851177467813885194852731920360781491749133473697234944 rfl
  have hInt13 : (62493766709490342961895551465577691830659078639711707829124884103534501854941000408350161264072563863611702553575221368254742999448053586998270517680119254389149765983469 : Int) * 1099511627776 < ((1717886878815 : Int)+1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 25244422909826990744876562198561797513895895179188176904173946078823313332745706057201473922187091908846824388247350926657328008898390089240514406271308250866526302765055 rfl
  have hBridge14 : (rdn q11EdgeS005G039082F03AtanPositive.lo) = N3.frac (1717886878815) 1099511627776 := root129_rdn_cert (1717886878815 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1717886878817 : Int)-1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) < (62493766709526721240246538295834005415378293105117476523850061066943570510647010921519303213103524949768521670519982002026598219932831935899433954829775094710279029662483 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 14753917135554960046181394637163379248446482698633971103387921716632416508826642735035775739810075365481843924930581163964694221981481631392648303398663023354471207927807 rfl
  have hInt17 : (62493766709526721240246538295834005415378293105117476523850061066943570510647010921519303213103524949768521670519982002026598219932831935899433954829775094710279029662483 : Int) * 1099511627776 ≤ (1717886878817 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 25244422689933785216064734348730501993849155583703771258340284575655546506323250202441682297521834562594786578141777613870101600802103310579786463654136976645528792072192 rfl
  have hBridge18 : (rup q11EdgeS005G039082F03AtanPositive.hi) = N3.frac (1717886878817) 1099511627776 := root129_rup_cert (1717886878817 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G039082F03AtanValue.lo = N3.frac (1717886878815) (1099511627776) := by simp only [q11EdgeS005G039082F03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G039082F03AtanValue.hi = N3.frac (1717886878817) (1099511627776) := by simp only [q11EdgeS005G039082F03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1717886878815 : Int) * 1099511627776 = (1717886878815 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G039082F03AtanPositive.lo) = q11EdgeS005G039082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1717886878817 : Int) * 1099511627776 = (1717886878817 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G039082F03AtanPositive.hi) = q11EdgeS005G039082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G039082F03 : EV := ⟨⟨((102290575963 : Rat) / 137438953472), ((818324608841 : Rat) / 1099511627776)⟩, ⟨((2658730698767 : Rat) / 2199023255552), ((2658730699445 : Rat) / 2199023255552)⟩, ⟨((1717886878815 : Rat) / 1099511627776), ((1717886878817 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G039082F03AtU_exact : edge q11EdgeS005G039082F03U q11EdgeS005G039082Y = q11EdgeS005G039082F03 := by
  refine q11Edge082_exact q11EdgeS005G039082F03U q11EdgeS005G039082Y q11EdgeS005G039082F03LogArgument q11EdgeS005G039082F03AtanArgument q11EdgeS005G039082F03LogValue q11EdgeS005G039082F03AtanValue q11EdgeS005G039082F03
    q11EdgeS005G039082F03LogArgument_exact q11EdgeS005G039082F03AtanArgument_exact q11EdgeS005G039082F03LogValue_exact q11EdgeS005G039082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G039082F03U = N3.frac (111234826261645696836317901) (33202592173158307014245000) := by simp only [q11EdgeS005G039082F03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G039082Y = N3.frac (186596620074030000000) (6640518434631661402849) := by simp only [q11EdgeS005G039082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt17 : 0 < (33202592173158307014245000 : Int) := by decide +kernel
  have hInt18 : (0 : Int) * 33202592173158307014245000 ≤ (111234826261645696836317901 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G039082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (6640518434631661402849 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 6640518434631661402849 ≤ (186596620074030000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G039082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G039082F03LogValue.lo = N3.frac (2658730698767) (1099511627776) := by simp only [q11EdgeS005G039082F03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G039082F03LogValue.hi = N3.frac (2658730699445) (1099511627776) := by simp only [q11EdgeS005G039082F03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (2658730698767 : Int) * (2199023255552 : Int) = (2658730698767 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082F03LogValue.lo) = N3.frac (2658730698767) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (2658730699445 : Int) * (2199023255552 : Int) = (2658730699445 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082F03LogValue.hi) = N3.frac (2658730699445) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G039082F03AtanValue.lo = N3.frac (1717886878815) (1099511627776) := by simp only [q11EdgeS005G039082F03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G039082F03AtanValue.hi = N3.frac (1717886878817) (1099511627776) := by simp only [q11EdgeS005G039082F03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((2658730698767 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (459707443215 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082F03LogValue.lo) - (1 : Rat)) = N3.frac (459707443215) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (33202592173158307014245000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (14602654466676786960067551347867648000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (111234826261645696836317901 : Int) * (459707443215 : Int) * (14602654466676786960067551347867648000 : Int) = (10227095515441175982166143324729098343 : Int) * 33202592173158307014245000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G039082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082F03LogValue.lo) - (1 : Rat))) = N3.frac (10227095515441175982166143324729098343) (14602654466676786960067551347867648000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (6640518434631661402849 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (57041619010456199062763872452608 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (186596620074030000000 : Int) * (1717886878815 : Int) * (57041619010456199062763872452608 : Int) = (2504311603565654460458394140625 : Int) * 6640518434631661402849 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G039082Y * q11EdgeS005G039082F03AtanValue.lo) = N3.frac (2504311603565654460458394140625) (57041619010456199062763872452608) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (14602654466676786960067551347867648000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (57041619010456199062763872452608 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (14602654466676786960067551347867648000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((10227095515441175982166143324729098343 : Int) * 57041619010456199062763872452608 + (2504311603565654460458394140625 : Int) * 14602654466676786960067551347867648000) * (14602654466676786960067551347867648000 : Int) = (10868199285953983524043492224729098343 : Int) * 14602654466676786960067551347867648000 * 57041619010456199062763872452608 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G039082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G039082Y * q11EdgeS005G039082F03AtanValue.lo)) = N3.frac (10868199285953983524043492224729098343) (14602654466676786960067551347867648000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((2658730699445 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (459707443893 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082F03LogValue.hi) - (1 : Rat)) = N3.frac (459707443893) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (33202592173158307014245000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (73013272333383934800337756739338240000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (111234826261645696836317901 : Int) * (459707443893 : Int) * (73013272333383934800337756739338240000 : Int) = (51135477652623092116226499078669028593 : Int) * 33202592173158307014245000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G039082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082F03LogValue.hi) - (1 : Rat))) = N3.frac (51135477652623092116226499078669028593) (73013272333383934800337756739338240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (6640518434631661402849 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (57041619010456199062763872452608 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (186596620074030000000 : Int) * (1717886878817 : Int) * (57041619010456199062763872452608 : Int) = (2504311603568570032647050859375 : Int) * 6640518434631661402849 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G039082Y * q11EdgeS005G039082F03AtanValue.hi) = N3.frac (2504311603568570032647050859375) (57041619010456199062763872452608) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (73013272333383934800337756739338240000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (57041619010456199062763872452608 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (73013272333383934800337756739338240000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((51135477652623092116226499078669028593 : Int) * 57041619010456199062763872452608 + (2504311603568570032647050859375 : Int) * 73013272333383934800337756739338240000) * (73013272333383934800337756739338240000 : Int) = (54340996505190861758014724178669028593 : Int) * 73013272333383934800337756739338240000 * 57041619010456199062763872452608 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G039082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G039082Y * q11EdgeS005G039082F03AtanValue.hi)) = N3.frac (54340996505190861758014724178669028593) (73013272333383934800337756739338240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (14602654466676786960067551347867648000 : Nat) := by decide +kernel
  have hInt79 : (818324607704 : Int) * 14602654466676786960067551347867648000 ≤ (10868199285953983524043492224729098343 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (10868199285953983524043492224729098343 : Int) * 1099511627776 < ((818324607704 : Int)+1) * 14602654466676786960067551347867648000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G039082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G039082Y * q11EdgeS005G039082F03AtanValue.lo))) = N3.frac (818324607704) 1099511627776 := root129_rdn_cert (818324607704 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (73013272333383934800337756739338240000 : Nat) := by decide +kernel
  have hInt83 : ((818324608841 : Int)-1) * 73013272333383934800337756739338240000 < (54340996505190861758014724178669028593 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (54340996505190861758014724178669028593 : Int) * 1099511627776 ≤ (818324608841 : Int) * 73013272333383934800337756739338240000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G039082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G039082Y * q11EdgeS005G039082F03AtanValue.hi))) = N3.frac (818324608841) 1099511627776 := root129_rup_cert (818324608841 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G039082F03.g.lo = N3.frac (102290575963) (137438953472) := by simp only [q11EdgeS005G039082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (818324607704 : Int) * 137438953472 = (102290575963 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G039082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G039082Y * q11EdgeS005G039082F03AtanValue.lo))) = q11EdgeS005G039082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G039082F03.g.hi = N3.frac (818324608841) (1099511627776) := by simp only [q11EdgeS005G039082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (818324608841 : Int) * 1099511627776 = (818324608841 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G039082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G039082Y * q11EdgeS005G039082F03AtanValue.hi))) = q11EdgeS005G039082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G039082F03.l.lo = N3.frac (2658730698767) (2199023255552) := by simp only [q11EdgeS005G039082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (2658730698767 : Int) * 2199023255552 = (2658730698767 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082F03LogValue.lo) = q11EdgeS005G039082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G039082F03.l.hi = N3.frac (2658730699445) (2199023255552) := by simp only [q11EdgeS005G039082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (2658730699445 : Int) * 2199023255552 = (2658730699445 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082F03LogValue.hi) = q11EdgeS005G039082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G039082F03.a.lo = N3.frac (1717886878815) (1099511627776) := by simp only [q11EdgeS005G039082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1717886878815 : Int) * 1099511627776 = (1717886878815 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G039082F03AtanValue.lo = q11EdgeS005G039082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G039082F03.a.hi = N3.frac (1717886878817) (1099511627776) := by simp only [q11EdgeS005G039082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (1717886878817 : Int) * 1099511627776 = (1717886878817 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G039082F03AtanValue.hi = q11EdgeS005G039082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G039082F03_exact : edge (q11EdgeS005G039082X + frequencyEdge 3) q11EdgeS005G039082Y = q11EdgeS005G039082F03 := by
  rw [q11EdgeS005G039082F03U_exact]
  exact q11EdgeS005G039082F03AtU_exact

end Li2Lean.P0.Q11Data
end
