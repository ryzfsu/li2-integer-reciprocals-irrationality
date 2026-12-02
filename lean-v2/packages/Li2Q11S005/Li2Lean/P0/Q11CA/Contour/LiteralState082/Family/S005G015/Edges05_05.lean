/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S005G015.Coordinates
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

def q11EdgeS005G015082P05U : Rat := ((-40414040847120923 : Rat) / 195280472929302500)
def q11EdgeS005G015082P05LogArgument : Rat := ((45152924578127460967156698184371929 : Rat) / 38134463107492046525163136506250000)
def q11EdgeS005G015082P05AtanArgument : Rat := ((-2127054781427417 : Rat) / 10979662625000000)
theorem q11EdgeS005G015082P05U_exact : q11EdgeS005G015082X - pinnedEdge 5 = q11EdgeS005G015082P05U := by
  have hBridge1 : q11EdgeS005G015082X = N3.frac (260912745932037529) (390560945858605000) := by simp only [q11EdgeS005G015082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (390560945858605000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (195280472929302500 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((260912745932037529 : Int) * 32 - (28 : Int) * 390560945858605000) * (195280472929302500 : Int) = (-40414040847120923 : Int) * 390560945858605000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G015082X - pinnedEdge 5) = N3.frac (-40414040847120923) (195280472929302500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G015082P05U = N3.frac (-40414040847120923) (195280472929302500) := by simp only [q11EdgeS005G015082P05U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (195280472929302500 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (195280472929302500 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-40414040847120923 : Int) * 195280472929302500 = (-40414040847120923 : Int) * 195280472929302500 := by decide +kernel
  have hBridge12 : (q11EdgeS005G015082X - pinnedEdge 5) = q11EdgeS005G015082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G015082P05LogArgument_exact : q11EdgeS005G015082P05U ^ 2 + q11EdgeS005G015082Y ^ 2 = q11EdgeS005G015082P05LogArgument := by
  have hBridge1 : q11EdgeS005G015082P05U = N3.frac (-40414040847120923) (195280472929302500) := by simp only [q11EdgeS005G015082P05U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (195280472929302500 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (195280472929302500 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (38134463107492046525163136506250000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-40414040847120923 : Int) * (-40414040847120923 : Int) * (38134463107492046525163136506250000 : Int) = (1633294697592758451531698184371929 : Int) * 195280472929302500 * 195280472929302500 := by decide +kernel
  have hBridge6 : (q11EdgeS005G015082P05U * q11EdgeS005G015082P05U) = N3.frac (1633294697592758451531698184371929) (38134463107492046525163136506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082P05U ^ 2) = (q11EdgeS005G015082P05U * q11EdgeS005G015082P05U) := pow_two q11EdgeS005G015082P05U
  have hBridge8 : (q11EdgeS005G015082P05U ^ 2) = N3.frac (1633294697592758451531698184371929) (38134463107492046525163136506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G015082Y = N3.frac (83445435950000) (78112189171721) := by simp only [q11EdgeS005G015082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (78112189171721 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (78112189171721 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6101514097198727444026101841 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (83445435950000 : Int) * (83445435950000 : Int) * (6101514097198727444026101841 : Int) = (6963140780885552402500000000 : Int) * 78112189171721 * 78112189171721 := by decide +kernel
  have hBridge14 : (q11EdgeS005G015082Y * q11EdgeS005G015082Y) = N3.frac (6963140780885552402500000000) (6101514097198727444026101841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G015082Y ^ 2) = (q11EdgeS005G015082Y * q11EdgeS005G015082Y) := pow_two q11EdgeS005G015082Y
  have hBridge16 : (q11EdgeS005G015082Y ^ 2) = N3.frac (6963140780885552402500000000) (6101514097198727444026101841) := hBridge15.trans hBridge14
  have hInt17 : (38134463107492046525163136506250000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (6101514097198727444026101841 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (38134463107492046525163136506250000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((1633294697592758451531698184371929 : Int) * 6101514097198727444026101841 + (6963140780885552402500000000 : Int) * 38134463107492046525163136506250000) * (38134463107492046525163136506250000 : Int) = (45152924578127460967156698184371929 : Int) * 38134463107492046525163136506250000 * 6101514097198727444026101841 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G015082P05U ^ 2) + (q11EdgeS005G015082Y ^ 2)) = N3.frac (45152924578127460967156698184371929) (38134463107492046525163136506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G015082P05LogArgument = N3.frac (45152924578127460967156698184371929) (38134463107492046525163136506250000) := by simp only [q11EdgeS005G015082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (38134463107492046525163136506250000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (38134463107492046525163136506250000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (45152924578127460967156698184371929 : Int) * 38134463107492046525163136506250000 = (45152924578127460967156698184371929 : Int) * 38134463107492046525163136506250000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G015082P05U ^ 2) + (q11EdgeS005G015082Y ^ 2)) = q11EdgeS005G015082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G015082P05AtanArgument_exact : q11EdgeS005G015082P05U / q11EdgeS005G015082Y = q11EdgeS005G015082P05AtanArgument := by
  have hBridge1 : q11EdgeS005G015082P05U = N3.frac (-40414040847120923) (195280472929302500) := by simp only [q11EdgeS005G015082P05U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G015082Y = N3.frac (83445435950000) (78112189171721) := by simp only [q11EdgeS005G015082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (195280472929302500 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (78112189171721 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (10979662625000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (83445435950000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-40414040847120923 : Int) * 78112189171721 * (10979662625000000 : Int) = (-2127054781427417 : Int) * 195280472929302500 * (83445435950000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G015082P05U / q11EdgeS005G015082Y) = N3.frac (-2127054781427417) (10979662625000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G015082P05AtanArgument = N3.frac (-2127054781427417) (10979662625000000) := by simp only [q11EdgeS005G015082P05AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (10979662625000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (10979662625000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-2127054781427417 : Int) * 10979662625000000 = (-2127054781427417 : Int) * 10979662625000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G015082P05U / q11EdgeS005G015082Y) = q11EdgeS005G015082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G015082P05LogK : Int := 0
def q11EdgeS005G015082P05LogDown : Rat := ((1301871366637 : Rat) / 1099511627776)
def q11EdgeS005G015082P05LogUp : Rat := ((650935683319 : Rat) / 549755813888)
def q11EdgeS005G015082P05LogY : Rat := ((202359738861 : Rat) / 2401382994413)
theorem q11EdgeS005G015082P05LogK_exact : logRed q11EdgeS005G015082P05LogArgument = q11EdgeS005G015082P05LogK := by
  have hBridge1 : q11EdgeS005G015082P05LogArgument = N3.frac (45152924578127460967156698184371929) (38134463107492046525163136506250000) := by simp only [q11EdgeS005G015082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (38134463107492046525163136506250000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (16973805722312907231865722962336169 : Int) * 45152924578127460967156698184371929 + (-20097751669481606497066648168284452 : Int) * 38134463107492046525163136506250000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G015082P05LogArgument.num = (45152924578127460967156698184371929 : Int) ∧ q11EdgeS005G015082P05LogArgument.den = (38134463107492046525163136506250000 : Nat) := N3.canonical hInt2 (16973805722312907231865722962336169) (-20097751669481606497066648168284452) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 115 ≤ 45152924578127460967156698184371929 := by decide +kernel
  have hInt6 : (45152924578127460967156698184371929 : Nat) < 2 ^ (115 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 45152924578127460967156698184371929 = 115 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 114 ≤ 38134463107492046525163136506250000 := by decide +kernel
  have hInt9 : (38134463107492046525163136506250000 : Nat) < 2 ^ (114 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 38134463107492046525163136506250000 = 114 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (38134463107492046525163136506250000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (76268926214984093050326273012500000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (45152924578127460967156698184371929 : Int) * 1 * (76268926214984093050326273012500000 : Int) = (45152924578127460967156698184371929 : Int) * 38134463107492046525163136506250000 * (2 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G015082P05LogArgument / pow2z (1 : Int)) = N3.frac (45152924578127460967156698184371929) (76268926214984093050326273012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (76268926214984093050326273012500000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (45152924578127460967156698184371929 : Int) * 3 ≤ (4 : Int) * 76268926214984093050326273012500000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G015082P05LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (76268926214984093050326273012500000 : Int) := by decide +kernel
  have hInt44 : 0 < (3 : Int) := by decide +kernel
  have hInt45 : (45152924578127460967156698184371929 : Int) * 3 < (2 : Int) * 76268926214984093050326273012500000 := by decide +kernel
  have hBridge46 : (q11EdgeS005G015082P05LogArgument / pow2z (1 : Int)) < ((2 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge38] using N3.lt hInt43 hInt44 hInt45
  have hInt47 : (115 : Int) - 114 = 1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G015082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G015082P05LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 45152924578127460967156698184371929 : Int) - (Nat.log2 38134463107492046525163136506250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_lower q11EdgeS005G015082P05LogArgument 1 he hBridge42 hBridge46
theorem q11EdgeS005G015082P05LogDown_exact : rdn (q11EdgeS005G015082P05LogArgument / pow2z q11EdgeS005G015082P05LogK) = q11EdgeS005G015082P05LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G015082P05LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G015082P05LogK]
  have hBridge8 : pow2z q11EdgeS005G015082P05LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G015082P05LogArgument = N3.frac (45152924578127460967156698184371929) (38134463107492046525163136506250000) := by simp only [q11EdgeS005G015082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (38134463107492046525163136506250000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (38134463107492046525163136506250000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (45152924578127460967156698184371929 : Int) * 1 * (38134463107492046525163136506250000 : Int) = (45152924578127460967156698184371929 : Int) * 38134463107492046525163136506250000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G015082P05LogArgument / pow2z q11EdgeS005G015082P05LogK) = N3.frac (45152924578127460967156698184371929) (38134463107492046525163136506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (38134463107492046525163136506250000 : Nat) := by decide +kernel
  have hInt17 : (1301871366637 : Int) * 38134463107492046525163136506250000 ≤ (45152924578127460967156698184371929 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (45152924578127460967156698184371929 : Int) * 1099511627776 < ((1301871366637 : Int)+1) * 38134463107492046525163136506250000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G015082P05LogArgument / pow2z q11EdgeS005G015082P05LogK)) = N3.frac (1301871366637) 1099511627776 := root129_rdn_cert (1301871366637 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G015082P05LogDown = N3.frac (1301871366637) (1099511627776) := by simp only [q11EdgeS005G015082P05LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1301871366637 : Int) * 1099511627776 = (1301871366637 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G015082P05LogArgument / pow2z q11EdgeS005G015082P05LogK)) = q11EdgeS005G015082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G015082P05LogUp_exact : rup (q11EdgeS005G015082P05LogArgument / pow2z q11EdgeS005G015082P05LogK) = q11EdgeS005G015082P05LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G015082P05LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G015082P05LogK]
  have hBridge8 : pow2z q11EdgeS005G015082P05LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G015082P05LogArgument = N3.frac (45152924578127460967156698184371929) (38134463107492046525163136506250000) := by simp only [q11EdgeS005G015082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (38134463107492046525163136506250000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (38134463107492046525163136506250000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (45152924578127460967156698184371929 : Int) * 1 * (38134463107492046525163136506250000 : Int) = (45152924578127460967156698184371929 : Int) * 38134463107492046525163136506250000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G015082P05LogArgument / pow2z q11EdgeS005G015082P05LogK) = N3.frac (45152924578127460967156698184371929) (38134463107492046525163136506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (38134463107492046525163136506250000 : Nat) := by decide +kernel
  have hInt17 : ((1301871366638 : Int)-1) * 38134463107492046525163136506250000 < (45152924578127460967156698184371929 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (45152924578127460967156698184371929 : Int) * 1099511627776 ≤ (1301871366638 : Int) * 38134463107492046525163136506250000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G015082P05LogArgument / pow2z q11EdgeS005G015082P05LogK)) = N3.frac (1301871366638) 1099511627776 := root129_rup_cert (1301871366638 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G015082P05LogUp = N3.frac (650935683319) (549755813888) := by simp only [q11EdgeS005G015082P05LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1301871366638 : Int) * 549755813888 = (650935683319 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G015082P05LogArgument / pow2z q11EdgeS005G015082P05LogK)) = q11EdgeS005G015082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G015082P05LogY_exact : logCoordinate q11EdgeS005G015082P05LogDown = q11EdgeS005G015082P05LogY := by
  have hBridge1 : q11EdgeS005G015082P05LogDown = N3.frac (1301871366637) (1099511627776) := by simp only [q11EdgeS005G015082P05LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1301871366637 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (202359738861 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G015082P05LogDown - (1 : Rat)) = N3.frac (202359738861) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((1301871366637 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2401382994413 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G015082P05LogDown + (1 : Rat)) = N3.frac (2401382994413) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2401382994413 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2401382994413 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (202359738861 : Int) * 1099511627776 * (2401382994413 : Int) = (202359738861 : Int) * 1099511627776 * (2401382994413 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G015082P05LogDown - (1 : Rat)) / (q11EdgeS005G015082P05LogDown + (1 : Rat))) = N3.frac (202359738861) (2401382994413) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G015082P05LogDown = ((q11EdgeS005G015082P05LogDown - (1 : Rat)) / (q11EdgeS005G015082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G015082P05LogDown = N3.frac (202359738861) (2401382994413) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G015082P05LogY = N3.frac (202359738861) (2401382994413) := by simp only [q11EdgeS005G015082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2401382994413 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2401382994413 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (202359738861 : Int) * 2401382994413 = (202359738861 : Int) * 2401382994413 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G015082P05LogDown = q11EdgeS005G015082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G015082P05LogH0 : Rat := ((351567049046550037243644192028176025130623945321001528628766767247832779996153716989843037941144953717100337234998653589018164 : Rat) / 350733296931503969664147602587528329276442114075509539734555919399379752971783054962412149054023859403690529232847882534211695)
def q11EdgeS005G015082P05LogH1 : Rat := ((61081540664853835105410873235194993840028478264889691441585644344326328009480502679255819010697150967 : Rat) / 182463243524185444234543179400676964155876078741922117472787308509654624591771778483864753688666704965)
def q11EdgeS005G015082P05LogH2 : Rat := ((2120170125513444406687610700162898483357614345671291604145102082756026219424 : Rat) / 10547056545889747039114679230821889122742047679037150787198867366429378010495)
def q11EdgeS005G015082P05LogH3 : Rat := ((367827596036458754753228415163692488586171878239655 : Rat) / 2560568794357169833577547163097201710074711582893597)
def q11EdgeS005G015082P05LogH4 : Rat := ((63801588319622439303556148 : Rat) / 570897388299738692532242331)
def q11EdgeS005G015082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G015082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G015082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G015082P05LogP1 : Rat := ((40949463911892113577321 : Rat) / 5766640285855946389214569)
def q11EdgeS005G015082P05LogP2 : Rat := ((1676858594671354561399834661759702471845537041 : Rat) / 33254140186456751085422690429833788442528721855761)
def q11EdgeS005G015082P05LogP3 : Rat := ((68666460507840758837081489989191005566456692839881955685594923047161 : Rat) / 191764664470722673438448713287670711322582685073402741585433952116897782009)
def q11EdgeS005G015082P05LogP4 : Rat := ((2811854746523190168259543792614044874390868493189807150099180542030575202454389509703035681 : Rat) / 1105837839540517843845716238791981600944703507526800711956286718240331058131950172629483355688889121)
def q11EdgeS005G015082P05LogP5 : Rat := ((115143944468233922316562043085064096456831772780583418958311781459483541864779074092342343191095118792750215390601 : Rat) / 6376969035118253993893592774318696895935311165009264358810107625443268235850600999316584528254979261885282349688143318803849)
def q11EdgeS005G015082P05LogP6 : Rat := ((4715082798674854564014441634389130700643516711071335630023562017457596621014908561486479391002787782448394186712674267552613329430159921 : Rat) / 36773686539568846839791519658725448375435352969406833093274068058901626393822012918038732700185933764022712442434839853772338354791830574623684076081)
theorem q11EdgeS005G015082P05LogH6_exact : hsum (q11EdgeS005G015082P05LogY ^ 2) 6 0 = q11EdgeS005G015082P05LogH6 := by
  have hBridge1 : q11EdgeS005G015082P05LogY = N3.frac (202359738861) (2401382994413) := by simp only [q11EdgeS005G015082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2401382994413 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2401382994413 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5766640285855946389214569 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (202359738861 : Int) * (202359738861 : Int) * (5766640285855946389214569 : Int) = (40949463911892113577321 : Int) * 2401382994413 * 2401382994413 := by decide +kernel
  have hBridge6 : (q11EdgeS005G015082P05LogY * q11EdgeS005G015082P05LogY) = N3.frac (40949463911892113577321) (5766640285855946389214569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082P05LogY ^ 2) = (q11EdgeS005G015082P05LogY * q11EdgeS005G015082P05LogY) := pow_two q11EdgeS005G015082P05LogY
  have hBridge8 : (q11EdgeS005G015082P05LogY ^ 2) = N3.frac (40949463911892113577321) (5766640285855946389214569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G015082P05LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G015082P05LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G015082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G015082P05LogH5_exact : hsum (q11EdgeS005G015082P05LogY ^ 2) 5 1 = q11EdgeS005G015082P05LogH5 := by
  have hBridge1 : q11EdgeS005G015082P05LogY = N3.frac (202359738861) (2401382994413) := by simp only [q11EdgeS005G015082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2401382994413 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2401382994413 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5766640285855946389214569 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (202359738861 : Int) * (202359738861 : Int) * (5766640285855946389214569 : Int) = (40949463911892113577321 : Int) * 2401382994413 * 2401382994413 := by decide +kernel
  have hBridge6 : (q11EdgeS005G015082P05LogY * q11EdgeS005G015082P05LogY) = N3.frac (40949463911892113577321) (5766640285855946389214569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082P05LogY ^ 2) = (q11EdgeS005G015082P05LogY * q11EdgeS005G015082P05LogY) := pow_two q11EdgeS005G015082P05LogY
  have hBridge8 : (q11EdgeS005G015082P05LogY ^ 2) = N3.frac (40949463911892113577321) (5766640285855946389214569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G015082P05LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G015082P05LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G015082P05LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G015082P05LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5766640285855946389214569 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (40949463911892113577321 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5766640285855946389214569 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G015082P05LogY ^ 2) * q11EdgeS005G015082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G015082P05LogY ^ 2) * q11EdgeS005G015082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G015082P05LogY ^ 2) * q11EdgeS005G015082P05LogH6)) = q11EdgeS005G015082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G015082P05LogY ^ 2) 5 0 q11EdgeS005G015082P05LogH6 q11EdgeS005G015082P05LogH5 q11EdgeS005G015082P05LogH6_exact hBridge32
theorem q11EdgeS005G015082P05LogH4_exact : hsum (q11EdgeS005G015082P05LogY ^ 2) 4 2 = q11EdgeS005G015082P05LogH4 := by
  have hBridge1 : q11EdgeS005G015082P05LogY = N3.frac (202359738861) (2401382994413) := by simp only [q11EdgeS005G015082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2401382994413 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2401382994413 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5766640285855946389214569 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (202359738861 : Int) * (202359738861 : Int) * (5766640285855946389214569 : Int) = (40949463911892113577321 : Int) * 2401382994413 * 2401382994413 := by decide +kernel
  have hBridge6 : (q11EdgeS005G015082P05LogY * q11EdgeS005G015082P05LogY) = N3.frac (40949463911892113577321) (5766640285855946389214569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082P05LogY ^ 2) = (q11EdgeS005G015082P05LogY * q11EdgeS005G015082P05LogY) := pow_two q11EdgeS005G015082P05LogY
  have hBridge8 : (q11EdgeS005G015082P05LogY ^ 2) = N3.frac (40949463911892113577321) (5766640285855946389214569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G015082P05LogH4 = N3.frac (63801588319622439303556148) (570897388299738692532242331) := by simp only [q11EdgeS005G015082P05LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G015082P05LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G015082P05LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5766640285855946389214569 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (63433043144415410281360259 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (40949463911892113577321 : Int) * (1 : Int) * (63433043144415410281360259 : Int) = (40949463911892113577321 : Int) * 5766640285855946389214569 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G015082P05LogY ^ 2) * q11EdgeS005G015082P05LogH5) = N3.frac (40949463911892113577321) (63433043144415410281360259) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (63433043144415410281360259 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (570897388299738692532242331 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 63433043144415410281360259 + (40949463911892113577321 : Int) * 9) * (570897388299738692532242331 : Int) = (63801588319622439303556148 : Int) * 9 * 63433043144415410281360259 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G015082P05LogY ^ 2) * q11EdgeS005G015082P05LogH5)) = N3.frac (63801588319622439303556148) (570897388299738692532242331) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (570897388299738692532242331 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (570897388299738692532242331 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (63801588319622439303556148 : Int) * 570897388299738692532242331 = (63801588319622439303556148 : Int) * 570897388299738692532242331 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G015082P05LogY ^ 2) * q11EdgeS005G015082P05LogH5)) = q11EdgeS005G015082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G015082P05LogY ^ 2) 4 1 q11EdgeS005G015082P05LogH5 q11EdgeS005G015082P05LogH4 q11EdgeS005G015082P05LogH5_exact hBridge32
theorem q11EdgeS005G015082P05LogH3_exact : hsum (q11EdgeS005G015082P05LogY ^ 2) 3 3 = q11EdgeS005G015082P05LogH3 := by
  have hBridge1 : q11EdgeS005G015082P05LogY = N3.frac (202359738861) (2401382994413) := by simp only [q11EdgeS005G015082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2401382994413 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2401382994413 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5766640285855946389214569 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (202359738861 : Int) * (202359738861 : Int) * (5766640285855946389214569 : Int) = (40949463911892113577321 : Int) * 2401382994413 * 2401382994413 := by decide +kernel
  have hBridge6 : (q11EdgeS005G015082P05LogY * q11EdgeS005G015082P05LogY) = N3.frac (40949463911892113577321) (5766640285855946389214569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082P05LogY ^ 2) = (q11EdgeS005G015082P05LogY * q11EdgeS005G015082P05LogY) := pow_two q11EdgeS005G015082P05LogY
  have hBridge8 : (q11EdgeS005G015082P05LogY ^ 2) = N3.frac (40949463911892113577321) (5766640285855946389214569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G015082P05LogH3 = N3.frac (367827596036458754753228415163692488586171878239655) (2560568794357169833577547163097201710074711582893597) := by simp only [q11EdgeS005G015082P05LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G015082P05LogH4 = N3.frac (63801588319622439303556148) (570897388299738692532242331) := by simp only [q11EdgeS005G015082P05LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5766640285855946389214569 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (570897388299738692532242331 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (365795542051024261939649594728171672867815940413371 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (40949463911892113577321 : Int) * (63801588319622439303556148 : Int) * (365795542051024261939649594728171672867815940413371 : Int) = (290293426490641830511260062217259388336562546612 : Int) * 5766640285855946389214569 * 570897388299738692532242331 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G015082P05LogY ^ 2) * q11EdgeS005G015082P05LogH4) = N3.frac (290293426490641830511260062217259388336562546612) (365795542051024261939649594728171672867815940413371) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (365795542051024261939649594728171672867815940413371 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2560568794357169833577547163097201710074711582893597 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 365795542051024261939649594728171672867815940413371 + (290293426490641830511260062217259388336562546612 : Int) * 7) * (2560568794357169833577547163097201710074711582893597 : Int) = (367827596036458754753228415163692488586171878239655 : Int) * 7 * 365795542051024261939649594728171672867815940413371 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G015082P05LogY ^ 2) * q11EdgeS005G015082P05LogH4)) = N3.frac (367827596036458754753228415163692488586171878239655) (2560568794357169833577547163097201710074711582893597) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2560568794357169833577547163097201710074711582893597 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2560568794357169833577547163097201710074711582893597 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (367827596036458754753228415163692488586171878239655 : Int) * 2560568794357169833577547163097201710074711582893597 = (367827596036458754753228415163692488586171878239655 : Int) * 2560568794357169833577547163097201710074711582893597 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G015082P05LogY ^ 2) * q11EdgeS005G015082P05LogH4)) = q11EdgeS005G015082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G015082P05LogY ^ 2) 3 2 q11EdgeS005G015082P05LogH4 q11EdgeS005G015082P05LogH3 q11EdgeS005G015082P05LogH4_exact hBridge32
theorem q11EdgeS005G015082P05LogH2_exact : hsum (q11EdgeS005G015082P05LogY ^ 2) 2 4 = q11EdgeS005G015082P05LogH2 := by
  have hBridge1 : q11EdgeS005G015082P05LogY = N3.frac (202359738861) (2401382994413) := by simp only [q11EdgeS005G015082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2401382994413 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2401382994413 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5766640285855946389214569 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (202359738861 : Int) * (202359738861 : Int) * (5766640285855946389214569 : Int) = (40949463911892113577321 : Int) * 2401382994413 * 2401382994413 := by decide +kernel
  have hBridge6 : (q11EdgeS005G015082P05LogY * q11EdgeS005G015082P05LogY) = N3.frac (40949463911892113577321) (5766640285855946389214569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082P05LogY ^ 2) = (q11EdgeS005G015082P05LogY * q11EdgeS005G015082P05LogY) := pow_two q11EdgeS005G015082P05LogY
  have hBridge8 : (q11EdgeS005G015082P05LogY ^ 2) = N3.frac (40949463911892113577321) (5766640285855946389214569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G015082P05LogH2 = N3.frac (2120170125513444406687610700162898483357614345671291604145102082756026219424) (10547056545889747039114679230821889122742047679037150787198867366429378010495) := by simp only [q11EdgeS005G015082P05LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G015082P05LogH3 = N3.frac (367827596036458754753228415163692488586171878239655) (2560568794357169833577547163097201710074711582893597) := by simp only [q11EdgeS005G015082P05LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5766640285855946389214569 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2560568794357169833577547163097201710074711582893597 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2109411309177949407822935846164377824548409535807430157439773473285875602099 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (40949463911892113577321 : Int) * (367827596036458754753228415163692488586171878239655 : Int) * (2109411309177949407822935846164377824548409535807430157439773473285875602099 : Int) = (2151763267098999772934970799704131761840961972772289341065721894030123465 : Int) * 5766640285855946389214569 * 2560568794357169833577547163097201710074711582893597 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G015082P05LogY ^ 2) * q11EdgeS005G015082P05LogH3) = N3.frac (2151763267098999772934970799704131761840961972772289341065721894030123465) (2109411309177949407822935846164377824548409535807430157439773473285875602099) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2109411309177949407822935846164377824548409535807430157439773473285875602099 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (10547056545889747039114679230821889122742047679037150787198867366429378010495 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 2109411309177949407822935846164377824548409535807430157439773473285875602099 + (2151763267098999772934970799704131761840961972772289341065721894030123465 : Int) * 5) * (10547056545889747039114679230821889122742047679037150787198867366429378010495 : Int) = (2120170125513444406687610700162898483357614345671291604145102082756026219424 : Int) * 5 * 2109411309177949407822935846164377824548409535807430157439773473285875602099 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G015082P05LogY ^ 2) * q11EdgeS005G015082P05LogH3)) = N3.frac (2120170125513444406687610700162898483357614345671291604145102082756026219424) (10547056545889747039114679230821889122742047679037150787198867366429378010495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10547056545889747039114679230821889122742047679037150787198867366429378010495 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (10547056545889747039114679230821889122742047679037150787198867366429378010495 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2120170125513444406687610700162898483357614345671291604145102082756026219424 : Int) * 10547056545889747039114679230821889122742047679037150787198867366429378010495 = (2120170125513444406687610700162898483357614345671291604145102082756026219424 : Int) * 10547056545889747039114679230821889122742047679037150787198867366429378010495 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G015082P05LogY ^ 2) * q11EdgeS005G015082P05LogH3)) = q11EdgeS005G015082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G015082P05LogY ^ 2) 2 3 q11EdgeS005G015082P05LogH3 q11EdgeS005G015082P05LogH2 q11EdgeS005G015082P05LogH3_exact hBridge32
theorem q11EdgeS005G015082P05LogH1_exact : hsum (q11EdgeS005G015082P05LogY ^ 2) 1 5 = q11EdgeS005G015082P05LogH1 := by
  have hBridge1 : q11EdgeS005G015082P05LogY = N3.frac (202359738861) (2401382994413) := by simp only [q11EdgeS005G015082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2401382994413 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2401382994413 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5766640285855946389214569 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (202359738861 : Int) * (202359738861 : Int) * (5766640285855946389214569 : Int) = (40949463911892113577321 : Int) * 2401382994413 * 2401382994413 := by decide +kernel
  have hBridge6 : (q11EdgeS005G015082P05LogY * q11EdgeS005G015082P05LogY) = N3.frac (40949463911892113577321) (5766640285855946389214569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082P05LogY ^ 2) = (q11EdgeS005G015082P05LogY * q11EdgeS005G015082P05LogY) := pow_two q11EdgeS005G015082P05LogY
  have hBridge8 : (q11EdgeS005G015082P05LogY ^ 2) = N3.frac (40949463911892113577321) (5766640285855946389214569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G015082P05LogH1 = N3.frac (61081540664853835105410873235194993840028478264889691441585644344326328009480502679255819010697150967) (182463243524185444234543179400676964155876078741922117472787308509654624591771778483864753688666704965) := by simp only [q11EdgeS005G015082P05LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G015082P05LogH2 = N3.frac (2120170125513444406687610700162898483357614345671291604145102082756026219424) (10547056545889747039114679230821889122742047679037150787198867366429378010495) := by simp only [q11EdgeS005G015082P05LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5766640285855946389214569 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (10547056545889747039114679230821889122742047679037150787198867366429378010495 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (60821081174728481411514393133558988051958692913974039157595769503218208197257259494621584562888901655 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (40949463911892113577321 : Int) * (2120170125513444406687610700162898483357614345671291604145102082756026219424 : Int) * (60821081174728481411514393133558988051958692913974039157595769503218208197257259494621584562888901655 : Int) = (86819830041784564632160033878668596023261783638550761329958280369373270741081061544744815936083104 : Int) * 5766640285855946389214569 * 10547056545889747039114679230821889122742047679037150787198867366429378010495 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G015082P05LogY ^ 2) * q11EdgeS005G015082P05LogH2) = N3.frac (86819830041784564632160033878668596023261783638550761329958280369373270741081061544744815936083104) (60821081174728481411514393133558988051958692913974039157595769503218208197257259494621584562888901655) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (60821081174728481411514393133558988051958692913974039157595769503218208197257259494621584562888901655 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (182463243524185444234543179400676964155876078741922117472787308509654624591771778483864753688666704965 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 60821081174728481411514393133558988051958692913974039157595769503218208197257259494621584562888901655 + (86819830041784564632160033878668596023261783638550761329958280369373270741081061544744815936083104 : Int) * 3) * (182463243524185444234543179400676964155876078741922117472787308509654624591771778483864753688666704965 : Int) = (61081540664853835105410873235194993840028478264889691441585644344326328009480502679255819010697150967 : Int) * 3 * 60821081174728481411514393133558988051958692913974039157595769503218208197257259494621584562888901655 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G015082P05LogY ^ 2) * q11EdgeS005G015082P05LogH2)) = N3.frac (61081540664853835105410873235194993840028478264889691441585644344326328009480502679255819010697150967) (182463243524185444234543179400676964155876078741922117472787308509654624591771778483864753688666704965) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (182463243524185444234543179400676964155876078741922117472787308509654624591771778483864753688666704965 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (182463243524185444234543179400676964155876078741922117472787308509654624591771778483864753688666704965 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (61081540664853835105410873235194993840028478264889691441585644344326328009480502679255819010697150967 : Int) * 182463243524185444234543179400676964155876078741922117472787308509654624591771778483864753688666704965 = (61081540664853835105410873235194993840028478264889691441585644344326328009480502679255819010697150967 : Int) * 182463243524185444234543179400676964155876078741922117472787308509654624591771778483864753688666704965 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G015082P05LogY ^ 2) * q11EdgeS005G015082P05LogH2)) = q11EdgeS005G015082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G015082P05LogY ^ 2) 1 4 q11EdgeS005G015082P05LogH2 q11EdgeS005G015082P05LogH1 q11EdgeS005G015082P05LogH2_exact hBridge32
theorem q11EdgeS005G015082P05LogH0_exact : hsum (q11EdgeS005G015082P05LogY ^ 2) 0 6 = q11EdgeS005G015082P05LogH0 := by
  have hBridge1 : q11EdgeS005G015082P05LogY = N3.frac (202359738861) (2401382994413) := by simp only [q11EdgeS005G015082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2401382994413 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2401382994413 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5766640285855946389214569 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (202359738861 : Int) * (202359738861 : Int) * (5766640285855946389214569 : Int) = (40949463911892113577321 : Int) * 2401382994413 * 2401382994413 := by decide +kernel
  have hBridge6 : (q11EdgeS005G015082P05LogY * q11EdgeS005G015082P05LogY) = N3.frac (40949463911892113577321) (5766640285855946389214569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082P05LogY ^ 2) = (q11EdgeS005G015082P05LogY * q11EdgeS005G015082P05LogY) := pow_two q11EdgeS005G015082P05LogY
  have hBridge8 : (q11EdgeS005G015082P05LogY ^ 2) = N3.frac (40949463911892113577321) (5766640285855946389214569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G015082P05LogH0 = N3.frac (351567049046550037243644192028176025130623945321001528628766767247832779996153716989843037941144953717100337234998653589018164) (350733296931503969664147602587528329276442114075509539734555919399379752971783054962412149054023859403690529232847882534211695) := by simp only [q11EdgeS005G015082P05LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G015082P05LogH1 = N3.frac (61081540664853835105410873235194993840028478264889691441585644344326328009480502679255819010697150967) (182463243524185444234543179400676964155876078741922117472787308509654624591771778483864753688666704965) := by simp only [q11EdgeS005G015082P05LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5766640285855946389214569 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (182463243524185444234543179400676964155876078741922117472787308509654624591771778483864753688666704965 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (350733296931503969664147602587528329276442114075509539734555919399379752971783054962412149054023859403690529232847882534211695 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (40949463911892113577321 : Int) * (61081540664853835105410873235194993840028478264889691441585644344326328009480502679255819010697150967 : Int) * (350733296931503969664147602587528329276442114075509539734555919399379752971783054962412149054023859403690529232847882534211695 : Int) = (833752115046067579496589440647695854181831245491988894210847848453027024370662027430888887121094313409808002150771054806469 : Int) * 5766640285855946389214569 * 182463243524185444234543179400676964155876078741922117472787308509654624591771778483864753688666704965 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G015082P05LogY ^ 2) * q11EdgeS005G015082P05LogH1) = N3.frac (833752115046067579496589440647695854181831245491988894210847848453027024370662027430888887121094313409808002150771054806469) (350733296931503969664147602587528329276442114075509539734555919399379752971783054962412149054023859403690529232847882534211695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (350733296931503969664147602587528329276442114075509539734555919399379752971783054962412149054023859403690529232847882534211695 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (350733296931503969664147602587528329276442114075509539734555919399379752971783054962412149054023859403690529232847882534211695 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 350733296931503969664147602587528329276442114075509539734555919399379752971783054962412149054023859403690529232847882534211695 + (833752115046067579496589440647695854181831245491988894210847848453027024370662027430888887121094313409808002150771054806469 : Int) * 1) * (350733296931503969664147602587528329276442114075509539734555919399379752971783054962412149054023859403690529232847882534211695 : Int) = (351567049046550037243644192028176025130623945321001528628766767247832779996153716989843037941144953717100337234998653589018164 : Int) * 1 * 350733296931503969664147602587528329276442114075509539734555919399379752971783054962412149054023859403690529232847882534211695 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G015082P05LogY ^ 2) * q11EdgeS005G015082P05LogH1)) = N3.frac (351567049046550037243644192028176025130623945321001528628766767247832779996153716989843037941144953717100337234998653589018164) (350733296931503969664147602587528329276442114075509539734555919399379752971783054962412149054023859403690529232847882534211695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (350733296931503969664147602587528329276442114075509539734555919399379752971783054962412149054023859403690529232847882534211695 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (350733296931503969664147602587528329276442114075509539734555919399379752971783054962412149054023859403690529232847882534211695 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (351567049046550037243644192028176025130623945321001528628766767247832779996153716989843037941144953717100337234998653589018164 : Int) * 350733296931503969664147602587528329276442114075509539734555919399379752971783054962412149054023859403690529232847882534211695 = (351567049046550037243644192028176025130623945321001528628766767247832779996153716989843037941144953717100337234998653589018164 : Int) * 350733296931503969664147602587528329276442114075509539734555919399379752971783054962412149054023859403690529232847882534211695 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G015082P05LogY ^ 2) * q11EdgeS005G015082P05LogH1)) = q11EdgeS005G015082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G015082P05LogY ^ 2) 0 5 q11EdgeS005G015082P05LogH1 q11EdgeS005G015082P05LogH0 q11EdgeS005G015082P05LogH1_exact hBridge32
theorem q11EdgeS005G015082P05LogP0_exact : (q11EdgeS005G015082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G015082P05LogP0 := by
  have hBridge1 : q11EdgeS005G015082P05LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G015082P05LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G015082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G015082P05LogP1_exact : (q11EdgeS005G015082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G015082P05LogP1 := by
  have hBridge1 : q11EdgeS005G015082P05LogP1 = N3.frac (40949463911892113577321) (5766640285855946389214569) := by simp only [q11EdgeS005G015082P05LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G015082P05LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G015082P05LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G015082P05LogY = N3.frac (202359738861) (2401382994413) := by simp only [q11EdgeS005G015082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2401382994413 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2401382994413 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5766640285855946389214569 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (202359738861 : Int) * (202359738861 : Int) * (5766640285855946389214569 : Int) = (40949463911892113577321 : Int) * 2401382994413 * 2401382994413 := by decide +kernel
  have hBridge8 : (q11EdgeS005G015082P05LogY * q11EdgeS005G015082P05LogY) = N3.frac (40949463911892113577321) (5766640285855946389214569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G015082P05LogY ^ 2) = (q11EdgeS005G015082P05LogY * q11EdgeS005G015082P05LogY) := pow_two q11EdgeS005G015082P05LogY
  have hBridge10 : (q11EdgeS005G015082P05LogY ^ 2) = N3.frac (40949463911892113577321) (5766640285855946389214569) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5766640285855946389214569 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (5766640285855946389214569 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (40949463911892113577321 : Int) * (5766640285855946389214569 : Int) = (40949463911892113577321 : Int) * 1 * 5766640285855946389214569 := by decide +kernel
  have hBridge15 : (q11EdgeS005G015082P05LogP0 * (q11EdgeS005G015082P05LogY ^ 2)) = N3.frac (40949463911892113577321) (5766640285855946389214569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5766640285855946389214569 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (5766640285855946389214569 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (40949463911892113577321 : Int) * 5766640285855946389214569 = (40949463911892113577321 : Int) * 5766640285855946389214569 := by decide +kernel
  have hBridge19 : (q11EdgeS005G015082P05LogP0 * (q11EdgeS005G015082P05LogY ^ 2)) = q11EdgeS005G015082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G015082P05LogY ^ 2) 0 q11EdgeS005G015082P05LogP0 q11EdgeS005G015082P05LogP1 q11EdgeS005G015082P05LogP0_exact hBridge19
theorem q11EdgeS005G015082P05LogP2_exact : (q11EdgeS005G015082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G015082P05LogP2 := by
  have hBridge1 : q11EdgeS005G015082P05LogP2 = N3.frac (1676858594671354561399834661759702471845537041) (33254140186456751085422690429833788442528721855761) := by simp only [q11EdgeS005G015082P05LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G015082P05LogP1 = N3.frac (40949463911892113577321) (5766640285855946389214569) := by simp only [q11EdgeS005G015082P05LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G015082P05LogY = N3.frac (202359738861) (2401382994413) := by simp only [q11EdgeS005G015082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2401382994413 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2401382994413 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5766640285855946389214569 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (202359738861 : Int) * (202359738861 : Int) * (5766640285855946389214569 : Int) = (40949463911892113577321 : Int) * 2401382994413 * 2401382994413 := by decide +kernel
  have hBridge8 : (q11EdgeS005G015082P05LogY * q11EdgeS005G015082P05LogY) = N3.frac (40949463911892113577321) (5766640285855946389214569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G015082P05LogY ^ 2) = (q11EdgeS005G015082P05LogY * q11EdgeS005G015082P05LogY) := pow_two q11EdgeS005G015082P05LogY
  have hBridge10 : (q11EdgeS005G015082P05LogY ^ 2) = N3.frac (40949463911892113577321) (5766640285855946389214569) := hBridge9.trans hBridge8
  have hInt11 : (5766640285855946389214569 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5766640285855946389214569 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (33254140186456751085422690429833788442528721855761 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (40949463911892113577321 : Int) * (40949463911892113577321 : Int) * (33254140186456751085422690429833788442528721855761 : Int) = (1676858594671354561399834661759702471845537041 : Int) * 5766640285855946389214569 * 5766640285855946389214569 := by decide +kernel
  have hBridge15 : (q11EdgeS005G015082P05LogP1 * (q11EdgeS005G015082P05LogY ^ 2)) = N3.frac (1676858594671354561399834661759702471845537041) (33254140186456751085422690429833788442528721855761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (33254140186456751085422690429833788442528721855761 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (33254140186456751085422690429833788442528721855761 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1676858594671354561399834661759702471845537041 : Int) * 33254140186456751085422690429833788442528721855761 = (1676858594671354561399834661759702471845537041 : Int) * 33254140186456751085422690429833788442528721855761 := by decide +kernel
  have hBridge19 : (q11EdgeS005G015082P05LogP1 * (q11EdgeS005G015082P05LogY ^ 2)) = q11EdgeS005G015082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G015082P05LogY ^ 2) 1 q11EdgeS005G015082P05LogP1 q11EdgeS005G015082P05LogP2 q11EdgeS005G015082P05LogP1_exact hBridge19
theorem q11EdgeS005G015082P05LogP3_exact : (q11EdgeS005G015082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G015082P05LogP3 := by
  have hBridge1 : q11EdgeS005G015082P05LogP3 = N3.frac (68666460507840758837081489989191005566456692839881955685594923047161) (191764664470722673438448713287670711322582685073402741585433952116897782009) := by simp only [q11EdgeS005G015082P05LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G015082P05LogP2 = N3.frac (1676858594671354561399834661759702471845537041) (33254140186456751085422690429833788442528721855761) := by simp only [q11EdgeS005G015082P05LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G015082P05LogY = N3.frac (202359738861) (2401382994413) := by simp only [q11EdgeS005G015082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2401382994413 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2401382994413 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5766640285855946389214569 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (202359738861 : Int) * (202359738861 : Int) * (5766640285855946389214569 : Int) = (40949463911892113577321 : Int) * 2401382994413 * 2401382994413 := by decide +kernel
  have hBridge8 : (q11EdgeS005G015082P05LogY * q11EdgeS005G015082P05LogY) = N3.frac (40949463911892113577321) (5766640285855946389214569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G015082P05LogY ^ 2) = (q11EdgeS005G015082P05LogY * q11EdgeS005G015082P05LogY) := pow_two q11EdgeS005G015082P05LogY
  have hBridge10 : (q11EdgeS005G015082P05LogY ^ 2) = N3.frac (40949463911892113577321) (5766640285855946389214569) := hBridge9.trans hBridge8
  have hInt11 : (33254140186456751085422690429833788442528721855761 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5766640285855946389214569 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (191764664470722673438448713287670711322582685073402741585433952116897782009 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1676858594671354561399834661759702471845537041 : Int) * (40949463911892113577321 : Int) * (191764664470722673438448713287670711322582685073402741585433952116897782009 : Int) = (68666460507840758837081489989191005566456692839881955685594923047161 : Int) * 33254140186456751085422690429833788442528721855761 * 5766640285855946389214569 := by decide +kernel
  have hBridge15 : (q11EdgeS005G015082P05LogP2 * (q11EdgeS005G015082P05LogY ^ 2)) = N3.frac (68666460507840758837081489989191005566456692839881955685594923047161) (191764664470722673438448713287670711322582685073402741585433952116897782009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (191764664470722673438448713287670711322582685073402741585433952116897782009 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (191764664470722673438448713287670711322582685073402741585433952116897782009 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (68666460507840758837081489989191005566456692839881955685594923047161 : Int) * 191764664470722673438448713287670711322582685073402741585433952116897782009 = (68666460507840758837081489989191005566456692839881955685594923047161 : Int) * 191764664470722673438448713287670711322582685073402741585433952116897782009 := by decide +kernel
  have hBridge19 : (q11EdgeS005G015082P05LogP2 * (q11EdgeS005G015082P05LogY ^ 2)) = q11EdgeS005G015082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G015082P05LogY ^ 2) 2 q11EdgeS005G015082P05LogP2 q11EdgeS005G015082P05LogP3 q11EdgeS005G015082P05LogP2_exact hBridge19
theorem q11EdgeS005G015082P05LogP4_exact : (q11EdgeS005G015082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G015082P05LogP4 := by
  have hBridge1 : q11EdgeS005G015082P05LogP4 = N3.frac (2811854746523190168259543792614044874390868493189807150099180542030575202454389509703035681) (1105837839540517843845716238791981600944703507526800711956286718240331058131950172629483355688889121) := by simp only [q11EdgeS005G015082P05LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G015082P05LogP3 = N3.frac (68666460507840758837081489989191005566456692839881955685594923047161) (191764664470722673438448713287670711322582685073402741585433952116897782009) := by simp only [q11EdgeS005G015082P05LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G015082P05LogY = N3.frac (202359738861) (2401382994413) := by simp only [q11EdgeS005G015082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2401382994413 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2401382994413 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5766640285855946389214569 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (202359738861 : Int) * (202359738861 : Int) * (5766640285855946389214569 : Int) = (40949463911892113577321 : Int) * 2401382994413 * 2401382994413 := by decide +kernel
  have hBridge8 : (q11EdgeS005G015082P05LogY * q11EdgeS005G015082P05LogY) = N3.frac (40949463911892113577321) (5766640285855946389214569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G015082P05LogY ^ 2) = (q11EdgeS005G015082P05LogY * q11EdgeS005G015082P05LogY) := pow_two q11EdgeS005G015082P05LogY
  have hBridge10 : (q11EdgeS005G015082P05LogY ^ 2) = N3.frac (40949463911892113577321) (5766640285855946389214569) := hBridge9.trans hBridge8
  have hInt11 : (191764664470722673438448713287670711322582685073402741585433952116897782009 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5766640285855946389214569 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1105837839540517843845716238791981600944703507526800711956286718240331058131950172629483355688889121 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (68666460507840758837081489989191005566456692839881955685594923047161 : Int) * (40949463911892113577321 : Int) * (1105837839540517843845716238791981600944703507526800711956286718240331058131950172629483355688889121 : Int) = (2811854746523190168259543792614044874390868493189807150099180542030575202454389509703035681 : Int) * 191764664470722673438448713287670711322582685073402741585433952116897782009 * 5766640285855946389214569 := by decide +kernel
  have hBridge15 : (q11EdgeS005G015082P05LogP3 * (q11EdgeS005G015082P05LogY ^ 2)) = N3.frac (2811854746523190168259543792614044874390868493189807150099180542030575202454389509703035681) (1105837839540517843845716238791981600944703507526800711956286718240331058131950172629483355688889121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1105837839540517843845716238791981600944703507526800711956286718240331058131950172629483355688889121 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1105837839540517843845716238791981600944703507526800711956286718240331058131950172629483355688889121 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2811854746523190168259543792614044874390868493189807150099180542030575202454389509703035681 : Int) * 1105837839540517843845716238791981600944703507526800711956286718240331058131950172629483355688889121 = (2811854746523190168259543792614044874390868493189807150099180542030575202454389509703035681 : Int) * 1105837839540517843845716238791981600944703507526800711956286718240331058131950172629483355688889121 := by decide +kernel
  have hBridge19 : (q11EdgeS005G015082P05LogP3 * (q11EdgeS005G015082P05LogY ^ 2)) = q11EdgeS005G015082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G015082P05LogY ^ 2) 3 q11EdgeS005G015082P05LogP3 q11EdgeS005G015082P05LogP4 q11EdgeS005G015082P05LogP3_exact hBridge19
theorem q11EdgeS005G015082P05LogP5_exact : (q11EdgeS005G015082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G015082P05LogP5 := by
  have hBridge1 : q11EdgeS005G015082P05LogP5 = N3.frac (115143944468233922316562043085064096456831772780583418958311781459483541864779074092342343191095118792750215390601) (6376969035118253993893592774318696895935311165009264358810107625443268235850600999316584528254979261885282349688143318803849) := by simp only [q11EdgeS005G015082P05LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G015082P05LogP4 = N3.frac (2811854746523190168259543792614044874390868493189807150099180542030575202454389509703035681) (1105837839540517843845716238791981600944703507526800711956286718240331058131950172629483355688889121) := by simp only [q11EdgeS005G015082P05LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G015082P05LogY = N3.frac (202359738861) (2401382994413) := by simp only [q11EdgeS005G015082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2401382994413 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2401382994413 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5766640285855946389214569 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (202359738861 : Int) * (202359738861 : Int) * (5766640285855946389214569 : Int) = (40949463911892113577321 : Int) * 2401382994413 * 2401382994413 := by decide +kernel
  have hBridge8 : (q11EdgeS005G015082P05LogY * q11EdgeS005G015082P05LogY) = N3.frac (40949463911892113577321) (5766640285855946389214569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G015082P05LogY ^ 2) = (q11EdgeS005G015082P05LogY * q11EdgeS005G015082P05LogY) := pow_two q11EdgeS005G015082P05LogY
  have hBridge10 : (q11EdgeS005G015082P05LogY ^ 2) = N3.frac (40949463911892113577321) (5766640285855946389214569) := hBridge9.trans hBridge8
  have hInt11 : (1105837839540517843845716238791981600944703507526800711956286718240331058131950172629483355688889121 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5766640285855946389214569 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (6376969035118253993893592774318696895935311165009264358810107625443268235850600999316584528254979261885282349688143318803849 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2811854746523190168259543792614044874390868493189807150099180542030575202454389509703035681 : Int) * (40949463911892113577321 : Int) * (6376969035118253993893592774318696895935311165009264358810107625443268235850600999316584528254979261885282349688143318803849 : Int) = (115143944468233922316562043085064096456831772780583418958311781459483541864779074092342343191095118792750215390601 : Int) * 1105837839540517843845716238791981600944703507526800711956286718240331058131950172629483355688889121 * 5766640285855946389214569 := by decide +kernel
  have hBridge15 : (q11EdgeS005G015082P05LogP4 * (q11EdgeS005G015082P05LogY ^ 2)) = N3.frac (115143944468233922316562043085064096456831772780583418958311781459483541864779074092342343191095118792750215390601) (6376969035118253993893592774318696895935311165009264358810107625443268235850600999316584528254979261885282349688143318803849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6376969035118253993893592774318696895935311165009264358810107625443268235850600999316584528254979261885282349688143318803849 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (6376969035118253993893592774318696895935311165009264358810107625443268235850600999316584528254979261885282349688143318803849 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (115143944468233922316562043085064096456831772780583418958311781459483541864779074092342343191095118792750215390601 : Int) * 6376969035118253993893592774318696895935311165009264358810107625443268235850600999316584528254979261885282349688143318803849 = (115143944468233922316562043085064096456831772780583418958311781459483541864779074092342343191095118792750215390601 : Int) * 6376969035118253993893592774318696895935311165009264358810107625443268235850600999316584528254979261885282349688143318803849 := by decide +kernel
  have hBridge19 : (q11EdgeS005G015082P05LogP4 * (q11EdgeS005G015082P05LogY ^ 2)) = q11EdgeS005G015082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G015082P05LogY ^ 2) 4 q11EdgeS005G015082P05LogP4 q11EdgeS005G015082P05LogP5 q11EdgeS005G015082P05LogP4_exact hBridge19
theorem q11EdgeS005G015082P05LogP6_exact : (q11EdgeS005G015082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G015082P05LogP6 := by
  have hBridge1 : q11EdgeS005G015082P05LogP6 = N3.frac (4715082798674854564014441634389130700643516711071335630023562017457596621014908561486479391002787782448394186712674267552613329430159921) (36773686539568846839791519658725448375435352969406833093274068058901626393822012918038732700185933764022712442434839853772338354791830574623684076081) := by simp only [q11EdgeS005G015082P05LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G015082P05LogP5 = N3.frac (115143944468233922316562043085064096456831772780583418958311781459483541864779074092342343191095118792750215390601) (6376969035118253993893592774318696895935311165009264358810107625443268235850600999316584528254979261885282349688143318803849) := by simp only [q11EdgeS005G015082P05LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G015082P05LogY = N3.frac (202359738861) (2401382994413) := by simp only [q11EdgeS005G015082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2401382994413 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2401382994413 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5766640285855946389214569 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (202359738861 : Int) * (202359738861 : Int) * (5766640285855946389214569 : Int) = (40949463911892113577321 : Int) * 2401382994413 * 2401382994413 := by decide +kernel
  have hBridge8 : (q11EdgeS005G015082P05LogY * q11EdgeS005G015082P05LogY) = N3.frac (40949463911892113577321) (5766640285855946389214569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G015082P05LogY ^ 2) = (q11EdgeS005G015082P05LogY * q11EdgeS005G015082P05LogY) := pow_two q11EdgeS005G015082P05LogY
  have hBridge10 : (q11EdgeS005G015082P05LogY ^ 2) = N3.frac (40949463911892113577321) (5766640285855946389214569) := hBridge9.trans hBridge8
  have hInt11 : (6376969035118253993893592774318696895935311165009264358810107625443268235850600999316584528254979261885282349688143318803849 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5766640285855946389214569 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (36773686539568846839791519658725448375435352969406833093274068058901626393822012918038732700185933764022712442434839853772338354791830574623684076081 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (115143944468233922316562043085064096456831772780583418958311781459483541864779074092342343191095118792750215390601 : Int) * (40949463911892113577321 : Int) * (36773686539568846839791519658725448375435352969406833093274068058901626393822012918038732700185933764022712442434839853772338354791830574623684076081 : Int) = (4715082798674854564014441634389130700643516711071335630023562017457596621014908561486479391002787782448394186712674267552613329430159921 : Int) * 6376969035118253993893592774318696895935311165009264358810107625443268235850600999316584528254979261885282349688143318803849 * 5766640285855946389214569 := by decide +kernel
  have hBridge15 : (q11EdgeS005G015082P05LogP5 * (q11EdgeS005G015082P05LogY ^ 2)) = N3.frac (4715082798674854564014441634389130700643516711071335630023562017457596621014908561486479391002787782448394186712674267552613329430159921) (36773686539568846839791519658725448375435352969406833093274068058901626393822012918038732700185933764022712442434839853772338354791830574623684076081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (36773686539568846839791519658725448375435352969406833093274068058901626393822012918038732700185933764022712442434839853772338354791830574623684076081 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (36773686539568846839791519658725448375435352969406833093274068058901626393822012918038732700185933764022712442434839853772338354791830574623684076081 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (4715082798674854564014441634389130700643516711071335630023562017457596621014908561486479391002787782448394186712674267552613329430159921 : Int) * 36773686539568846839791519658725448375435352969406833093274068058901626393822012918038732700185933764022712442434839853772338354791830574623684076081 = (4715082798674854564014441634389130700643516711071335630023562017457596621014908561486479391002787782448394186712674267552613329430159921 : Int) * 36773686539568846839791519658725448375435352969406833093274068058901626393822012918038732700185933764022712442434839853772338354791830574623684076081 := by decide +kernel
  have hBridge19 : (q11EdgeS005G015082P05LogP5 * (q11EdgeS005G015082P05LogY ^ 2)) = q11EdgeS005G015082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G015082P05LogY ^ 2) 5 q11EdgeS005G015082P05LogP5 q11EdgeS005G015082P05LogP6 q11EdgeS005G015082P05LogP5_exact hBridge19
def q11EdgeS005G015082P05LogPositive : QI := ⟨((185747795299 : Rat) / 1099511627776), ((185747795301 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G015082P05LogPositive_exact : logPos q11EdgeS005G015082P05LogArgument q11EdgeS005G015082P05LogK = q11EdgeS005G015082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G015082P05LogArgument q11EdgeS005G015082P05LogK q11EdgeS005G015082P05LogDown q11EdgeS005G015082P05LogUp q11EdgeS005G015082P05LogY q11EdgeS005G015082P05LogH0 q11EdgeS005G015082P05LogP6 q11EdgeS005G015082P05LogPositive
    q11EdgeS005G015082P05LogDown_exact q11EdgeS005G015082P05LogUp_exact q11EdgeS005G015082P05LogY_exact q11EdgeS005G015082P05LogH0_exact q11EdgeS005G015082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G015082P05LogDown = N3.frac (1301871366637) (1099511627776) := by simp only [q11EdgeS005G015082P05LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G015082P05LogUp = N3.frac (650935683319) (549755813888) := by simp only [q11EdgeS005G015082P05LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G015082P05LogY = N3.frac (202359738861) (2401382994413) := by simp only [q11EdgeS005G015082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G015082P05LogH0 = N3.frac (351567049046550037243644192028176025130623945321001528628766767247832779996153716989843037941144953717100337234998653589018164) (350733296931503969664147602587528329276442114075509539734555919399379752971783054962412149054023859403690529232847882534211695) := by simp only [q11EdgeS005G015082P05LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G015082P05LogP6 = N3.frac (4715082798674854564014441634389130700643516711071335630023562017457596621014908561486479391002787782448394186712674267552613329430159921) (36773686539568846839791519658725448375435352969406833093274068058901626393822012918038732700185933764022712442434839853772338354791830574623684076081) := by simp only [q11EdgeS005G015082P05LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (1301871366637 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G015082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (2401382994413 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 2401382994413 ≤ (202359738861 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G015082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2401382994413 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (350733296931503969664147602587528329276442114075509539734555919399379752971783054962412149054023859403690529232847882534211695 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (842244974825718867227687083830853886286329617557507233716515298898076827646304628021450245656802300801581271672344959879731763055544260035 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (202359738861 : Int) * (351567049046550037243644192028176025130623945321001528628766767247832779996153716989843037941144953717100337234998653589018164 : Int) * (842244974825718867227687083830853886286329617557507233716515298898076827646304628021450245656802300801581271672344959879731763055544260035 : Int) = (71143016237192244569593662930821038399574034989151412152299058432746609028217330754479136147149007921540355513009362329960316084425671204 : Int) * 2401382994413 * 350733296931503969664147602587528329276442114075509539734555919399379752971783054962412149054023859403690529232847882534211695 := by decide +kernel
  have hBridge21 : (q11EdgeS005G015082P05LogY * q11EdgeS005G015082P05LogH0) = N3.frac (71143016237192244569593662930821038399574034989151412152299058432746609028217330754479136147149007921540355513009362329960316084425671204) (842244974825718867227687083830853886286329617557507233716515298898076827646304628021450245656802300801581271672344959879731763055544260035) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (842244974825718867227687083830853886286329617557507233716515298898076827646304628021450245656802300801581271672344959879731763055544260035 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (842244974825718867227687083830853886286329617557507233716515298898076827646304628021450245656802300801581271672344959879731763055544260035 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (71143016237192244569593662930821038399574034989151412152299058432746609028217330754479136147149007921540355513009362329960316084425671204 : Int) * (842244974825718867227687083830853886286329617557507233716515298898076827646304628021450245656802300801581271672344959879731763055544260035 : Int) = (142286032474384489139187325861642076799148069978302824304598116865493218056434661508958272294298015843080711026018724659920632168851342408 : Int) * 1 * 842244974825718867227687083830853886286329617557507233716515298898076827646304628021450245656802300801581271672344959879731763055544260035 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G015082P05LogY * q11EdgeS005G015082P05LogH0)) = N3.frac (142286032474384489139187325861642076799148069978302824304598116865493218056434661508958272294298015843080711026018724659920632168851342408) (842244974825718867227687083830853886286329617557507233716515298898076827646304628021450245656802300801581271672344959879731763055544260035) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2401382994413 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (36773686539568846839791519658725448375435352969406833093274068058901626393822012918038732700185933764022712442434839853772338354791830574623684076081 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (88307705497994869434107931558713873062848994146175772033949784885367146049392100184875019874688198584111341333556608616687928932419016092559588917249097089935453 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (202359738861 : Int) * (4715082798674854564014441634389130700643516711071335630023562017457596621014908561486479391002787782448394186712674267552613329430159921 : Int) * (88307705497994869434107931558713873062848994146175772033949784885367146049392100184875019874688198584111341333556608616687928932419016092559588917249097089935453 : Int) = (954142923847836606421116416967710525839020006305085065634052921129757575369252881290197131545582448579258326831967240820901278921594927551028389981 : Int) * 2401382994413 * 36773686539568846839791519658725448375435352969406833093274068058901626393822012918038732700185933764022712442434839853772338354791830574623684076081 := by decide +kernel
  have hBridge31 : (q11EdgeS005G015082P05LogY * q11EdgeS005G015082P05LogP6) = N3.frac (954142923847836606421116416967710525839020006305085065634052921129757575369252881290197131545582448579258326831967240820901278921594927551028389981) (88307705497994869434107931558713873062848994146175772033949784885367146049392100184875019874688198584111341333556608616687928932419016092559588917249097089935453) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2401382994413 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2401382994413 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (5766640285855946389214569 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (202359738861 : Int) * (202359738861 : Int) * (5766640285855946389214569 : Int) = (40949463911892113577321 : Int) * 2401382994413 * 2401382994413 := by decide +kernel
  have hBridge36 : (q11EdgeS005G015082P05LogY * q11EdgeS005G015082P05LogY) = N3.frac (40949463911892113577321) (5766640285855946389214569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G015082P05LogY ^ 2) = (q11EdgeS005G015082P05LogY * q11EdgeS005G015082P05LogY) := pow_two q11EdgeS005G015082P05LogY
  have hBridge38 : (q11EdgeS005G015082P05LogY ^ 2) = N3.frac (40949463911892113577321) (5766640285855946389214569) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (5766640285855946389214569 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (5766640285855946389214569 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 5766640285855946389214569 - (40949463911892113577321 : Int) * 1) * (5766640285855946389214569 : Int) = (5725690821944054275637248 : Int) * 1 * 5766640285855946389214569 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G015082P05LogY ^ 2)) = N3.frac (5725690821944054275637248) (5766640285855946389214569) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (88307705497994869434107931558713873062848994146175772033949784885367146049392100184875019874688198584111341333556608616687928932419016092559588917249097089935453 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (5766640285855946389214569 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (87680624039783992044187124640414049088322279928645035174076801844901394223750174597134014490277005047651133646285955185316602555074534920017264843934052149886976 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (5725690821944054275637248 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (954142923847836606421116416967710525839020006305085065634052921129757575369252881290197131545582448579258326831967240820901278921594927551028389981 : Int) * 5766640285855946389214569 * (87680624039783992044187124640414049088322279928645035174076801844901394223750174597134014490277005047651133646285955185316602555074534920017264843934052149886976 : Int) = (954142923847836606421116416967710525839020006305085065634052921129757575369252881290197131545582448579258326831967240820901278921594927551028389981 : Int) * 88307705497994869434107931558713873062848994146175772033949784885367146049392100184875019874688198584111341333556608616687928932419016092559588917249097089935453 * (5725690821944054275637248 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G015082P05LogY * q11EdgeS005G015082P05LogP6) / ((1 : Rat) - (q11EdgeS005G015082P05LogY ^ 2))) = N3.frac (954142923847836606421116416967710525839020006305085065634052921129757575369252881290197131545582448579258326831967240820901278921594927551028389981) (87680624039783992044187124640414049088322279928645035174076801844901394223750174597134014490277005047651133646285955185316602555074534920017264843934052149886976) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (87680624039783992044187124640414049088322279928645035174076801844901394223750174597134014490277005047651133646285955185316602555074534920017264843934052149886976 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (43840312019891996022093562320207024544161139964322517587038400922450697111875087298567007245138502523825566823142977592658301277537267460008632421967026074943488 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (954142923847836606421116416967710525839020006305085065634052921129757575369252881290197131545582448579258326831967240820901278921594927551028389981 : Int) * (43840312019891996022093562320207024544161139964322517587038400922450697111875087298567007245138502523825566823142977592658301277537267460008632421967026074943488 : Int) = (954142923847836606421116416967710525839020006305085065634052921129757575369252881290197131545582448579258326831967240820901278921594927551028389981 : Int) * 1 * 87680624039783992044187124640414049088322279928645035174076801844901394223750174597134014490277005047651133646285955185316602555074534920017264843934052149886976 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G015082P05LogY * q11EdgeS005G015082P05LogP6) / ((1 : Rat) - (q11EdgeS005G015082P05LogY ^ 2)))) = N3.frac (954142923847836606421116416967710525839020006305085065634052921129757575369252881290197131545582448579258326831967240820901278921594927551028389981) (43840312019891996022093562320207024544161139964322517587038400922450697111875087298567007245138502523825566823142977592658301277537267460008632421967026074943488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS005G015082P05LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS005G015082P05LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS005G015082P05LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G015082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((650935683319 : Int) * 1099511627776 - (1301871366637 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge70 : (q11EdgeS005G015082P05LogUp - q11EdgeS005G015082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1301871366637 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1301871366637 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 1099511627776 * (1301871366637 : Int) = (1 : Int) * 1099511627776 * (1301871366637 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G015082P05LogUp - q11EdgeS005G015082P05LogDown) / q11EdgeS005G015082P05LogDown) = N3.frac (1) (1301871366637) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (842244974825718867227687083830853886286329617557507233716515298898076827646304628021450245656802300801581271672344959879731763055544260035 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (43840312019891996022093562320207024544161139964322517587038400922450697111875087298567007245138502523825566823142977592658301277537267460008632421967026074943488 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (2411217161094059781215145927611386349928862698037738467287112050734788341153129801421185398482617638810406175272863767596206570264549710300474783208186434121891840 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((142286032474384489139187325861642076799148069978302824304598116865493218056434661508958272294298015843080711026018724659920632168851342408 : Int) * 43840312019891996022093562320207024544161139964322517587038400922450697111875087298567007245138502523825566823142977592658301277537267460008632421967026074943488 - (954142923847836606421116416967710525839020006305085065634052921129757575369252881290197131545582448579258326831967240820901278921594927551028389981 : Int) * 842244974825718867227687083830853886286329617557507233716515298898076827646304628021450245656802300801581271672344959879731763055544260035) * (2411217161094059781215145927611386349928862698037738467287112050734788341153129801421185398482617638810406175272863767596206570264549710300474783208186434121891840 : Int) = (407342915114655984344149397823305532125431411444792800027819517150141668504215070660389963403137860600038265249080040978803251993186764205061998087033380661957637 : Int) * 842244974825718867227687083830853886286329617557507233716515298898076827646304628021450245656802300801581271672344959879731763055544260035 * 43840312019891996022093562320207024544161139964322517587038400922450697111875087298567007245138502523825566823142977592658301277537267460008632421967026074943488 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G015082P05LogY * q11EdgeS005G015082P05LogH0)) - ((2 : Rat) * ((q11EdgeS005G015082P05LogY * q11EdgeS005G015082P05LogP6) / ((1 : Rat) - (q11EdgeS005G015082P05LogY ^ 2))))) = N3.frac (407342915114655984344149397823305532125431411444792800027819517150141668504215070660389963403137860600038265249080040978803251993186764205061998087033380661957637) (2411217161094059781215145927611386349928862698037738467287112050734788341153129801421185398482617638810406175272863767596206570264549710300474783208186434121891840) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G015082P05LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (2411217161094059781215145927611386349928862698037738467287112050734788341153129801421185398482617638810406175272863767596206570264549710300474783208186434121891840 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (2411217161094059781215145927611386349928862698037738467287112050734788341153129801421185398482617638810406175272863767596206570264549710300474783208186434121891840 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((407342915114655984344149397823305532125431411444792800027819517150141668504215070660389963403137860600038265249080040978803251993186764205061998087033380661957637 : Int) * 1 + (0 : Int) * 2411217161094059781215145927611386349928862698037738467287112050734788341153129801421185398482617638810406175272863767596206570264549710300474783208186434121891840) * (2411217161094059781215145927611386349928862698037738467287112050734788341153129801421185398482617638810406175272863767596206570264549710300474783208186434121891840 : Int) = (407342915114655984344149397823305532125431411444792800027819517150141668504215070660389963403137860600038265249080040978803251993186764205061998087033380661957637 : Int) * 2411217161094059781215145927611386349928862698037738467287112050734788341153129801421185398482617638810406175272863767596206570264549710300474783208186434121891840 * 1 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G015082P05LogY * q11EdgeS005G015082P05LogH0)) - ((2 : Rat) * ((q11EdgeS005G015082P05LogY * q11EdgeS005G015082P05LogP6) / ((1 : Rat) - (q11EdgeS005G015082P05LogY ^ 2))))) + ((q11EdgeS005G015082P05LogK : Rat) * L2.lo)) = N3.frac (407342915114655984344149397823305532125431411444792800027819517150141668504215070660389963403137860600038265249080040978803251993186764205061998087033380661957637) (2411217161094059781215145927611386349928862698037738467287112050734788341153129801421185398482617638810406175272863767596206570264549710300474783208186434121891840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (842244974825718867227687083830853886286329617557507233716515298898076827646304628021450245656802300801581271672344959879731763055544260035 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (43840312019891996022093562320207024544161139964322517587038400922450697111875087298567007245138502523825566823142977592658301277537267460008632421967026074943488 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (2411217161094059781215145927611386349928862698037738467287112050734788341153129801421185398482617638810406175272863767596206570264549710300474783208186434121891840 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((142286032474384489139187325861642076799148069978302824304598116865493218056434661508958272294298015843080711026018724659920632168851342408 : Int) * 43840312019891996022093562320207024544161139964322517587038400922450697111875087298567007245138502523825566823142977592658301277537267460008632421967026074943488 + (954142923847836606421116416967710525839020006305085065634052921129757575369252881290197131545582448579258326831967240820901278921594927551028389981 : Int) * 842244974825718867227687083830853886286329617557507233716515298898076827646304628021450245656802300801581271672344959879731763055544260035) * (2411217161094059781215145927611386349928862698037738467287112050734788341153129801421185398482617638810406175272863767596206570264549710300474783208186434121891840 : Int) = (407342915114760940065772659850011854931297859602635092228513076507361414325539343993680581220079782284508279318423759394754768389677063345743373529063993784855547 : Int) * 842244974825718867227687083830853886286329617557507233716515298898076827646304628021450245656802300801581271672344959879731763055544260035 * 43840312019891996022093562320207024544161139964322517587038400922450697111875087298567007245138502523825566823142977592658301277537267460008632421967026074943488 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G015082P05LogY * q11EdgeS005G015082P05LogH0)) + ((2 : Rat) * ((q11EdgeS005G015082P05LogY * q11EdgeS005G015082P05LogP6) / ((1 : Rat) - (q11EdgeS005G015082P05LogY ^ 2))))) = N3.frac (407342915114760940065772659850011854931297859602635092228513076507361414325539343993680581220079782284508279318423759394754768389677063345743373529063993784855547) (2411217161094059781215145927611386349928862698037738467287112050734788341153129801421185398482617638810406175272863767596206570264549710300474783208186434121891840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (2411217161094059781215145927611386349928862698037738467287112050734788341153129801421185398482617638810406175272863767596206570264549710300474783208186434121891840 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1301871366637 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (2411217161094059781215145927611386349928862698037738467287112050734788341153129801421185398482617638810406175272863767596206570264549710300474783208186434121891840 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((407342915114760940065772659850011854931297859602635092228513076507361414325539343993680581220079782284508279318423759394754768389677063345743373529063993784855547 : Int) * 1301871366637 + (1 : Int) * 2411217161094059781215145927611386349928862698037738467287112050734788341153129801421185398482617638810406175272863767596206570264549710300474783208186434121891840) * (2411217161094059781215145927611386349928862698037738467287112050734788341153129801421185398482617638810406175272863767596206570264549710300474783208186434121891840 : Int) = (407342915116613056352286224437241593023214725055360487991347345163026495538391007257443170420773836168200890862426496621977200558797769913718277146769386330319867 : Int) * 2411217161094059781215145927611386349928862698037738467287112050734788341153129801421185398482617638810406175272863767596206570264549710300474783208186434121891840 * 1301871366637 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G015082P05LogY * q11EdgeS005G015082P05LogH0)) + ((2 : Rat) * ((q11EdgeS005G015082P05LogY * q11EdgeS005G015082P05LogP6) / ((1 : Rat) - (q11EdgeS005G015082P05LogY ^ 2))))) + ((q11EdgeS005G015082P05LogUp - q11EdgeS005G015082P05LogDown) / q11EdgeS005G015082P05LogDown)) = N3.frac (407342915116613056352286224437241593023214725055360487991347345163026495538391007257443170420773836168200890862426496621977200558797769913718277146769386330319867) (2411217161094059781215145927611386349928862698037738467287112050734788341153129801421185398482617638810406175272863767596206570264549710300474783208186434121891840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G015082P05LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (2411217161094059781215145927611386349928862698037738467287112050734788341153129801421185398482617638810406175272863767596206570264549710300474783208186434121891840 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (2411217161094059781215145927611386349928862698037738467287112050734788341153129801421185398482617638810406175272863767596206570264549710300474783208186434121891840 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((407342915116613056352286224437241593023214725055360487991347345163026495538391007257443170420773836168200890862426496621977200558797769913718277146769386330319867 : Int) * 1 + (0 : Int) * 2411217161094059781215145927611386349928862698037738467287112050734788341153129801421185398482617638810406175272863767596206570264549710300474783208186434121891840) * (2411217161094059781215145927611386349928862698037738467287112050734788341153129801421185398482617638810406175272863767596206570264549710300474783208186434121891840 : Int) = (407342915116613056352286224437241593023214725055360487991347345163026495538391007257443170420773836168200890862426496621977200558797769913718277146769386330319867 : Int) * 2411217161094059781215145927611386349928862698037738467287112050734788341153129801421185398482617638810406175272863767596206570264549710300474783208186434121891840 * 1 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G015082P05LogY * q11EdgeS005G015082P05LogH0)) + ((2 : Rat) * ((q11EdgeS005G015082P05LogY * q11EdgeS005G015082P05LogP6) / ((1 : Rat) - (q11EdgeS005G015082P05LogY ^ 2))))) + ((q11EdgeS005G015082P05LogUp - q11EdgeS005G015082P05LogDown) / q11EdgeS005G015082P05LogDown)) + ((q11EdgeS005G015082P05LogK : Rat) * L2.hi)) = N3.frac (407342915116613056352286224437241593023214725055360487991347345163026495538391007257443170420773836168200890862426496621977200558797769913718277146769386330319867) (2411217161094059781215145927611386349928862698037738467287112050734788341153129801421185398482617638810406175272863767596206570264549710300474783208186434121891840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (2411217161094059781215145927611386349928862698037738467287112050734788341153129801421185398482617638810406175272863767596206570264549710300474783208186434121891840 : Nat) := by decide +kernel
  have hInt113 : (185747795299 : Int) * 2411217161094059781215145927611386349928862698037738467287112050734788341153129801421185398482617638810406175272863767596206570264549710300474783208186434121891840 ≤ (407342915114655984344149397823305532125431411444792800027819517150141668504215070660389963403137860600038265249080040978803251993186764205061998087033380661957637 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (407342915114655984344149397823305532125431411444792800027819517150141668504215070660389963403137860600038265249080040978803251993186764205061998087033380661957637 : Int) * 1099511627776 < ((185747795299 : Int)+1) * 2411217161094059781215145927611386349928862698037738467287112050734788341153129801421185398482617638810406175272863767596206570264549710300474783208186434121891840 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G015082P05LogY * q11EdgeS005G015082P05LogH0)) - ((2 : Rat) * ((q11EdgeS005G015082P05LogY * q11EdgeS005G015082P05LogP6) / ((1 : Rat) - (q11EdgeS005G015082P05LogY ^ 2))))) + ((q11EdgeS005G015082P05LogK : Rat) * L2.lo))) = N3.frac (185747795299) 1099511627776 := root129_rdn_cert (185747795299 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (2411217161094059781215145927611386349928862698037738467287112050734788341153129801421185398482617638810406175272863767596206570264549710300474783208186434121891840 : Nat) := by decide +kernel
  have hInt117 : ((185747795301 : Int)-1) * 2411217161094059781215145927611386349928862698037738467287112050734788341153129801421185398482617638810406175272863767596206570264549710300474783208186434121891840 < (407342915116613056352286224437241593023214725055360487991347345163026495538391007257443170420773836168200890862426496621977200558797769913718277146769386330319867 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (407342915116613056352286224437241593023214725055360487991347345163026495538391007257443170420773836168200890862426496621977200558797769913718277146769386330319867 : Int) * 1099511627776 ≤ (185747795301 : Int) * 2411217161094059781215145927611386349928862698037738467287112050734788341153129801421185398482617638810406175272863767596206570264549710300474783208186434121891840 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G015082P05LogY * q11EdgeS005G015082P05LogH0)) + ((2 : Rat) * ((q11EdgeS005G015082P05LogY * q11EdgeS005G015082P05LogP6) / ((1 : Rat) - (q11EdgeS005G015082P05LogY ^ 2))))) + ((q11EdgeS005G015082P05LogUp - q11EdgeS005G015082P05LogDown) / q11EdgeS005G015082P05LogDown)) + ((q11EdgeS005G015082P05LogK : Rat) * L2.hi))) = N3.frac (185747795301) 1099511627776 := root129_rup_cert (185747795301 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G015082P05LogPositive.lo = N3.frac (185747795299) (1099511627776) := by simp only [q11EdgeS005G015082P05LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G015082P05LogPositive.hi = N3.frac (185747795301) (1099511627776) := by simp only [q11EdgeS005G015082P05LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (185747795299 : Int) * 1099511627776 = (185747795299 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G015082P05LogY * q11EdgeS005G015082P05LogH0)) - ((2 : Rat) * ((q11EdgeS005G015082P05LogY * q11EdgeS005G015082P05LogP6) / ((1 : Rat) - (q11EdgeS005G015082P05LogY ^ 2))))) + ((q11EdgeS005G015082P05LogK : Rat) * L2.lo))) = q11EdgeS005G015082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (185747795301 : Int) * 1099511627776 = (185747795301 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G015082P05LogY * q11EdgeS005G015082P05LogH0)) + ((2 : Rat) * ((q11EdgeS005G015082P05LogY * q11EdgeS005G015082P05LogP6) / ((1 : Rat) - (q11EdgeS005G015082P05LogY ^ 2))))) + ((q11EdgeS005G015082P05LogUp - q11EdgeS005G015082P05LogDown) / q11EdgeS005G015082P05LogDown)) + ((q11EdgeS005G015082P05LogK : Rat) * L2.hi))) = q11EdgeS005G015082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G015082P05LogValue : QI := ⟨((185747795299 : Rat) / 1099511627776), ((185747795301 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G015082P05LogValue_exact : logI q11EdgeS005G015082P05LogArgument = q11EdgeS005G015082P05LogValue := by
  refine q11LogI082_exact q11EdgeS005G015082P05LogArgument q11EdgeS005G015082P05LogK q11EdgeS005G015082P05LogPositive q11EdgeS005G015082P05LogValue q11EdgeS005G015082P05LogK_exact q11EdgeS005G015082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G015082P05LogArgument = N3.frac (45152924578127460967156698184371929) (38134463107492046525163136506250000) := by simp only [q11EdgeS005G015082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (38134463107492046525163136506250000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 38134463107492046525163136506250000 < (45152924578127460967156698184371929 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G015082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G015082P05LogPositive.lo = N3.frac (185747795299) (1099511627776) := by simp only [q11EdgeS005G015082P05LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G015082P05LogPositive.hi = N3.frac (185747795301) (1099511627776) := by simp only [q11EdgeS005G015082P05LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G015082P05LogValue.lo = N3.frac (185747795299) (1099511627776) := by simp only [q11EdgeS005G015082P05LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G015082P05LogValue.hi = N3.frac (185747795301) (1099511627776) := by simp only [q11EdgeS005G015082P05LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (185747795299 : Int) * 1099511627776 = (185747795299 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G015082P05LogPositive.lo = q11EdgeS005G015082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (185747795301 : Int) * 1099511627776 = (185747795301 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G015082P05LogPositive.hi = q11EdgeS005G015082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G015082P05AtanMagnitude : Rat := ((2127054781427417 : Rat) / 10979662625000000)
def q11EdgeS005G015082P05AtanReduced : Rat := ((2127054781427417 : Rat) / 10979662625000000)
def q11EdgeS005G015082P05AtanRatio : Rat := ((-2471443499290332 : Rat) / 46045705281427417)
def q11EdgeS005G015082P05AtanDown : Rat := ((-29507430153 : Rat) / 549755813888)
def q11EdgeS005G015082P05AtanUp : Rat := ((-59014860305 : Rat) / 1099511627776)
def q11EdgeS005G015082P05AtanIndex : Nat := 1
theorem q11EdgeS005G015082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G015082P05AtanArgument = q11EdgeS005G015082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS005G015082P05AtanArgument = N3.frac (-2127054781427417) (10979662625000000) := by simp only [q11EdgeS005G015082P05AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (10979662625000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-2127054781427417 : Int) * 1 < (0 : Int) * 10979662625000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G015082P05AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G015082P05AtanArgument) = N3.frac (2127054781427417) (10979662625000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-2127054781427417) (10979662625000000))
  have hBridge8 : q11EdgeS005G015082P05AtanMagnitude = N3.frac (2127054781427417) (10979662625000000) := by simp only [q11EdgeS005G015082P05AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (10979662625000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (10979662625000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (2127054781427417 : Int) * 10979662625000000 = (2127054781427417 : Int) * 10979662625000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G015082P05AtanArgument) = q11EdgeS005G015082P05AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G015082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS005G015082P05AtanMagnitude = q11EdgeS005G015082P05AtanReduced := by
  have hBridge1 : q11EdgeS005G015082P05AtanMagnitude = N3.frac (2127054781427417) (10979662625000000) := by simp only [q11EdgeS005G015082P05AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (10979662625000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (2127054781427417 : Int) * 1 ≤ (1 : Int) * 10979662625000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G015082P05AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G015082P05AtanReduced = N3.frac (2127054781427417) (10979662625000000) := by simp only [q11EdgeS005G015082P05AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (10979662625000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (10979662625000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2127054781427417 : Int) * 10979662625000000 = (2127054781427417 : Int) * 10979662625000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G015082P05AtanMagnitude = q11EdgeS005G015082P05AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G015082P05AtanIndex_exact : atIdx q11EdgeS005G015082P05AtanReduced = q11EdgeS005G015082P05AtanIndex := by
  have hBridge1 : q11EdgeS005G015082P05AtanReduced = N3.frac (2127054781427417) (10979662625000000) := by simp only [q11EdgeS005G015082P05AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (10979662625000000 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 10979662625000000 ≤ (2127054781427417 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G015082P05AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (10979662625000000 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (2127054781427417 : Int) * 8 < (3 : Int) * 10979662625000000 := by decide +kernel
  have hBridge25 : q11EdgeS005G015082P05AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G015082P05AtanIndex]
theorem q11EdgeS005G015082P05AtanRatio_exact : (q11EdgeS005G015082P05AtanReduced - (q11EdgeS005G015082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS005G015082P05AtanReduced * ((q11EdgeS005G015082P05AtanIndex : Rat) / 4)) = q11EdgeS005G015082P05AtanRatio := by
  have hBridge1 : q11EdgeS005G015082P05AtanReduced = N3.frac (2127054781427417) (10979662625000000) := by simp only [q11EdgeS005G015082P05AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G015082P05AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G015082P05AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G015082P05AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G015082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (10979662625000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (10979662625000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((2127054781427417 : Int) * 4 - (1 : Int) * 10979662625000000) * (10979662625000000 : Int) = (-617860874822583 : Int) * 10979662625000000 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G015082P05AtanReduced - ((q11EdgeS005G015082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (-617860874822583) (10979662625000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (10979662625000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (43918650500000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2127054781427417 : Int) * (1 : Int) * (43918650500000000 : Int) = (2127054781427417 : Int) * 10979662625000000 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G015082P05AtanReduced * ((q11EdgeS005G015082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (2127054781427417) (43918650500000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (43918650500000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (43918650500000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 43918650500000000 + (2127054781427417 : Int) * 1) * (43918650500000000 : Int) = (46045705281427417 : Int) * 1 * 43918650500000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G015082P05AtanReduced * ((q11EdgeS005G015082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (46045705281427417) (43918650500000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (10979662625000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (43918650500000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (46045705281427417 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (46045705281427417 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-617860874822583 : Int) * 43918650500000000 * (46045705281427417 : Int) = (-2471443499290332 : Int) * 10979662625000000 * (46045705281427417 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G015082P05AtanReduced - ((q11EdgeS005G015082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G015082P05AtanReduced * ((q11EdgeS005G015082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-2471443499290332) (46045705281427417) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G015082P05AtanRatio = N3.frac (-2471443499290332) (46045705281427417) := by simp only [q11EdgeS005G015082P05AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (46045705281427417 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (46045705281427417 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-2471443499290332 : Int) * 46045705281427417 = (-2471443499290332 : Int) * 46045705281427417 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G015082P05AtanReduced - ((q11EdgeS005G015082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G015082P05AtanReduced * ((q11EdgeS005G015082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G015082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G015082P05AtanDown_exact : rdn q11EdgeS005G015082P05AtanRatio = q11EdgeS005G015082P05AtanDown := by
  have hBridge1 : q11EdgeS005G015082P05AtanRatio = N3.frac (-2471443499290332) (46045705281427417) := by simp only [q11EdgeS005G015082P05AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (46045705281427417 : Nat) := by decide +kernel
  have hInt3 : (-59014860306 : Int) * 46045705281427417 ≤ (-2471443499290332 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-2471443499290332 : Int) * 1099511627776 < ((-59014860306 : Int)+1) * 46045705281427417 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G015082P05AtanRatio) = N3.frac (-59014860306) 1099511627776 := root129_rdn_cert (-59014860306 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G015082P05AtanDown = N3.frac (-29507430153) (549755813888) := by simp only [q11EdgeS005G015082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-59014860306 : Int) * 549755813888 = (-29507430153 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G015082P05AtanRatio) = q11EdgeS005G015082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G015082P05AtanUp_exact : rup q11EdgeS005G015082P05AtanRatio = q11EdgeS005G015082P05AtanUp := by
  have hBridge1 : q11EdgeS005G015082P05AtanRatio = N3.frac (-2471443499290332) (46045705281427417) := by simp only [q11EdgeS005G015082P05AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (46045705281427417 : Nat) := by decide +kernel
  have hInt3 : ((-59014860305 : Int)-1) * 46045705281427417 < (-2471443499290332 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-2471443499290332 : Int) * 1099511627776 ≤ (-59014860305 : Int) * 46045705281427417 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G015082P05AtanRatio) = N3.frac (-59014860305) 1099511627776 := root129_rup_cert (-59014860305 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G015082P05AtanUp = N3.frac (-59014860305) (1099511627776) := by simp only [q11EdgeS005G015082P05AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-59014860305 : Int) * 1099511627776 = (-59014860305 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G015082P05AtanRatio) = q11EdgeS005G015082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G015082P05AtanH0 : Rat := ((969934729697390947823688966968946854254873480338869978608330535584979235919890959070004578323765985614771218399884859693 : Rat) / (385 * 2 ^ 390))
def q11EdgeS005G015082P05AtanH1 : Rat := ((3206783087411628520230836118289358552082386562534191889537755198162109693643167315392266986881449 : Rat) / (1155 * 2 ^ 312))
def q11EdgeS005G015082P05AtanH2 : Rat := ((2121373391036434899048737396434805833208951391718905008567592253450977293 : Rat) / (385 * 2 ^ 234))
def q11EdgeS005G015082P05AtanH3 : Rat := ((1002536292766445499846921252843741716138324809575 : Rat) / (77 * 2 ^ 156))
def q11EdgeS005G015082P05AtanH4 : Rat := ((3316709808032122668011303 : Rat) / (99 * 2 ^ 78))
def q11EdgeS005G015082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G015082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G015082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G015082P05AtanP1 : Rat := ((870688434234173603409 : Rat) / (1 * 2 ^ 78))
def q11EdgeS005G015082P05AtanP2 : Rat := ((758098349509156852127475819545555616421281 : Rat) / (1 * 2 ^ 156))
def q11EdgeS005G015082P05AtanP3 : Rat := ((660067464929639070482216256197060791800248029692343584761746929 : Rat) / (1 * 2 ^ 234))
def q11EdgeS005G015082P05AtanP4 : Rat := ((574713107528507739218993812738175564181421250194906938859160219617081887105669680961 : Rat) / (1 * 2 ^ 312))
def q11EdgeS005G015082P05AtanP5 : Rat := ((500396055727852653133800849354147186498362497147360682940123059625560304109200202710173107818716771996049 : Rat) / (1 * 2 ^ 390))
def q11EdgeS005G015082P05AtanP6 : Rat := ((435689058258640304241256284022175446327210603246045639097211196950567497015814908184084460413226146418852136429965455840931041 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS005G015082P05AtanH6_exact : hsum (-q11EdgeS005G015082P05AtanDown ^ 2) 6 0 = q11EdgeS005G015082P05AtanH6 := by
  have hBridge1 : q11EdgeS005G015082P05AtanDown = N3.frac (-29507430153) (549755813888) := by simp only [q11EdgeS005G015082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-29507430153 : Int) * (-29507430153 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (870688434234173603409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G015082P05AtanDown * q11EdgeS005G015082P05AtanDown) = N3.frac (870688434234173603409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082P05AtanDown ^ 2) = (q11EdgeS005G015082P05AtanDown * q11EdgeS005G015082P05AtanDown) := pow_two q11EdgeS005G015082P05AtanDown
  have hBridge8 : (q11EdgeS005G015082P05AtanDown ^ 2) = N3.frac (870688434234173603409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G015082P05AtanDown ^ 2)) = N3.frac (-870688434234173603409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (870688434234173603409) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G015082P05AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G015082P05AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G015082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G015082P05AtanH5_exact : hsum (-q11EdgeS005G015082P05AtanDown ^ 2) 5 1 = q11EdgeS005G015082P05AtanH5 := by
  have hBridge1 : q11EdgeS005G015082P05AtanDown = N3.frac (-29507430153) (549755813888) := by simp only [q11EdgeS005G015082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-29507430153 : Int) * (-29507430153 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (870688434234173603409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G015082P05AtanDown * q11EdgeS005G015082P05AtanDown) = N3.frac (870688434234173603409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082P05AtanDown ^ 2) = (q11EdgeS005G015082P05AtanDown * q11EdgeS005G015082P05AtanDown) := pow_two q11EdgeS005G015082P05AtanDown
  have hBridge8 : (q11EdgeS005G015082P05AtanDown ^ 2) = N3.frac (870688434234173603409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G015082P05AtanDown ^ 2)) = N3.frac (-870688434234173603409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (870688434234173603409) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G015082P05AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G015082P05AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G015082P05AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G015082P05AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-870688434234173603409 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G015082P05AtanDown ^ 2)) * q11EdgeS005G015082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G015082P05AtanDown ^ 2)) * q11EdgeS005G015082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G015082P05AtanDown ^ 2)) * q11EdgeS005G015082P05AtanH6)) = q11EdgeS005G015082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G015082P05AtanDown ^ 2) 5 0 q11EdgeS005G015082P05AtanH6 q11EdgeS005G015082P05AtanH5 q11EdgeS005G015082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_d6dda80622003fdd : q11EdgeS005G015082P05AtanH4 = N3.frac (3316709808032122668011303) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G015082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082P05AtanH4_exact : hsum (-q11EdgeS005G015082P05AtanDown ^ 2) 4 2 = q11EdgeS005G015082P05AtanH4 := by
  have hBridge1 : q11EdgeS005G015082P05AtanDown = N3.frac (-29507430153) (549755813888) := by simp only [q11EdgeS005G015082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-29507430153 : Int) * (-29507430153 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (870688434234173603409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G015082P05AtanDown * q11EdgeS005G015082P05AtanDown) = N3.frac (870688434234173603409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082P05AtanDown ^ 2) = (q11EdgeS005G015082P05AtanDown * q11EdgeS005G015082P05AtanDown) := pow_two q11EdgeS005G015082P05AtanDown
  have hBridge8 : (q11EdgeS005G015082P05AtanDown ^ 2) = N3.frac (870688434234173603409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G015082P05AtanDown ^ 2)) = N3.frac (-870688434234173603409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (870688434234173603409) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G015082P05AtanH4 = N3.frac (3316709808032122668011303) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_d6dda80622003fdd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G015082P05AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G015082P05AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-870688434234173603409 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-870688434234173603409 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G015082P05AtanDown ^ 2)) * q11EdgeS005G015082P05AtanH5) = N3.frac (-870688434234173603409) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-870688434234173603409 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3316709808032122668011303 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G015082P05AtanDown ^ 2)) * q11EdgeS005G015082P05AtanH5)) = N3.frac (3316709808032122668011303) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3316709808032122668011303 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3316709808032122668011303 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G015082P05AtanDown ^ 2)) * q11EdgeS005G015082P05AtanH5)) = q11EdgeS005G015082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G015082P05AtanDown ^ 2) 4 1 q11EdgeS005G015082P05AtanH5 q11EdgeS005G015082P05AtanH4 q11EdgeS005G015082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_7694a34aa8ddca93 : q11EdgeS005G015082P05AtanH3 = N3.frac (1002536292766445499846921252843741716138324809575) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G015082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082P05AtanH3_exact : hsum (-q11EdgeS005G015082P05AtanDown ^ 2) 3 3 = q11EdgeS005G015082P05AtanH3 := by
  have hBridge1 : q11EdgeS005G015082P05AtanDown = N3.frac (-29507430153) (549755813888) := by simp only [q11EdgeS005G015082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-29507430153 : Int) * (-29507430153 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (870688434234173603409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G015082P05AtanDown * q11EdgeS005G015082P05AtanDown) = N3.frac (870688434234173603409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082P05AtanDown ^ 2) = (q11EdgeS005G015082P05AtanDown * q11EdgeS005G015082P05AtanDown) := pow_two q11EdgeS005G015082P05AtanDown
  have hBridge8 : (q11EdgeS005G015082P05AtanDown ^ 2) = N3.frac (870688434234173603409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G015082P05AtanDown ^ 2)) = N3.frac (-870688434234173603409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (870688434234173603409) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G015082P05AtanH3 = N3.frac (1002536292766445499846921252843741716138324809575) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_7694a34aa8ddca93
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G015082P05AtanH4 = N3.frac (3316709808032122668011303) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_d6dda80622003fdd
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-870688434234173603409 : Int) * (3316709808032122668011303 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-320868985507179488301724235528979982161259103 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G015082P05AtanDown ^ 2)) * q11EdgeS005G015082P05AtanH4) = N3.frac (-320868985507179488301724235528979982161259103) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-320868985507179488301724235528979982161259103 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (1002536292766445499846921252843741716138324809575 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G015082P05AtanDown ^ 2)) * q11EdgeS005G015082P05AtanH4)) = N3.frac (1002536292766445499846921252843741716138324809575) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (1002536292766445499846921252843741716138324809575 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (1002536292766445499846921252843741716138324809575 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G015082P05AtanDown ^ 2)) * q11EdgeS005G015082P05AtanH4)) = q11EdgeS005G015082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G015082P05AtanDown ^ 2) 3 2 q11EdgeS005G015082P05AtanH4 q11EdgeS005G015082P05AtanH3 q11EdgeS005G015082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_c732c0e03cbf78e1 : q11EdgeS005G015082P05AtanH2 = N3.frac (2121373391036434899048737396434805833208951391718905008567592253450977293) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G015082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082P05AtanH2_exact : hsum (-q11EdgeS005G015082P05AtanDown ^ 2) 2 4 = q11EdgeS005G015082P05AtanH2 := by
  have hBridge1 : q11EdgeS005G015082P05AtanDown = N3.frac (-29507430153) (549755813888) := by simp only [q11EdgeS005G015082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-29507430153 : Int) * (-29507430153 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (870688434234173603409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G015082P05AtanDown * q11EdgeS005G015082P05AtanDown) = N3.frac (870688434234173603409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082P05AtanDown ^ 2) = (q11EdgeS005G015082P05AtanDown * q11EdgeS005G015082P05AtanDown) := pow_two q11EdgeS005G015082P05AtanDown
  have hBridge8 : (q11EdgeS005G015082P05AtanDown ^ 2) = N3.frac (870688434234173603409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G015082P05AtanDown ^ 2)) = N3.frac (-870688434234173603409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (870688434234173603409) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G015082P05AtanH2 = N3.frac (2121373391036434899048737396434805833208951391718905008567592253450977293) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_c732c0e03cbf78e1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G015082P05AtanH3 = N3.frac (1002536292766445499846921252843741716138324809575) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_7694a34aa8ddca93
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-870688434234173603409 : Int) * (1002536292766445499846921252843741716138324809575 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-872896755011749496233481829303601229198034341914810084493041495841175 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G015082P05AtanDown ^ 2)) * q11EdgeS005G015082P05AtanH3) = N3.frac (-872896755011749496233481829303601229198034341914810084493041495841175) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-872896755011749496233481829303601229198034341914810084493041495841175 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2121373391036434899048737396434805833208951391718905008567592253450977293 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G015082P05AtanDown ^ 2)) * q11EdgeS005G015082P05AtanH3)) = N3.frac (2121373391036434899048737396434805833208951391718905008567592253450977293) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2121373391036434899048737396434805833208951391718905008567592253450977293 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2121373391036434899048737396434805833208951391718905008567592253450977293 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G015082P05AtanDown ^ 2)) * q11EdgeS005G015082P05AtanH3)) = q11EdgeS005G015082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G015082P05AtanDown ^ 2) 2 3 q11EdgeS005G015082P05AtanH3 q11EdgeS005G015082P05AtanH2 q11EdgeS005G015082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_67db97f669fb5566 : q11EdgeS005G015082P05AtanH1 = N3.frac (3206783087411628520230836118289358552082386562534191889537755198162109693643167315392266986881449) (((1155 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G015082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082P05AtanH1_exact : hsum (-q11EdgeS005G015082P05AtanDown ^ 2) 1 5 = q11EdgeS005G015082P05AtanH1 := by
  have hBridge1 : q11EdgeS005G015082P05AtanDown = N3.frac (-29507430153) (549755813888) := by simp only [q11EdgeS005G015082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-29507430153 : Int) * (-29507430153 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (870688434234173603409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G015082P05AtanDown * q11EdgeS005G015082P05AtanDown) = N3.frac (870688434234173603409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082P05AtanDown ^ 2) = (q11EdgeS005G015082P05AtanDown * q11EdgeS005G015082P05AtanDown) := pow_two q11EdgeS005G015082P05AtanDown
  have hBridge8 : (q11EdgeS005G015082P05AtanDown ^ 2) = N3.frac (870688434234173603409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G015082P05AtanDown ^ 2)) = N3.frac (-870688434234173603409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (870688434234173603409) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G015082P05AtanH1 = N3.frac (3206783087411628520230836118289358552082386562534191889537755198162109693643167315392266986881449) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_67db97f669fb5566
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G015082P05AtanH2 = N3.frac (2121373391036434899048737396434805833208951391718905008567592253450977293) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_c732c0e03cbf78e1
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-870688434234173603409 : Int) * (2121373391036434899048737396434805833208951391718905008567592253450977293 : Int) * (((385 * 2 ^ 312 : Nat) : Int) : Int) = (-1847055276267552790350664834898144256445678513747646755137614950591813610541378930234446391837 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G015082P05AtanDown ^ 2)) * q11EdgeS005G015082P05AtanH2) = N3.frac (-1847055276267552790350664834898144256445678513747646755137614950591813610541378930234446391837) (((385 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 312 : Nat) : Int) + (-1847055276267552790350664834898144256445678513747646755137614950591813610541378930234446391837 : Int) * 3) * (((1155 * 2 ^ 312 : Nat) : Int) : Int) = (3206783087411628520230836118289358552082386562534191889537755198162109693643167315392266986881449 : Int) * 3 * ((385 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G015082P05AtanDown ^ 2)) * q11EdgeS005G015082P05AtanH2)) = N3.frac (3206783087411628520230836118289358552082386562534191889537755198162109693643167315392266986881449) (((1155 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (3206783087411628520230836118289358552082386562534191889537755198162109693643167315392266986881449 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) = (3206783087411628520230836118289358552082386562534191889537755198162109693643167315392266986881449 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G015082P05AtanDown ^ 2)) * q11EdgeS005G015082P05AtanH2)) = q11EdgeS005G015082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G015082P05AtanDown ^ 2) 1 4 q11EdgeS005G015082P05AtanH2 q11EdgeS005G015082P05AtanH1 q11EdgeS005G015082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_7c5274040946d9aa : q11EdgeS005G015082P05AtanH0 = N3.frac (969934729697390947823688966968946854254873480338869978608330535584979235919890959070004578323765985614771218399884859693) (((385 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G015082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082P05AtanH0_exact : hsum (-q11EdgeS005G015082P05AtanDown ^ 2) 0 6 = q11EdgeS005G015082P05AtanH0 := by
  have hBridge1 : q11EdgeS005G015082P05AtanDown = N3.frac (-29507430153) (549755813888) := by simp only [q11EdgeS005G015082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-29507430153 : Int) * (-29507430153 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (870688434234173603409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G015082P05AtanDown * q11EdgeS005G015082P05AtanDown) = N3.frac (870688434234173603409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082P05AtanDown ^ 2) = (q11EdgeS005G015082P05AtanDown * q11EdgeS005G015082P05AtanDown) := pow_two q11EdgeS005G015082P05AtanDown
  have hBridge8 : (q11EdgeS005G015082P05AtanDown ^ 2) = N3.frac (870688434234173603409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G015082P05AtanDown ^ 2)) = N3.frac (-870688434234173603409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (870688434234173603409) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G015082P05AtanH0 = N3.frac (969934729697390947823688966968946854254873480338869978608330535584979235919890959070004578323765985614771218399884859693) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_7c5274040946d9aa
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G015082P05AtanH1 = N3.frac (3206783087411628520230836118289358552082386562534191889537755198162109693643167315392266986881449) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_67db97f669fb5566
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-870688434234173603409 : Int) * (3206783087411628520230836118289358552082386562534191889537755198162109693643167315392266986881449 : Int) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (-930702981769019966866581098591789902291295285398627289915413895635348529800310395242942196598335774704095281275086547 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G015082P05AtanDown ^ 2)) * q11EdgeS005G015082P05AtanH1) = N3.frac (-930702981769019966866581098591789902291295285398627289915413895635348529800310395242942196598335774704095281275086547) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 390 : Nat) : Int) + (-930702981769019966866581098591789902291295285398627289915413895635348529800310395242942196598335774704095281275086547 : Int) * 1) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (969934729697390947823688966968946854254873480338869978608330535584979235919890959070004578323765985614771218399884859693 : Int) * 1 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G015082P05AtanDown ^ 2)) * q11EdgeS005G015082P05AtanH1)) = N3.frac (969934729697390947823688966968946854254873480338869978608330535584979235919890959070004578323765985614771218399884859693) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (969934729697390947823688966968946854254873480338869978608330535584979235919890959070004578323765985614771218399884859693 : Int) * ((385 * 2 ^ 390 : Nat) : Int) = (969934729697390947823688966968946854254873480338869978608330535584979235919890959070004578323765985614771218399884859693 : Int) * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G015082P05AtanDown ^ 2)) * q11EdgeS005G015082P05AtanH1)) = q11EdgeS005G015082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G015082P05AtanDown ^ 2) 0 5 q11EdgeS005G015082P05AtanH1 q11EdgeS005G015082P05AtanH0 q11EdgeS005G015082P05AtanH1_exact hBridge33
theorem q11EdgeS005G015082P05AtanP0_exact : (q11EdgeS005G015082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G015082P05AtanP0 := by
  have hBridge1 : q11EdgeS005G015082P05AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G015082P05AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G015082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_ca8f96487d624473 : q11EdgeS005G015082P05AtanP1 = N3.frac (870688434234173603409) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G015082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082P05AtanP1_exact : (q11EdgeS005G015082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G015082P05AtanP1 := by
  have hBridge1 : q11EdgeS005G015082P05AtanP1 = N3.frac (870688434234173603409) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_ca8f96487d624473
  have hBridge2 : q11EdgeS005G015082P05AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G015082P05AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G015082P05AtanDown = N3.frac (-29507430153) (549755813888) := by simp only [q11EdgeS005G015082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-29507430153 : Int) * (-29507430153 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (870688434234173603409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G015082P05AtanDown * q11EdgeS005G015082P05AtanDown) = N3.frac (870688434234173603409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G015082P05AtanDown ^ 2) = (q11EdgeS005G015082P05AtanDown * q11EdgeS005G015082P05AtanDown) := pow_two q11EdgeS005G015082P05AtanDown
  have hBridge10 : (q11EdgeS005G015082P05AtanDown ^ 2) = N3.frac (870688434234173603409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (870688434234173603409 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (870688434234173603409 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G015082P05AtanP0 * (q11EdgeS005G015082P05AtanDown ^ 2)) = N3.frac (870688434234173603409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (870688434234173603409 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (870688434234173603409 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G015082P05AtanP0 * (q11EdgeS005G015082P05AtanDown ^ 2)) = q11EdgeS005G015082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G015082P05AtanDown ^ 2) 0 q11EdgeS005G015082P05AtanP0 q11EdgeS005G015082P05AtanP1 q11EdgeS005G015082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_9863af6864ad750d : q11EdgeS005G015082P05AtanP2 = N3.frac (758098349509156852127475819545555616421281) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G015082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082P05AtanP2_exact : (q11EdgeS005G015082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G015082P05AtanP2 := by
  have hBridge1 : q11EdgeS005G015082P05AtanP2 = N3.frac (758098349509156852127475819545555616421281) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_9863af6864ad750d
  have hBridge2 : q11EdgeS005G015082P05AtanP1 = N3.frac (870688434234173603409) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_ca8f96487d624473
  have hBridge3 : q11EdgeS005G015082P05AtanDown = N3.frac (-29507430153) (549755813888) := by simp only [q11EdgeS005G015082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-29507430153 : Int) * (-29507430153 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (870688434234173603409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G015082P05AtanDown * q11EdgeS005G015082P05AtanDown) = N3.frac (870688434234173603409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G015082P05AtanDown ^ 2) = (q11EdgeS005G015082P05AtanDown * q11EdgeS005G015082P05AtanDown) := pow_two q11EdgeS005G015082P05AtanDown
  have hBridge10 : (q11EdgeS005G015082P05AtanDown ^ 2) = N3.frac (870688434234173603409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (870688434234173603409 : Int) * (870688434234173603409 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (758098349509156852127475819545555616421281 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G015082P05AtanP1 * (q11EdgeS005G015082P05AtanDown ^ 2)) = N3.frac (758098349509156852127475819545555616421281) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (758098349509156852127475819545555616421281 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (758098349509156852127475819545555616421281 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G015082P05AtanP1 * (q11EdgeS005G015082P05AtanDown ^ 2)) = q11EdgeS005G015082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G015082P05AtanDown ^ 2) 1 q11EdgeS005G015082P05AtanP1 q11EdgeS005G015082P05AtanP2 q11EdgeS005G015082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_0aada8dcb6f50dd6 : q11EdgeS005G015082P05AtanP3 = N3.frac (660067464929639070482216256197060791800248029692343584761746929) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G015082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082P05AtanP3_exact : (q11EdgeS005G015082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G015082P05AtanP3 := by
  have hBridge1 : q11EdgeS005G015082P05AtanP3 = N3.frac (660067464929639070482216256197060791800248029692343584761746929) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_0aada8dcb6f50dd6
  have hBridge2 : q11EdgeS005G015082P05AtanP2 = N3.frac (758098349509156852127475819545555616421281) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_9863af6864ad750d
  have hBridge3 : q11EdgeS005G015082P05AtanDown = N3.frac (-29507430153) (549755813888) := by simp only [q11EdgeS005G015082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-29507430153 : Int) * (-29507430153 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (870688434234173603409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G015082P05AtanDown * q11EdgeS005G015082P05AtanDown) = N3.frac (870688434234173603409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G015082P05AtanDown ^ 2) = (q11EdgeS005G015082P05AtanDown * q11EdgeS005G015082P05AtanDown) := pow_two q11EdgeS005G015082P05AtanDown
  have hBridge10 : (q11EdgeS005G015082P05AtanDown ^ 2) = N3.frac (870688434234173603409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (758098349509156852127475819545555616421281 : Int) * (870688434234173603409 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (660067464929639070482216256197060791800248029692343584761746929 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G015082P05AtanP2 * (q11EdgeS005G015082P05AtanDown ^ 2)) = N3.frac (660067464929639070482216256197060791800248029692343584761746929) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (660067464929639070482216256197060791800248029692343584761746929 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (660067464929639070482216256197060791800248029692343584761746929 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G015082P05AtanP2 * (q11EdgeS005G015082P05AtanDown ^ 2)) = q11EdgeS005G015082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G015082P05AtanDown ^ 2) 2 q11EdgeS005G015082P05AtanP2 q11EdgeS005G015082P05AtanP3 q11EdgeS005G015082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_1704d899871d20c8 : q11EdgeS005G015082P05AtanP4 = N3.frac (574713107528507739218993812738175564181421250194906938859160219617081887105669680961) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G015082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082P05AtanP4_exact : (q11EdgeS005G015082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G015082P05AtanP4 := by
  have hBridge1 : q11EdgeS005G015082P05AtanP4 = N3.frac (574713107528507739218993812738175564181421250194906938859160219617081887105669680961) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_1704d899871d20c8
  have hBridge2 : q11EdgeS005G015082P05AtanP3 = N3.frac (660067464929639070482216256197060791800248029692343584761746929) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_0aada8dcb6f50dd6
  have hBridge3 : q11EdgeS005G015082P05AtanDown = N3.frac (-29507430153) (549755813888) := by simp only [q11EdgeS005G015082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-29507430153 : Int) * (-29507430153 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (870688434234173603409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G015082P05AtanDown * q11EdgeS005G015082P05AtanDown) = N3.frac (870688434234173603409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G015082P05AtanDown ^ 2) = (q11EdgeS005G015082P05AtanDown * q11EdgeS005G015082P05AtanDown) := pow_two q11EdgeS005G015082P05AtanDown
  have hBridge10 : (q11EdgeS005G015082P05AtanDown ^ 2) = N3.frac (870688434234173603409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (660067464929639070482216256197060791800248029692343584761746929 : Int) * (870688434234173603409 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (574713107528507739218993812738175564181421250194906938859160219617081887105669680961 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G015082P05AtanP3 * (q11EdgeS005G015082P05AtanDown ^ 2)) = N3.frac (574713107528507739218993812738175564181421250194906938859160219617081887105669680961) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (574713107528507739218993812738175564181421250194906938859160219617081887105669680961 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (574713107528507739218993812738175564181421250194906938859160219617081887105669680961 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G015082P05AtanP3 * (q11EdgeS005G015082P05AtanDown ^ 2)) = q11EdgeS005G015082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G015082P05AtanDown ^ 2) 3 q11EdgeS005G015082P05AtanP3 q11EdgeS005G015082P05AtanP4 q11EdgeS005G015082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_ab40acc34f400a3d : q11EdgeS005G015082P05AtanP5 = N3.frac (500396055727852653133800849354147186498362497147360682940123059625560304109200202710173107818716771996049) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G015082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082P05AtanP5_exact : (q11EdgeS005G015082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G015082P05AtanP5 := by
  have hBridge1 : q11EdgeS005G015082P05AtanP5 = N3.frac (500396055727852653133800849354147186498362497147360682940123059625560304109200202710173107818716771996049) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_ab40acc34f400a3d
  have hBridge2 : q11EdgeS005G015082P05AtanP4 = N3.frac (574713107528507739218993812738175564181421250194906938859160219617081887105669680961) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_1704d899871d20c8
  have hBridge3 : q11EdgeS005G015082P05AtanDown = N3.frac (-29507430153) (549755813888) := by simp only [q11EdgeS005G015082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-29507430153 : Int) * (-29507430153 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (870688434234173603409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G015082P05AtanDown * q11EdgeS005G015082P05AtanDown) = N3.frac (870688434234173603409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G015082P05AtanDown ^ 2) = (q11EdgeS005G015082P05AtanDown * q11EdgeS005G015082P05AtanDown) := pow_two q11EdgeS005G015082P05AtanDown
  have hBridge10 : (q11EdgeS005G015082P05AtanDown ^ 2) = N3.frac (870688434234173603409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (574713107528507739218993812738175564181421250194906938859160219617081887105669680961 : Int) * (870688434234173603409 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (500396055727852653133800849354147186498362497147360682940123059625560304109200202710173107818716771996049 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G015082P05AtanP4 * (q11EdgeS005G015082P05AtanDown ^ 2)) = N3.frac (500396055727852653133800849354147186498362497147360682940123059625560304109200202710173107818716771996049) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (500396055727852653133800849354147186498362497147360682940123059625560304109200202710173107818716771996049 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (500396055727852653133800849354147186498362497147360682940123059625560304109200202710173107818716771996049 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G015082P05AtanP4 * (q11EdgeS005G015082P05AtanDown ^ 2)) = q11EdgeS005G015082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G015082P05AtanDown ^ 2) 4 q11EdgeS005G015082P05AtanP4 q11EdgeS005G015082P05AtanP5 q11EdgeS005G015082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_46638910861e661b : q11EdgeS005G015082P05AtanP6 = N3.frac (435689058258640304241256284022175446327210603246045639097211196950567497015814908184084460413226146418852136429965455840931041) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G015082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082P05AtanP6_exact : (q11EdgeS005G015082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G015082P05AtanP6 := by
  have hBridge1 : q11EdgeS005G015082P05AtanP6 = N3.frac (435689058258640304241256284022175446327210603246045639097211196950567497015814908184084460413226146418852136429965455840931041) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_46638910861e661b
  have hBridge2 : q11EdgeS005G015082P05AtanP5 = N3.frac (500396055727852653133800849354147186498362497147360682940123059625560304109200202710173107818716771996049) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_ab40acc34f400a3d
  have hBridge3 : q11EdgeS005G015082P05AtanDown = N3.frac (-29507430153) (549755813888) := by simp only [q11EdgeS005G015082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-29507430153 : Int) * (-29507430153 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (870688434234173603409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G015082P05AtanDown * q11EdgeS005G015082P05AtanDown) = N3.frac (870688434234173603409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G015082P05AtanDown ^ 2) = (q11EdgeS005G015082P05AtanDown * q11EdgeS005G015082P05AtanDown) := pow_two q11EdgeS005G015082P05AtanDown
  have hBridge10 : (q11EdgeS005G015082P05AtanDown ^ 2) = N3.frac (870688434234173603409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (500396055727852653133800849354147186498362497147360682940123059625560304109200202710173107818716771996049 : Int) * (870688434234173603409 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (435689058258640304241256284022175446327210603246045639097211196950567497015814908184084460413226146418852136429965455840931041 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G015082P05AtanP5 * (q11EdgeS005G015082P05AtanDown ^ 2)) = N3.frac (435689058258640304241256284022175446327210603246045639097211196950567497015814908184084460413226146418852136429965455840931041) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (435689058258640304241256284022175446327210603246045639097211196950567497015814908184084460413226146418852136429965455840931041 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (435689058258640304241256284022175446327210603246045639097211196950567497015814908184084460413226146418852136429965455840931041 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G015082P05AtanP5 * (q11EdgeS005G015082P05AtanDown ^ 2)) = q11EdgeS005G015082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G015082P05AtanDown ^ 2) 5 q11EdgeS005G015082P05AtanP5 q11EdgeS005G015082P05AtanP6 q11EdgeS005G015082P05AtanP5_exact hBridge19
def q11EdgeS005G015082P05AtanSeries : QI := ⟨((-112449340300465330659305715028943849646207782198234725619953514053942801917420434417023962337810669542826587774832879535350852513431952828127142458358233193 : Rat) / (5005 * 2 ^ 507)), ((-112449340298558051290613191481309097288709516108454828080724001710103735724384463513070845332064693558730699265275665332731199004175388186697234025178728343 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS005G015082P05AtanShifted : QI := ⟨((38269694314573203111158339310905092552048770641408807914232424717098334348740182299347877507664314281847598943736973677240461855832154829246474913639200347638916304055783 : Rat) / (477313995361328125 * 2 ^ 507)), ((38269694314755095446371681354373560361030548384226797624180168272605338537898156777885182511441184761219311133740611818976868334704027236130916129120635826460801296257561 : Rat) / (477313995361328125 * 2 ^ 507))⟩
def q11EdgeS005G015082P05AtanPositive : QI := ⟨((38269694314573203111158339310905092552048770641408807914232424717098334348740182299347877507664314281847598943736973677240461855832154829246474913639200347638916304055783 : Rat) / (477313995361328125 * 2 ^ 507)), ((38269694314755095446371681354373560361030548384226797624180168272605338537898156777885182511441184761219311133740611818976868334704027236130916129120635826460801296257561 : Rat) / (477313995361328125 * 2 ^ 507))⟩
def q11EdgeS005G015082P05AtanValue : QI := ⟨((-210398601913 : Rat) / 1099511627776), ((-210398601911 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_8afc9455d637f520 : q11EdgeS005G015082P05AtanSeries.lo = N3.frac (-112449340300465330659305715028943849646207782198234725619953514053942801917420434417023962337810669542826587774832879535350852513431952828127142458358233193) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G015082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5e9ca0c2fea3f25d : q11EdgeS005G015082P05AtanSeries.hi = N3.frac (-112449340298558051290613191481309097288709516108454828080724001710103735724384463513070845332064693558730699265275665332731199004175388186697234025178728343) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G015082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082P05AtanSeries_exact : atser q11EdgeS005G015082P05AtanRatio = q11EdgeS005G015082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G015082P05AtanRatio q11EdgeS005G015082P05AtanDown q11EdgeS005G015082P05AtanUp q11EdgeS005G015082P05AtanH0 q11EdgeS005G015082P05AtanP6 q11EdgeS005G015082P05AtanSeries
    q11EdgeS005G015082P05AtanDown_exact q11EdgeS005G015082P05AtanUp_exact q11EdgeS005G015082P05AtanH0_exact q11EdgeS005G015082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G015082P05AtanDown = N3.frac (-29507430153) (549755813888) := by simp only [q11EdgeS005G015082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G015082P05AtanUp = N3.frac (-59014860305) (1099511627776) := by simp only [q11EdgeS005G015082P05AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G015082P05AtanH0 = N3.frac (969934729697390947823688966968946854254873480338869978608330535584979235919890959070004578323765985614771218399884859693) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_7c5274040946d9aa
  have hBridge7 : q11EdgeS005G015082P05AtanP6 = N3.frac (435689058258640304241256284022175446327210603246045639097211196950567497015814908184084460413226146418852136429965455840931041) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_46638910861e661b
  have hInt8 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-29507430153 : Int) * 1 < (0 : Int) * 549755813888 := by decide +kernel
  have hBridge11 : q11EdgeS005G015082P05AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (-29507430153 : Int) * (969934729697390947823688966968946854254873480338869978608330535584979235919890959070004578323765985614771218399884859693 : Int) * (((385 * 2 ^ 429 : Nat) : Int) : Int) = (-28620281289514698219241969551632923421894750080951224664733917422710855799861491178134341932278742640445064492009310920633402523029 : Int) * 549755813888 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G015082P05AtanDown * q11EdgeS005G015082P05AtanH0) = N3.frac (-28620281289514698219241969551632923421894750080951224664733917422710855799861491178134341932278742640445064492009310920633402523029) (((385 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G015082P05AtanDown) = N3.frac (29507430153) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-29507430153) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (29507430153 : Int) * (435689058258640304241256284022175446327210603246045639097211196950567497015814908184084460413226146418852136429965455840931041 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (12856064454993176586149539461756671885611767258603686769111205371108397011906194339617980281895964032847630498142032464429078570797079273 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G015082P05AtanDown) * q11EdgeS005G015082P05AtanP6) = N3.frac (12856064454993176586149539461756671885611767258603686769111205371108397011906194339617980281895964032847630498142032464429078570797079273) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (12856064454993176586149539461756671885611767258603686769111205371108397011906194339617980281895964032847630498142032464429078570797079273 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (12856064454993176586149539461756671885611767258603686769111205371108397011906194339617980281895964032847630498142032464429078570797079273 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G015082P05AtanDown) * q11EdgeS005G015082P05AtanP6) / (13 : Rat)) = N3.frac (12856064454993176586149539461756671885611767258603686769111205371108397011906194339617980281895964032847630498142032464429078570797079273) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt33 : ((-28620281289514698219241969551632923421894750080951224664733917422710855799861491178134341932278742640445064492009310920633402523029 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (12856064454993176586149539461756671885611767258603686769111205371108397011906194339617980281895964032847630498142032464429078570797079273 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (-112449340300465330659305715028943849646207782198234725619953514053942801917420434417023962337810669542826587774832879535350852513431952828127142458358233193 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G015082P05AtanDown * q11EdgeS005G015082P05AtanH0) - (((-q11EdgeS005G015082P05AtanDown) * q11EdgeS005G015082P05AtanP6) / (13 : Rat))) = N3.frac (-112449340300465330659305715028943849646207782198234725619953514053942801917420434417023962337810669542826587774832879535350852513431952828127142458358233193) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt36 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt38 : ((-28620281289514698219241969551632923421894750080951224664733917422710855799861491178134341932278742640445064492009310920633402523029 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (12856064454993176586149539461756671885611767258603686769111205371108397011906194339617980281895964032847630498142032464429078570797079273 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (-112449340300465320760136084684197878311062396645597373698892724929103989701792298663558263170041028036981770714940574242675368944066955217736642944607192983 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G015082P05AtanDown * q11EdgeS005G015082P05AtanH0) + (((-q11EdgeS005G015082P05AtanDown) * q11EdgeS005G015082P05AtanP6) / (13 : Rat))) = N3.frac (-112449340300465320760136084684197878311062396645597373698892724929103989701792298663558263170041028036981770714940574242675368944066955217736642944607192983) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-59014860305 : Int) * 549755813888 - (-29507430153 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge44 : (q11EdgeS005G015082P05AtanUp - q11EdgeS005G015082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt48 : ((-112449340300465320760136084684197878311062396645597373698892724929103989701792298663558263170041028036981770714940574242675368944066955217736642944607192983 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 507 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (-112449340298558051290613191481309097288709516108454828080724001710103735724384463513070845332064693558730699265275665332731199004175388186697234025178728343 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G015082P05AtanDown * q11EdgeS005G015082P05AtanH0) + (((-q11EdgeS005G015082P05AtanDown) * q11EdgeS005G015082P05AtanP6) / (13 : Rat))) + (q11EdgeS005G015082P05AtanUp - q11EdgeS005G015082P05AtanDown)) = N3.frac (-112449340298558051290613191481309097288709516108454828080724001710103735724384463513070845332064693558730699265275665332731199004175388186697234025178728343) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G015082P05AtanSeries.lo = N3.frac (-112449340300465330659305715028943849646207782198234725619953514053942801917420434417023962337810669542826587774832879535350852513431952828127142458358233193) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8afc9455d637f520
  have hBridge53 : q11EdgeS005G015082P05AtanSeries.hi = N3.frac (-112449340298558051290613191481309097288709516108454828080724001710103735724384463513070845332064693558730699265275665332731199004175388186697234025178728343) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5e9ca0c2fea3f25d
  have hInt54 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt56 : (-112449340300465330659305715028943849646207782198234725619953514053942801917420434417023962337810669542826587774832879535350852513431952828127142458358233193 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (-112449340300465330659305715028943849646207782198234725619953514053942801917420434417023962337810669542826587774832879535350852513431952828127142458358233193 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G015082P05AtanDown * q11EdgeS005G015082P05AtanH0) - (((-q11EdgeS005G015082P05AtanDown) * q11EdgeS005G015082P05AtanP6) / (13 : Rat))) = q11EdgeS005G015082P05AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt60 : (-112449340298558051290613191481309097288709516108454828080724001710103735724384463513070845332064693558730699265275665332731199004175388186697234025178728343 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (-112449340298558051290613191481309097288709516108454828080724001710103735724384463513070845332064693558730699265275665332731199004175388186697234025178728343 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G015082P05AtanDown * q11EdgeS005G015082P05AtanH0) + (((-q11EdgeS005G015082P05AtanDown) * q11EdgeS005G015082P05AtanP6) / (13 : Rat))) + (q11EdgeS005G015082P05AtanUp - q11EdgeS005G015082P05AtanDown)) = q11EdgeS005G015082P05AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_c6176a18887e66cd : q11EdgeS005G015082P05AtanShifted.lo = N3.frac (38269694314573203111158339310905092552048770641408807914232424717098334348740182299347877507664314281847598943736973677240461855832154829246474913639200347638916304055783) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G015082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_97c24586fe2abf38 : q11EdgeS005G015082P05AtanShifted.hi = N3.frac (38269694314755095446371681354373560361030548384226797624180168272605338537898156777885182511441184761219311133740611818976868334704027236130916129120635826460801296257561) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G015082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082P05AtanShifted_exact : atanS q11EdgeS005G015082P05AtanReduced = q11EdgeS005G015082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G015082P05AtanReduced q11EdgeS005G015082P05AtanRatio q11EdgeS005G015082P05AtanIndex q11EdgeS005G015082P05AtanSeries q11EdgeS005G015082P05AtanShifted
    q11EdgeS005G015082P05AtanIndex_exact q11EdgeS005G015082P05AtanRatio_exact q11EdgeS005G015082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G015082P05AtanSeries.lo = N3.frac (-112449340300465330659305715028943849646207782198234725619953514053942801917420434417023962337810669542826587774832879535350852513431952828127142458358233193) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8afc9455d637f520
  have hBridge9 : q11EdgeS005G015082P05AtanSeries.hi = N3.frac (-112449340298558051290613191481309097288709516108454828080724001710103735724384463513070845332064693558730699265275665332731199004175388186697234025178728343) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5e9ca0c2fea3f25d
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (-112449340300465330659305715028943849646207782198234725619953514053942801917420434417023962337810669542826587774832879535350852513431952828127142458358233193 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (38269694314573203111158339310905092552048770641408807914232424717098334348740182299347877507664314281847598943736973677240461855832154829246474913639200347638916304055783 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G015082P05AtanSeries.lo) = N3.frac (38269694314573203111158339310905092552048770641408807914232424717098334348740182299347877507664314281847598943736973677240461855832154829246474913639200347638916304055783) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (-112449340298558051290613191481309097288709516108454828080724001710103735724384463513070845332064693558730699265275665332731199004175388186697234025178728343 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (38269694314755095446371681354373560361030548384226797624180168272605338537898156777885182511441184761219311133740611818976868334704027236130916129120635826460801296257561 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G015082P05AtanSeries.hi) = N3.frac (38269694314755095446371681354373560361030548384226797624180168272605338537898156777885182511441184761219311133740611818976868334704027236130916129120635826460801296257561) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G015082P05AtanShifted.lo = N3.frac (38269694314573203111158339310905092552048770641408807914232424717098334348740182299347877507664314281847598943736973677240461855832154829246474913639200347638916304055783) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c6176a18887e66cd
  have hBridge21 : q11EdgeS005G015082P05AtanShifted.hi = N3.frac (38269694314755095446371681354373560361030548384226797624180168272605338537898156777885182511441184761219311133740611818976868334704027236130916129120635826460801296257561) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_97c24586fe2abf38
  have hInt22 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (38269694314573203111158339310905092552048770641408807914232424717098334348740182299347877507664314281847598943736973677240461855832154829246474913639200347638916304055783 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (38269694314573203111158339310905092552048770641408807914232424717098334348740182299347877507664314281847598943736973677240461855832154829246474913639200347638916304055783 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G015082P05AtanSeries.lo) = q11EdgeS005G015082P05AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (38269694314755095446371681354373560361030548384226797624180168272605338537898156777885182511441184761219311133740611818976868334704027236130916129120635826460801296257561 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (38269694314755095446371681354373560361030548384226797624180168272605338537898156777885182511441184761219311133740611818976868334704027236130916129120635826460801296257561 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G015082P05AtanSeries.hi) = q11EdgeS005G015082P05AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G015082P05AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_b207eca5c4d5b581 : q11EdgeS005G015082P05AtanPositive.lo = N3.frac (38269694314573203111158339310905092552048770641408807914232424717098334348740182299347877507664314281847598943736973677240461855832154829246474913639200347638916304055783) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G015082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2349c779c2eb90f1 : q11EdgeS005G015082P05AtanPositive.hi = N3.frac (38269694314755095446371681354373560361030548384226797624180168272605338537898156777885182511441184761219311133740611818976868334704027236130916129120635826460801296257561) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G015082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082P05AtanPositive_exact : atanP q11EdgeS005G015082P05AtanMagnitude = q11EdgeS005G015082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G015082P05AtanMagnitude q11EdgeS005G015082P05AtanReduced q11EdgeS005G015082P05AtanShifted q11EdgeS005G015082P05AtanPositive
    q11EdgeS005G015082P05AtanReduced_exact q11EdgeS005G015082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G015082P05AtanMagnitude = N3.frac (2127054781427417) (10979662625000000) := by simp only [q11EdgeS005G015082P05AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (10979662625000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (2127054781427417 : Int) * 1 ≤ (1 : Int) * 10979662625000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G015082P05AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G015082P05AtanShifted.lo = N3.frac (38269694314573203111158339310905092552048770641408807914232424717098334348740182299347877507664314281847598943736973677240461855832154829246474913639200347638916304055783) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c6176a18887e66cd
  have hBridge10 : q11EdgeS005G015082P05AtanShifted.hi = N3.frac (38269694314755095446371681354373560361030548384226797624180168272605338537898156777885182511441184761219311133740611818976868334704027236130916129120635826460801296257561) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_97c24586fe2abf38
  have hBridge11 : q11EdgeS005G015082P05AtanPositive.lo = N3.frac (38269694314573203111158339310905092552048770641408807914232424717098334348740182299347877507664314281847598943736973677240461855832154829246474913639200347638916304055783) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b207eca5c4d5b581
  have hBridge12 : q11EdgeS005G015082P05AtanPositive.hi = N3.frac (38269694314755095446371681354373560361030548384226797624180168272605338537898156777885182511441184761219311133740611818976868334704027236130916129120635826460801296257561) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2349c779c2eb90f1
  have hInt13 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt14 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt15 : (38269694314573203111158339310905092552048770641408807914232424717098334348740182299347877507664314281847598943736973677240461855832154829246474913639200347638916304055783 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (38269694314573203111158339310905092552048770641408807914232424717098334348740182299347877507664314281847598943736973677240461855832154829246474913639200347638916304055783 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G015082P05AtanShifted.lo = q11EdgeS005G015082P05AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt19 : (38269694314755095446371681354373560361030548384226797624180168272605338537898156777885182511441184761219311133740611818976868334704027236130916129120635826460801296257561 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (38269694314755095446371681354373560361030548384226797624180168272605338537898156777885182511441184761219311133740611818976868334704027236130916129120635826460801296257561 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G015082P05AtanShifted.hi = q11EdgeS005G015082P05AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G015082P05AtanValue_exact : atanI q11EdgeS005G015082P05AtanArgument = q11EdgeS005G015082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G015082P05AtanArgument q11EdgeS005G015082P05AtanMagnitude q11EdgeS005G015082P05AtanPositive q11EdgeS005G015082P05AtanValue
    q11EdgeS005G015082P05AtanMagnitude_exact q11EdgeS005G015082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G015082P05AtanArgument = N3.frac (-2127054781427417) (10979662625000000) := by simp only [q11EdgeS005G015082P05AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (10979662625000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-2127054781427417 : Int) * 1 < (0 : Int) * 10979662625000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G015082P05AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G015082P05AtanPositive.lo = N3.frac (38269694314573203111158339310905092552048770641408807914232424717098334348740182299347877507664314281847598943736973677240461855832154829246474913639200347638916304055783) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b207eca5c4d5b581
  have hBridge10 : q11EdgeS005G015082P05AtanPositive.hi = N3.frac (38269694314755095446371681354373560361030548384226797624180168272605338537898156777885182511441184761219311133740611818976868334704027236130916129120635826460801296257561) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2349c779c2eb90f1
  have hBridge11 : (-q11EdgeS005G015082P05AtanPositive.hi) = N3.frac (-38269694314755095446371681354373560361030548384226797624180168272605338537898156777885182511441184761219311133740611818976868334704027236130916129120635826460801296257561) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (38269694314755095446371681354373560361030548384226797624180168272605338537898156777885182511441184761219311133740611818976868334704027236130916129120635826460801296257561) (((477313995361328125 * 2 ^ 507 : Nat) : Int)))
  have hInt12 : 0 < ((477313995361328125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : (-210398601913 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) ≤ (-38269694314755095446371681354373560361030548384226797624180168272605338537898156777885182511441184761219311133740611818976868334704027236130916129120635826460801296257561 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 113194136435567724584423910468000995305975831979980297063298377699001336321865158053249247552626551687030552816471322406138541204455624494951484236013313694558287942385664 rfl
  have hInt14 : (-38269694314755095446371681354373560361030548384226797624180168272605338537898156777885182511441184761219311133740611818976868334704027236130916129120635826460801296257561 : Int) * 1099511627776 < ((-210398601913 : Int)+1) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 86797562691876001726806734461468410905502359431708414745342653762438478753884306634138042634032997953352599698890471483035437909462300214910689599250686305441712057614335 rfl
  have hBridge15 : (rdn (-q11EdgeS005G015082P05AtanPositive.hi)) = N3.frac (-210398601913) 1099511627776 := root129_rdn_cert (-210398601913 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G015082P05AtanPositive.lo) = N3.frac (-38269694314573203111158339310905092552048770641408807914232424717098334348740182299347877507664314281847598943736973677240461855832154829246474913639200347638916304055783) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (38269694314573203111158339310905092552048770641408807914232424717098334348740182299347877507664314281847598943736973677240461855832154829246474913639200347638916304055783) (((477313995361328125 * 2 ^ 507 : Nat) : Int)))
  have hInt17 : 0 < ((477313995361328125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((-210398601911 : Int)-1) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) < (-38269694314573203111158339310905092552048770641408807914232424717098334348740182299347877507664314281847598943736973677240461855832154829246474913639200347638916304055783 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 113195174878523552720266455120742268222552599848953201868377331227897050953732693608758646039079701845729368883785619222169544325028649347266405229318056243000282963771391 rfl
  have hInt19 : (-38269694314573203111158339310905092552048770641408807914232424717098334348740182299347877507664314281847598943736973677240461855832154829246474913639200347638916304055783 : Int) * 1099511627776 ≤ (-210398601911 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 86796524248920173590964189808727137988925591562735509940263700233542764122016771078628644147579847794653783631576174667004434788889275362595768605945943756999717036228608 rfl
  have hBridge20 : (rup (-q11EdgeS005G015082P05AtanPositive.lo)) = N3.frac (-210398601911) 1099511627776 := root129_rup_cert (-210398601911 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G015082P05AtanValue.lo = N3.frac (-210398601913) (1099511627776) := by simp only [q11EdgeS005G015082P05AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G015082P05AtanValue.hi = N3.frac (-210398601911) (1099511627776) := by simp only [q11EdgeS005G015082P05AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-210398601913 : Int) * 1099511627776 = (-210398601913 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G015082P05AtanPositive.hi)) = q11EdgeS005G015082P05AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-210398601911 : Int) * 1099511627776 = (-210398601911 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G015082P05AtanPositive.lo)) = q11EdgeS005G015082P05AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G015082P05 : EV := ⟨⟨((-16436406867 : Rat) / 1099511627776), ((-1027275429 : Rat) / 68719476736)⟩, ⟨((185747795299 : Rat) / 2199023255552), ((185747795301 : Rat) / 2199023255552)⟩, ⟨((-210398601913 : Rat) / 1099511627776), ((-210398601911 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G015082P05AtU_exact : edge q11EdgeS005G015082P05U q11EdgeS005G015082Y = q11EdgeS005G015082P05 := by
  refine q11Edge082_exact q11EdgeS005G015082P05U q11EdgeS005G015082Y q11EdgeS005G015082P05LogArgument q11EdgeS005G015082P05AtanArgument q11EdgeS005G015082P05LogValue q11EdgeS005G015082P05AtanValue q11EdgeS005G015082P05
    q11EdgeS005G015082P05LogArgument_exact q11EdgeS005G015082P05AtanArgument_exact q11EdgeS005G015082P05LogValue_exact q11EdgeS005G015082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G015082P05U = N3.frac (-40414040847120923) (195280472929302500) := by simp only [q11EdgeS005G015082P05U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G015082Y = N3.frac (83445435950000) (78112189171721) := by simp only [q11EdgeS005G015082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (195280472929302500 : Int) := by decide +kernel
  have hInt17 : 0 < (1 : Int) := by decide +kernel
  have hInt18 : (-40414040847120923 : Int) * 1 < (0 : Int) * 195280472929302500 := by decide +kernel
  have hBridge19 : q11EdgeS005G015082P05U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (78112189171721 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 78112189171721 ≤ (83445435950000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G015082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G015082P05LogValue.lo = N3.frac (185747795299) (1099511627776) := by simp only [q11EdgeS005G015082P05LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G015082P05LogValue.hi = N3.frac (185747795301) (1099511627776) := by simp only [q11EdgeS005G015082P05LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (185747795299 : Int) * (2199023255552 : Int) = (185747795299 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082P05LogValue.lo) = N3.frac (185747795299) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (185747795301 : Int) * (2199023255552 : Int) = (185747795301 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082P05LogValue.hi) = N3.frac (185747795301) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G015082P05AtanValue.lo = N3.frac (-210398601913) (1099511627776) := by simp only [q11EdgeS005G015082P05AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G015082P05AtanValue.hi = N3.frac (-210398601911) (1099511627776) := by simp only [q11EdgeS005G015082P05AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((185747795301 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-2013275460251 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082P05LogValue.hi) - (1 : Rat)) = N3.frac (-2013275460251) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (195280472929302500 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (429426301326728989486612480000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-40414040847120923 : Int) * (-2013275460251 : Int) * (429426301326728989486612480000 : Int) = (81364596687090090181076931673 : Int) * 195280472929302500 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G015082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082P05LogValue.hi) - (1 : Rat))) = N3.frac (81364596687090090181076931673) (429426301326728989486612480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (78112189171721 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (5367828766584112368582656 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (83445435950000 : Int) * (-210398601913 : Int) * (5367828766584112368582656 : Int) = (-1097300191243799310771875 : Int) * 78112189171721 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G015082Y * q11EdgeS005G015082P05AtanValue.lo) = N3.frac (-1097300191243799310771875) (5367828766584112368582656) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (429426301326728989486612480000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (5367828766584112368582656 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (429426301326728989486612480000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((81364596687090090181076931673 : Int) * 5367828766584112368582656 + (-1097300191243799310771875 : Int) * 429426301326728989486612480000) * (429426301326728989486612480000 : Int) = (-6419418612413854680673068327 : Int) * 429426301326728989486612480000 * 5367828766584112368582656 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G015082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS005G015082Y * q11EdgeS005G015082P05AtanValue.lo)) = N3.frac (-6419418612413854680673068327) (429426301326728989486612480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((185747795299 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-2013275460253 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082P05LogValue.lo) - (1 : Rat)) = N3.frac (-2013275460253) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (195280472929302500 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (429426301326728989486612480000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-40414040847120923 : Int) * (-2013275460253 : Int) * (429426301326728989486612480000 : Int) = (81364596687170918262771173519 : Int) * 195280472929302500 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G015082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082P05LogValue.lo) - (1 : Rat))) = N3.frac (81364596687170918262771173519) (429426301326728989486612480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (78112189171721 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (5367828766584112368582656 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (83445435950000 : Int) * (-210398601911 : Int) * (5367828766584112368582656 : Int) = (-1097300191233368631278125 : Int) * 78112189171721 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G015082Y * q11EdgeS005G015082P05AtanValue.hi) = N3.frac (-1097300191233368631278125) (5367828766584112368582656) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (429426301326728989486612480000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (5367828766584112368582656 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (429426301326728989486612480000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((81364596687170918262771173519 : Int) * 5367828766584112368582656 + (-1097300191233368631278125 : Int) * 429426301326728989486612480000) * (429426301326728989486612480000 : Int) = (-6419418611498572239478826481 : Int) * 429426301326728989486612480000 * 5367828766584112368582656 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G015082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS005G015082Y * q11EdgeS005G015082P05AtanValue.hi)) = N3.frac (-6419418611498572239478826481) (429426301326728989486612480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (429426301326728989486612480000 : Nat) := by decide +kernel
  have hInt79 : (-16436406867 : Int) * 429426301326728989486612480000 ≤ (-6419418612413854680673068327 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (-6419418612413854680673068327 : Int) * 1099511627776 < ((-16436406867 : Int)+1) * 429426301326728989486612480000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G015082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS005G015082Y * q11EdgeS005G015082P05AtanValue.lo))) = N3.frac (-16436406867) 1099511627776 := root129_rdn_cert (-16436406867 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (429426301326728989486612480000 : Nat) := by decide +kernel
  have hInt83 : ((-16436406864 : Int)-1) * 429426301326728989486612480000 < (-6419418611498572239478826481 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (-6419418611498572239478826481 : Int) * 1099511627776 ≤ (-16436406864 : Int) * 429426301326728989486612480000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G015082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS005G015082Y * q11EdgeS005G015082P05AtanValue.hi))) = N3.frac (-16436406864) 1099511627776 := root129_rup_cert (-16436406864 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G015082P05.g.lo = N3.frac (-16436406867) (1099511627776) := by simp only [q11EdgeS005G015082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (-16436406867 : Int) * 1099511627776 = (-16436406867 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G015082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS005G015082Y * q11EdgeS005G015082P05AtanValue.lo))) = q11EdgeS005G015082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G015082P05.g.hi = N3.frac (-1027275429) (68719476736) := by simp only [q11EdgeS005G015082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (-16436406864 : Int) * 68719476736 = (-1027275429 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G015082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS005G015082Y * q11EdgeS005G015082P05AtanValue.hi))) = q11EdgeS005G015082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G015082P05.l.lo = N3.frac (185747795299) (2199023255552) := by simp only [q11EdgeS005G015082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (185747795299 : Int) * 2199023255552 = (185747795299 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082P05LogValue.lo) = q11EdgeS005G015082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G015082P05.l.hi = N3.frac (185747795301) (2199023255552) := by simp only [q11EdgeS005G015082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (185747795301 : Int) * 2199023255552 = (185747795301 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082P05LogValue.hi) = q11EdgeS005G015082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G015082P05.a.lo = N3.frac (-210398601913) (1099511627776) := by simp only [q11EdgeS005G015082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-210398601913 : Int) * 1099511627776 = (-210398601913 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G015082P05AtanValue.lo = q11EdgeS005G015082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G015082P05.a.hi = N3.frac (-210398601911) (1099511627776) := by simp only [q11EdgeS005G015082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-210398601911 : Int) * 1099511627776 = (-210398601911 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G015082P05AtanValue.hi = q11EdgeS005G015082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G015082P05_exact : edge (q11EdgeS005G015082X - pinnedEdge 5) q11EdgeS005G015082Y = q11EdgeS005G015082P05 := by
  rw [q11EdgeS005G015082P05U_exact]
  exact q11EdgeS005G015082P05AtU_exact

end Li2Lean.P0.Q11Data
end
