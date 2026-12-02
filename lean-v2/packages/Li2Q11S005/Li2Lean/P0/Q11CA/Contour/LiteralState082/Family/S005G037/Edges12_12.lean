/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S005G037.Coordinates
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

def q11EdgeS005G037082F03U : Rat := ((2791892881367344627149 : Rat) / 831065587905948005000)
def q11EdgeS005G037082F03LogArgument : Rat := ((7808233996145396303497415990133237827868201 : Rat) / 690670011401458990954349657763480025000000)
def q11EdgeS005G037082F03AtanArgument : Rat := ((930630960455781542383 : Rat) / 38827446071250000000)
theorem q11EdgeS005G037082F03U_exact : q11EdgeS005G037082X + frequencyEdge 3 = q11EdgeS005G037082F03U := by
  have hBridge1 : q11EdgeS005G037082X = N3.frac (-116836676303473390351) (831065587905948005000) := by simp only [q11EdgeS005G037082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (831065587905948005000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (831065587905948005000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((-116836676303473390351 : Int) * 2 + (7 : Int) * 831065587905948005000) * (831065587905948005000 : Int) = (2791892881367344627149 : Int) * 831065587905948005000 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeS005G037082X + frequencyEdge 3) = N3.frac (2791892881367344627149) (831065587905948005000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G037082F03U = N3.frac (2791892881367344627149) (831065587905948005000) := by simp only [q11EdgeS005G037082F03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (831065587905948005000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (831065587905948005000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (2791892881367344627149 : Int) * 831065587905948005000 = (2791892881367344627149 : Int) * 831065587905948005000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G037082X + frequencyEdge 3) = q11EdgeS005G037082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G037082F03LogArgument_exact : q11EdgeS005G037082F03U ^ 2 + q11EdgeS005G037082Y ^ 2 = q11EdgeS005G037082F03LogArgument := by
  have hBridge1 : q11EdgeS005G037082F03U = N3.frac (2791892881367344627149) (831065587905948005000) := by simp only [q11EdgeS005G037082F03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (831065587905948005000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (831065587905948005000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (690670011401458990954349657763480025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2791892881367344627149 : Int) * (2791892881367344627149 : Int) * (690670011401458990954349657763480025000000 : Int) = (7794665861029653859956726927633237827868201 : Int) * 831065587905948005000 * 831065587905948005000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G037082F03U * q11EdgeS005G037082F03U) = N3.frac (7794665861029653859956726927633237827868201) (690670011401458990954349657763480025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082F03U ^ 2) = (q11EdgeS005G037082F03U * q11EdgeS005G037082F03U) := pow_two q11EdgeS005G037082F03U
  have hBridge8 : (q11EdgeS005G037082F03U ^ 2) = N3.frac (7794665861029653859956726927633237827868201) (690670011401458990954349657763480025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G037082Y = N3.frac (23296467642750000) (166213117581189601) := by simp only [q11EdgeS005G037082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (166213117581189601 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (166213117581189601 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (27626800456058359638173986310539201 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (23296467642750000 : Int) * (23296467642750000 : Int) * (27626800456058359638173986310539201 : Int) = (542725404629697741627562500000000 : Int) * 166213117581189601 * 166213117581189601 := by decide +kernel
  have hBridge14 : (q11EdgeS005G037082Y * q11EdgeS005G037082Y) = N3.frac (542725404629697741627562500000000) (27626800456058359638173986310539201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G037082Y ^ 2) = (q11EdgeS005G037082Y * q11EdgeS005G037082Y) := pow_two q11EdgeS005G037082Y
  have hBridge16 : (q11EdgeS005G037082Y ^ 2) = N3.frac (542725404629697741627562500000000) (27626800456058359638173986310539201) := hBridge15.trans hBridge14
  have hInt17 : (690670011401458990954349657763480025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (27626800456058359638173986310539201 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (690670011401458990954349657763480025000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((7794665861029653859956726927633237827868201 : Int) * 27626800456058359638173986310539201 + (542725404629697741627562500000000 : Int) * 690670011401458990954349657763480025000000) * (690670011401458990954349657763480025000000 : Int) = (7808233996145396303497415990133237827868201 : Int) * 690670011401458990954349657763480025000000 * 27626800456058359638173986310539201 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G037082F03U ^ 2) + (q11EdgeS005G037082Y ^ 2)) = N3.frac (7808233996145396303497415990133237827868201) (690670011401458990954349657763480025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G037082F03LogArgument = N3.frac (7808233996145396303497415990133237827868201) (690670011401458990954349657763480025000000) := by simp only [q11EdgeS005G037082F03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (690670011401458990954349657763480025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (690670011401458990954349657763480025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (7808233996145396303497415990133237827868201 : Int) * 690670011401458990954349657763480025000000 = (7808233996145396303497415990133237827868201 : Int) * 690670011401458990954349657763480025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G037082F03U ^ 2) + (q11EdgeS005G037082Y ^ 2)) = q11EdgeS005G037082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G037082F03AtanArgument_exact : q11EdgeS005G037082F03U / q11EdgeS005G037082Y = q11EdgeS005G037082F03AtanArgument := by
  have hBridge1 : q11EdgeS005G037082F03U = N3.frac (2791892881367344627149) (831065587905948005000) := by simp only [q11EdgeS005G037082F03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G037082Y = N3.frac (23296467642750000) (166213117581189601) := by simp only [q11EdgeS005G037082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (831065587905948005000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (166213117581189601 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (38827446071250000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (23296467642750000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (2791892881367344627149 : Int) * 166213117581189601 * (38827446071250000000 : Int) = (930630960455781542383 : Int) * 831065587905948005000 * (23296467642750000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G037082F03U / q11EdgeS005G037082Y) = N3.frac (930630960455781542383) (38827446071250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G037082F03AtanArgument = N3.frac (930630960455781542383) (38827446071250000000) := by simp only [q11EdgeS005G037082F03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (38827446071250000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (38827446071250000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (930630960455781542383 : Int) * 38827446071250000000 = (930630960455781542383 : Int) * 38827446071250000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G037082F03U / q11EdgeS005G037082Y) = q11EdgeS005G037082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G037082F03LogK : Int := 4
def q11EdgeS005G037082F03LogDown : Rat := ((388447265401 : Rat) / 549755813888)
def q11EdgeS005G037082F03LogUp : Rat := ((776894530803 : Rat) / 1099511627776)
def q11EdgeS005G037082F03LogY : Rat := ((-161308548487 : Rat) / 938203079289)
theorem q11EdgeS005G037082F03LogK_exact : logRed q11EdgeS005G037082F03LogArgument = q11EdgeS005G037082F03LogK := by
  have hBridge1 : q11EdgeS005G037082F03LogArgument = N3.frac (7808233996145396303497415990133237827868201) (690670011401458990954349657763480025000000) := by simp only [q11EdgeS005G037082F03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (690670011401458990954349657763480025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (185745180024280751506085225045465400371801 : Int) * 7808233996145396303497415990133237827868201 + (-2099905606648251803105791280736108771343385 : Int) * 690670011401458990954349657763480025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G037082F03LogArgument.num = (7808233996145396303497415990133237827868201 : Int) ∧ q11EdgeS005G037082F03LogArgument.den = (690670011401458990954349657763480025000000 : Nat) := N3.canonical hInt2 (185745180024280751506085225045465400371801) (-2099905606648251803105791280736108771343385) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 142 ≤ 7808233996145396303497415990133237827868201 := by decide +kernel
  have hInt6 : (7808233996145396303497415990133237827868201 : Nat) < 2 ^ (142 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 7808233996145396303497415990133237827868201 = 142 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 138 ≤ 690670011401458990954349657763480025000000 := by decide +kernel
  have hInt9 : (690670011401458990954349657763480025000000 : Nat) < 2 ^ (138 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 690670011401458990954349657763480025000000 = 138 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 4) = 16 := by decide +kernel
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (690670011401458990954349657763480025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (11050720182423343855269594524215680400000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (16 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (7808233996145396303497415990133237827868201 : Int) * 1 * (11050720182423343855269594524215680400000000 : Int) = (7808233996145396303497415990133237827868201 : Int) * 690670011401458990954349657763480025000000 * (16 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G037082F03LogArgument / pow2z (4 : Int)) = N3.frac (7808233996145396303497415990133237827868201) (11050720182423343855269594524215680400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (11050720182423343855269594524215680400000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (7808233996145396303497415990133237827868201 : Int) * 3 ≤ (4 : Int) * 11050720182423343855269594524215680400000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G037082F03LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (11050720182423343855269594524215680400000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 11050720182423343855269594524215680400000000 ≤ (7808233996145396303497415990133237827868201 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G037082F03LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (142 : Int) - 138 = 4 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G037082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G037082F03LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 7808233996145396303497415990133237827868201 : Int) - (Nat.log2 690670011401458990954349657763480025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G037082F03LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS005G037082F03LogDown_exact : rdn (q11EdgeS005G037082F03LogArgument / pow2z q11EdgeS005G037082F03LogK) = q11EdgeS005G037082F03LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 4) = 16 := by decide +kernel
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G037082F03LogK = pow2z (4 : Int) := by simp only [q11EdgeS005G037082F03LogK]
  have hBridge8 : pow2z q11EdgeS005G037082F03LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G037082F03LogArgument = N3.frac (7808233996145396303497415990133237827868201) (690670011401458990954349657763480025000000) := by simp only [q11EdgeS005G037082F03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (690670011401458990954349657763480025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (11050720182423343855269594524215680400000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (16 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7808233996145396303497415990133237827868201 : Int) * 1 * (11050720182423343855269594524215680400000000 : Int) = (7808233996145396303497415990133237827868201 : Int) * 690670011401458990954349657763480025000000 * (16 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G037082F03LogArgument / pow2z q11EdgeS005G037082F03LogK) = N3.frac (7808233996145396303497415990133237827868201) (11050720182423343855269594524215680400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (11050720182423343855269594524215680400000000 : Nat) := by decide +kernel
  have hInt17 : (776894530802 : Int) * 11050720182423343855269594524215680400000000 ≤ (7808233996145396303497415990133237827868201 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (7808233996145396303497415990133237827868201 : Int) * 1099511627776 < ((776894530802 : Int)+1) * 11050720182423343855269594524215680400000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G037082F03LogArgument / pow2z q11EdgeS005G037082F03LogK)) = N3.frac (776894530802) 1099511627776 := root129_rdn_cert (776894530802 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G037082F03LogDown = N3.frac (388447265401) (549755813888) := by simp only [q11EdgeS005G037082F03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (776894530802 : Int) * 549755813888 = (388447265401 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G037082F03LogArgument / pow2z q11EdgeS005G037082F03LogK)) = q11EdgeS005G037082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G037082F03LogUp_exact : rup (q11EdgeS005G037082F03LogArgument / pow2z q11EdgeS005G037082F03LogK) = q11EdgeS005G037082F03LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 4) = 16 := by decide +kernel
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G037082F03LogK = pow2z (4 : Int) := by simp only [q11EdgeS005G037082F03LogK]
  have hBridge8 : pow2z q11EdgeS005G037082F03LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G037082F03LogArgument = N3.frac (7808233996145396303497415990133237827868201) (690670011401458990954349657763480025000000) := by simp only [q11EdgeS005G037082F03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (690670011401458990954349657763480025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (11050720182423343855269594524215680400000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (16 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7808233996145396303497415990133237827868201 : Int) * 1 * (11050720182423343855269594524215680400000000 : Int) = (7808233996145396303497415990133237827868201 : Int) * 690670011401458990954349657763480025000000 * (16 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G037082F03LogArgument / pow2z q11EdgeS005G037082F03LogK) = N3.frac (7808233996145396303497415990133237827868201) (11050720182423343855269594524215680400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (11050720182423343855269594524215680400000000 : Nat) := by decide +kernel
  have hInt17 : ((776894530803 : Int)-1) * 11050720182423343855269594524215680400000000 < (7808233996145396303497415990133237827868201 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (7808233996145396303497415990133237827868201 : Int) * 1099511627776 ≤ (776894530803 : Int) * 11050720182423343855269594524215680400000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G037082F03LogArgument / pow2z q11EdgeS005G037082F03LogK)) = N3.frac (776894530803) 1099511627776 := root129_rup_cert (776894530803 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G037082F03LogUp = N3.frac (776894530803) (1099511627776) := by simp only [q11EdgeS005G037082F03LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (776894530803 : Int) * 1099511627776 = (776894530803 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G037082F03LogArgument / pow2z q11EdgeS005G037082F03LogK)) = q11EdgeS005G037082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G037082F03LogY_exact : logCoordinate q11EdgeS005G037082F03LogDown = q11EdgeS005G037082F03LogY := by
  have hBridge1 : q11EdgeS005G037082F03LogDown = N3.frac (388447265401) (549755813888) := by simp only [q11EdgeS005G037082F03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((388447265401 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-161308548487 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G037082F03LogDown - (1 : Rat)) = N3.frac (-161308548487) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((388447265401 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (938203079289 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G037082F03LogDown + (1 : Rat)) = N3.frac (938203079289) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (938203079289 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (938203079289 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-161308548487 : Int) * 549755813888 * (938203079289 : Int) = (-161308548487 : Int) * 549755813888 * (938203079289 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G037082F03LogDown - (1 : Rat)) / (q11EdgeS005G037082F03LogDown + (1 : Rat))) = N3.frac (-161308548487) (938203079289) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G037082F03LogDown = ((q11EdgeS005G037082F03LogDown - (1 : Rat)) / (q11EdgeS005G037082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G037082F03LogDown = N3.frac (-161308548487) (938203079289) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G037082F03LogY = N3.frac (-161308548487) (938203079289) := by simp only [q11EdgeS005G037082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (938203079289 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (938203079289 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-161308548487 : Int) * 938203079289 = (-161308548487 : Int) * 938203079289 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G037082F03LogDown = q11EdgeS005G037082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G037082F03LogH0 : Rat := ((9784648303232533521901276942779601335427108178498677401647363517006316998776888065272834675117287864103991592981465880092 : Rat) / 9687461174476994894656109472834474571172577176463586681543556885554970818684275128616951665108152139971281840469132712685)
def q11EdgeS005G037082F03LogH1 : Rat := ((3735029060475174521303292506215622062963280534176048814267254595869757269254462864288004572907103 : Rat) / 11005664434109607022919130087096623410389188254336369486213170271855455385220099213999457929935485)
def q11EdgeS005G037082F03LogH2 : Rat := ((2554692739262887961391739715094049974595330784580494967445193451512260832 : Rat) / 12503239750301698092377011102345976397182855238366927069773973017696022285)
def q11EdgeS005G037082F03LogH3 : Rat := ((415402452615967825835749900864036546912011324475 : Rat) / 2840918968399787325550978573036098832267419058617)
def q11EdgeS005G037082F03LogH4 : Rat := ((367283675118363825855676 : Rat) / 3227491732620325942733577)
def q11EdgeS005G037082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G037082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G037082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G037082F03LogP1 : Rat := ((26020447814982829989169 : Rat) / 880225017987361620745521)
def q11EdgeS005G037082F03LogP2 : Rat := ((677063704492244731483378254240741936657310561 : Rat) / 774796082290851088786630519918936045163841561441)
def q11EdgeS005G037082F03LogP3 : Rat := ((17617500790159409916632522578981955718351801580014992276732299313809 : Rat) / 681994895471001714129655151037053258028155740274559658351307619147055761)
def q11EdgeS005G037082F03LogP4 : Rat := ((458415259940761698587547866171724045376285918591376990635743612689393518448829365602134721 : Rat) / 600308969133251292159225277477997640566682995691074699247991105737570293739278138945424977996481)
def q11EdgeS005G037082F03LogP5 : Rat := ((11928170348880378774469769901752811197030440342861209329136343620511515947391388299739314961853425103003708836849 : Rat) / 528406973153290630617605971245516794791231482352559273538739466484816590110051370651833727187717389452979009480134511601)
def q11EdgeS005G037082F03LogP6 : Rat := ((310376334091267432764440012871335672326383082333753094400859761879717035051797984151191483705453112859347461879830732563573132258088481 : Rat) / 465117037448502554367190976948521948388212344535923491124322618467363887825760799210046892280432514068872487199473086164952255535911514843289121)
theorem q11EdgeS005G037082F03LogH6_exact : hsum (q11EdgeS005G037082F03LogY ^ 2) 6 0 = q11EdgeS005G037082F03LogH6 := by
  have hBridge1 : q11EdgeS005G037082F03LogY = N3.frac (-161308548487) (938203079289) := by simp only [q11EdgeS005G037082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (938203079289 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (938203079289 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (880225017987361620745521 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-161308548487 : Int) * (-161308548487 : Int) * (880225017987361620745521 : Int) = (26020447814982829989169 : Int) * 938203079289 * 938203079289 := by decide +kernel
  have hBridge6 : (q11EdgeS005G037082F03LogY * q11EdgeS005G037082F03LogY) = N3.frac (26020447814982829989169) (880225017987361620745521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082F03LogY ^ 2) = (q11EdgeS005G037082F03LogY * q11EdgeS005G037082F03LogY) := pow_two q11EdgeS005G037082F03LogY
  have hBridge8 : (q11EdgeS005G037082F03LogY ^ 2) = N3.frac (26020447814982829989169) (880225017987361620745521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G037082F03LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G037082F03LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G037082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G037082F03LogH5_exact : hsum (q11EdgeS005G037082F03LogY ^ 2) 5 1 = q11EdgeS005G037082F03LogH5 := by
  have hBridge1 : q11EdgeS005G037082F03LogY = N3.frac (-161308548487) (938203079289) := by simp only [q11EdgeS005G037082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (938203079289 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (938203079289 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (880225017987361620745521 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-161308548487 : Int) * (-161308548487 : Int) * (880225017987361620745521 : Int) = (26020447814982829989169 : Int) * 938203079289 * 938203079289 := by decide +kernel
  have hBridge6 : (q11EdgeS005G037082F03LogY * q11EdgeS005G037082F03LogY) = N3.frac (26020447814982829989169) (880225017987361620745521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082F03LogY ^ 2) = (q11EdgeS005G037082F03LogY * q11EdgeS005G037082F03LogY) := pow_two q11EdgeS005G037082F03LogY
  have hBridge8 : (q11EdgeS005G037082F03LogY ^ 2) = N3.frac (26020447814982829989169) (880225017987361620745521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G037082F03LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G037082F03LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G037082F03LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G037082F03LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (880225017987361620745521 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (26020447814982829989169 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 880225017987361620745521 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G037082F03LogY ^ 2) * q11EdgeS005G037082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G037082F03LogY ^ 2) * q11EdgeS005G037082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G037082F03LogY ^ 2) * q11EdgeS005G037082F03LogH6)) = q11EdgeS005G037082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G037082F03LogY ^ 2) 5 0 q11EdgeS005G037082F03LogH6 q11EdgeS005G037082F03LogH5 q11EdgeS005G037082F03LogH6_exact hBridge32
theorem q11EdgeS005G037082F03LogH4_exact : hsum (q11EdgeS005G037082F03LogY ^ 2) 4 2 = q11EdgeS005G037082F03LogH4 := by
  have hBridge1 : q11EdgeS005G037082F03LogY = N3.frac (-161308548487) (938203079289) := by simp only [q11EdgeS005G037082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (938203079289 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (938203079289 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (880225017987361620745521 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-161308548487 : Int) * (-161308548487 : Int) * (880225017987361620745521 : Int) = (26020447814982829989169 : Int) * 938203079289 * 938203079289 := by decide +kernel
  have hBridge6 : (q11EdgeS005G037082F03LogY * q11EdgeS005G037082F03LogY) = N3.frac (26020447814982829989169) (880225017987361620745521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082F03LogY ^ 2) = (q11EdgeS005G037082F03LogY * q11EdgeS005G037082F03LogY) := pow_two q11EdgeS005G037082F03LogY
  have hBridge8 : (q11EdgeS005G037082F03LogY ^ 2) = N3.frac (26020447814982829989169) (880225017987361620745521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G037082F03LogH4 = N3.frac (367283675118363825855676) (3227491732620325942733577) := by simp only [q11EdgeS005G037082F03LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G037082F03LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G037082F03LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (880225017987361620745521 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (9682475197860977828200731 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (26020447814982829989169 : Int) * (1 : Int) * (9682475197860977828200731 : Int) = (26020447814982829989169 : Int) * 880225017987361620745521 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G037082F03LogY ^ 2) * q11EdgeS005G037082F03LogH5) = N3.frac (26020447814982829989169) (9682475197860977828200731) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (9682475197860977828200731 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (3227491732620325942733577 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 9682475197860977828200731 + (26020447814982829989169 : Int) * 9) * (3227491732620325942733577 : Int) = (367283675118363825855676 : Int) * 9 * 9682475197860977828200731 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G037082F03LogY ^ 2) * q11EdgeS005G037082F03LogH5)) = N3.frac (367283675118363825855676) (3227491732620325942733577) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3227491732620325942733577 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (3227491732620325942733577 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (367283675118363825855676 : Int) * 3227491732620325942733577 = (367283675118363825855676 : Int) * 3227491732620325942733577 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G037082F03LogY ^ 2) * q11EdgeS005G037082F03LogH5)) = q11EdgeS005G037082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G037082F03LogY ^ 2) 4 1 q11EdgeS005G037082F03LogH5 q11EdgeS005G037082F03LogH4 q11EdgeS005G037082F03LogH5_exact hBridge32
theorem q11EdgeS005G037082F03LogH3_exact : hsum (q11EdgeS005G037082F03LogY ^ 2) 3 3 = q11EdgeS005G037082F03LogH3 := by
  have hBridge1 : q11EdgeS005G037082F03LogY = N3.frac (-161308548487) (938203079289) := by simp only [q11EdgeS005G037082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (938203079289 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (938203079289 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (880225017987361620745521 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-161308548487 : Int) * (-161308548487 : Int) * (880225017987361620745521 : Int) = (26020447814982829989169 : Int) * 938203079289 * 938203079289 := by decide +kernel
  have hBridge6 : (q11EdgeS005G037082F03LogY * q11EdgeS005G037082F03LogY) = N3.frac (26020447814982829989169) (880225017987361620745521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082F03LogY ^ 2) = (q11EdgeS005G037082F03LogY * q11EdgeS005G037082F03LogY) := pow_two q11EdgeS005G037082F03LogY
  have hBridge8 : (q11EdgeS005G037082F03LogY ^ 2) = N3.frac (26020447814982829989169) (880225017987361620745521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G037082F03LogH3 = N3.frac (415402452615967825835749900864036546912011324475) (2840918968399787325550978573036098832267419058617) := by simp only [q11EdgeS005G037082F03LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G037082F03LogH4 = N3.frac (367283675118363825855676) (3227491732620325942733577) := by simp only [q11EdgeS005G037082F03LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (880225017987361620745521 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3227491732620325942733577 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2840918968399787325550978573036098832267419058617 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (26020447814982829989169 : Int) * (367283675118363825855676 : Int) * (2840918968399787325550978573036098832267419058617 : Int) = (9556885701712493614181533287450999445237173244 : Int) * 880225017987361620745521 * 3227491732620325942733577 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G037082F03LogY ^ 2) * q11EdgeS005G037082F03LogH4) = N3.frac (9556885701712493614181533287450999445237173244) (2840918968399787325550978573036098832267419058617) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2840918968399787325550978573036098832267419058617 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2840918968399787325550978573036098832267419058617 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 2840918968399787325550978573036098832267419058617 + (9556885701712493614181533287450999445237173244 : Int) * 7) * (2840918968399787325550978573036098832267419058617 : Int) = (415402452615967825835749900864036546912011324475 : Int) * 7 * 2840918968399787325550978573036098832267419058617 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G037082F03LogY ^ 2) * q11EdgeS005G037082F03LogH4)) = N3.frac (415402452615967825835749900864036546912011324475) (2840918968399787325550978573036098832267419058617) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2840918968399787325550978573036098832267419058617 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2840918968399787325550978573036098832267419058617 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (415402452615967825835749900864036546912011324475 : Int) * 2840918968399787325550978573036098832267419058617 = (415402452615967825835749900864036546912011324475 : Int) * 2840918968399787325550978573036098832267419058617 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G037082F03LogY ^ 2) * q11EdgeS005G037082F03LogH4)) = q11EdgeS005G037082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G037082F03LogY ^ 2) 3 2 q11EdgeS005G037082F03LogH4 q11EdgeS005G037082F03LogH3 q11EdgeS005G037082F03LogH4_exact hBridge32
theorem q11EdgeS005G037082F03LogH2_exact : hsum (q11EdgeS005G037082F03LogY ^ 2) 2 4 = q11EdgeS005G037082F03LogH2 := by
  have hBridge1 : q11EdgeS005G037082F03LogY = N3.frac (-161308548487) (938203079289) := by simp only [q11EdgeS005G037082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (938203079289 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (938203079289 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (880225017987361620745521 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-161308548487 : Int) * (-161308548487 : Int) * (880225017987361620745521 : Int) = (26020447814982829989169 : Int) * 938203079289 * 938203079289 := by decide +kernel
  have hBridge6 : (q11EdgeS005G037082F03LogY * q11EdgeS005G037082F03LogY) = N3.frac (26020447814982829989169) (880225017987361620745521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082F03LogY ^ 2) = (q11EdgeS005G037082F03LogY * q11EdgeS005G037082F03LogY) := pow_two q11EdgeS005G037082F03LogY
  have hBridge8 : (q11EdgeS005G037082F03LogY ^ 2) = N3.frac (26020447814982829989169) (880225017987361620745521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G037082F03LogH2 = N3.frac (2554692739262887961391739715094049974595330784580494967445193451512260832) (12503239750301698092377011102345976397182855238366927069773973017696022285) := by simp only [q11EdgeS005G037082F03LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G037082F03LogH3 = N3.frac (415402452615967825835749900864036546912011324475) (2840918968399787325550978573036098832267419058617) := by simp only [q11EdgeS005G037082F03LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (880225017987361620745521 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2840918968399787325550978573036098832267419058617 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2500647950060339618475402220469195279436571047673385413954794603539204457 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (26020447814982829989169 : Int) * (415402452615967825835749900864036546912011324475 : Int) * (2500647950060339618475402220469195279436571047673385413954794603539204457 : Int) = (10808957840509668583267498924970939031751947381421910698079769594611275 : Int) * 880225017987361620745521 * 2840918968399787325550978573036098832267419058617 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G037082F03LogY ^ 2) * q11EdgeS005G037082F03LogH3) = N3.frac (10808957840509668583267498924970939031751947381421910698079769594611275) (2500647950060339618475402220469195279436571047673385413954794603539204457) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2500647950060339618475402220469195279436571047673385413954794603539204457 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (12503239750301698092377011102345976397182855238366927069773973017696022285 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 2500647950060339618475402220469195279436571047673385413954794603539204457 + (10808957840509668583267498924970939031751947381421910698079769594611275 : Int) * 5) * (12503239750301698092377011102345976397182855238366927069773973017696022285 : Int) = (2554692739262887961391739715094049974595330784580494967445193451512260832 : Int) * 5 * 2500647950060339618475402220469195279436571047673385413954794603539204457 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G037082F03LogY ^ 2) * q11EdgeS005G037082F03LogH3)) = N3.frac (2554692739262887961391739715094049974595330784580494967445193451512260832) (12503239750301698092377011102345976397182855238366927069773973017696022285) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (12503239750301698092377011102345976397182855238366927069773973017696022285 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (12503239750301698092377011102345976397182855238366927069773973017696022285 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2554692739262887961391739715094049974595330784580494967445193451512260832 : Int) * 12503239750301698092377011102345976397182855238366927069773973017696022285 = (2554692739262887961391739715094049974595330784580494967445193451512260832 : Int) * 12503239750301698092377011102345976397182855238366927069773973017696022285 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G037082F03LogY ^ 2) * q11EdgeS005G037082F03LogH3)) = q11EdgeS005G037082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G037082F03LogY ^ 2) 2 3 q11EdgeS005G037082F03LogH3 q11EdgeS005G037082F03LogH2 q11EdgeS005G037082F03LogH3_exact hBridge32
theorem q11EdgeS005G037082F03LogH1_exact : hsum (q11EdgeS005G037082F03LogY ^ 2) 1 5 = q11EdgeS005G037082F03LogH1 := by
  have hBridge1 : q11EdgeS005G037082F03LogY = N3.frac (-161308548487) (938203079289) := by simp only [q11EdgeS005G037082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (938203079289 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (938203079289 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (880225017987361620745521 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-161308548487 : Int) * (-161308548487 : Int) * (880225017987361620745521 : Int) = (26020447814982829989169 : Int) * 938203079289 * 938203079289 := by decide +kernel
  have hBridge6 : (q11EdgeS005G037082F03LogY * q11EdgeS005G037082F03LogY) = N3.frac (26020447814982829989169) (880225017987361620745521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082F03LogY ^ 2) = (q11EdgeS005G037082F03LogY * q11EdgeS005G037082F03LogY) := pow_two q11EdgeS005G037082F03LogY
  have hBridge8 : (q11EdgeS005G037082F03LogY ^ 2) = N3.frac (26020447814982829989169) (880225017987361620745521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G037082F03LogH1 = N3.frac (3735029060475174521303292506215622062963280534176048814267254595869757269254462864288004572907103) (11005664434109607022919130087096623410389188254336369486213170271855455385220099213999457929935485) := by simp only [q11EdgeS005G037082F03LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G037082F03LogH2 = N3.frac (2554692739262887961391739715094049974595330784580494967445193451512260832) (12503239750301698092377011102345976397182855238366927069773973017696022285) := by simp only [q11EdgeS005G037082F03LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (880225017987361620745521 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (12503239750301698092377011102345976397182855238366927069773973017696022285 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (11005664434109607022919130087096623410389188254336369486213170271855455385220099213999457929935485 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (26020447814982829989169 : Int) * (2554692739262887961391739715094049974595330784580494967445193451512260832 : Int) * (11005664434109607022919130087096623410389188254336369486213170271855455385220099213999457929935485 : Int) = (66474249105305513663582477183414259500217782730592318862864505251272140847763126288185262928608 : Int) * 880225017987361620745521 * 12503239750301698092377011102345976397182855238366927069773973017696022285 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G037082F03LogY ^ 2) * q11EdgeS005G037082F03LogH2) = N3.frac (66474249105305513663582477183414259500217782730592318862864505251272140847763126288185262928608) (11005664434109607022919130087096623410389188254336369486213170271855455385220099213999457929935485) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (11005664434109607022919130087096623410389188254336369486213170271855455385220099213999457929935485 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11005664434109607022919130087096623410389188254336369486213170271855455385220099213999457929935485 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 11005664434109607022919130087096623410389188254336369486213170271855455385220099213999457929935485 + (66474249105305513663582477183414259500217782730592318862864505251272140847763126288185262928608 : Int) * 3) * (11005664434109607022919130087096623410389188254336369486213170271855455385220099213999457929935485 : Int) = (3735029060475174521303292506215622062963280534176048814267254595869757269254462864288004572907103 : Int) * 3 * 11005664434109607022919130087096623410389188254336369486213170271855455385220099213999457929935485 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G037082F03LogY ^ 2) * q11EdgeS005G037082F03LogH2)) = N3.frac (3735029060475174521303292506215622062963280534176048814267254595869757269254462864288004572907103) (11005664434109607022919130087096623410389188254336369486213170271855455385220099213999457929935485) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11005664434109607022919130087096623410389188254336369486213170271855455385220099213999457929935485 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11005664434109607022919130087096623410389188254336369486213170271855455385220099213999457929935485 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (3735029060475174521303292506215622062963280534176048814267254595869757269254462864288004572907103 : Int) * 11005664434109607022919130087096623410389188254336369486213170271855455385220099213999457929935485 = (3735029060475174521303292506215622062963280534176048814267254595869757269254462864288004572907103 : Int) * 11005664434109607022919130087096623410389188254336369486213170271855455385220099213999457929935485 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G037082F03LogY ^ 2) * q11EdgeS005G037082F03LogH2)) = q11EdgeS005G037082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G037082F03LogY ^ 2) 1 4 q11EdgeS005G037082F03LogH2 q11EdgeS005G037082F03LogH1 q11EdgeS005G037082F03LogH2_exact hBridge32
theorem q11EdgeS005G037082F03LogH0_exact : hsum (q11EdgeS005G037082F03LogY ^ 2) 0 6 = q11EdgeS005G037082F03LogH0 := by
  have hBridge1 : q11EdgeS005G037082F03LogY = N3.frac (-161308548487) (938203079289) := by simp only [q11EdgeS005G037082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (938203079289 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (938203079289 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (880225017987361620745521 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-161308548487 : Int) * (-161308548487 : Int) * (880225017987361620745521 : Int) = (26020447814982829989169 : Int) * 938203079289 * 938203079289 := by decide +kernel
  have hBridge6 : (q11EdgeS005G037082F03LogY * q11EdgeS005G037082F03LogY) = N3.frac (26020447814982829989169) (880225017987361620745521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082F03LogY ^ 2) = (q11EdgeS005G037082F03LogY * q11EdgeS005G037082F03LogY) := pow_two q11EdgeS005G037082F03LogY
  have hBridge8 : (q11EdgeS005G037082F03LogY ^ 2) = N3.frac (26020447814982829989169) (880225017987361620745521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G037082F03LogH0 = N3.frac (9784648303232533521901276942779601335427108178498677401647363517006316998776888065272834675117287864103991592981465880092) (9687461174476994894656109472834474571172577176463586681543556885554970818684275128616951665108152139971281840469132712685) := by simp only [q11EdgeS005G037082F03LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G037082F03LogH1 = N3.frac (3735029060475174521303292506215622062963280534176048814267254595869757269254462864288004572907103) (11005664434109607022919130087096623410389188254336369486213170271855455385220099213999457929935485) := by simp only [q11EdgeS005G037082F03LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (880225017987361620745521 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11005664434109607022919130087096623410389188254336369486213170271855455385220099213999457929935485 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (9687461174476994894656109472834474571172577176463586681543556885554970818684275128616951665108152139971281840469132712685 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (26020447814982829989169 : Int) * (3735029060475174521303292506215622062963280534176048814267254595869757269254462864288004572907103 : Int) * (9687461174476994894656109472834474571172577176463586681543556885554970818684275128616951665108152139971281840469132712685 : Int) = (97187128755538627245167469945126764254531002035090720103806631451346180092612936655883010009135724132709752512333167407 : Int) * 880225017987361620745521 * 11005664434109607022919130087096623410389188254336369486213170271855455385220099213999457929935485 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G037082F03LogY ^ 2) * q11EdgeS005G037082F03LogH1) = N3.frac (97187128755538627245167469945126764254531002035090720103806631451346180092612936655883010009135724132709752512333167407) (9687461174476994894656109472834474571172577176463586681543556885554970818684275128616951665108152139971281840469132712685) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (9687461174476994894656109472834474571172577176463586681543556885554970818684275128616951665108152139971281840469132712685 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (9687461174476994894656109472834474571172577176463586681543556885554970818684275128616951665108152139971281840469132712685 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 9687461174476994894656109472834474571172577176463586681543556885554970818684275128616951665108152139971281840469132712685 + (97187128755538627245167469945126764254531002035090720103806631451346180092612936655883010009135724132709752512333167407 : Int) * 1) * (9687461174476994894656109472834474571172577176463586681543556885554970818684275128616951665108152139971281840469132712685 : Int) = (9784648303232533521901276942779601335427108178498677401647363517006316998776888065272834675117287864103991592981465880092 : Int) * 1 * 9687461174476994894656109472834474571172577176463586681543556885554970818684275128616951665108152139971281840469132712685 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G037082F03LogY ^ 2) * q11EdgeS005G037082F03LogH1)) = N3.frac (9784648303232533521901276942779601335427108178498677401647363517006316998776888065272834675117287864103991592981465880092) (9687461174476994894656109472834474571172577176463586681543556885554970818684275128616951665108152139971281840469132712685) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9687461174476994894656109472834474571172577176463586681543556885554970818684275128616951665108152139971281840469132712685 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (9687461174476994894656109472834474571172577176463586681543556885554970818684275128616951665108152139971281840469132712685 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (9784648303232533521901276942779601335427108178498677401647363517006316998776888065272834675117287864103991592981465880092 : Int) * 9687461174476994894656109472834474571172577176463586681543556885554970818684275128616951665108152139971281840469132712685 = (9784648303232533521901276942779601335427108178498677401647363517006316998776888065272834675117287864103991592981465880092 : Int) * 9687461174476994894656109472834474571172577176463586681543556885554970818684275128616951665108152139971281840469132712685 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G037082F03LogY ^ 2) * q11EdgeS005G037082F03LogH1)) = q11EdgeS005G037082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G037082F03LogY ^ 2) 0 5 q11EdgeS005G037082F03LogH1 q11EdgeS005G037082F03LogH0 q11EdgeS005G037082F03LogH1_exact hBridge32
theorem q11EdgeS005G037082F03LogP0_exact : (q11EdgeS005G037082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G037082F03LogP0 := by
  have hBridge1 : q11EdgeS005G037082F03LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G037082F03LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G037082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G037082F03LogP1_exact : (q11EdgeS005G037082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G037082F03LogP1 := by
  have hBridge1 : q11EdgeS005G037082F03LogP1 = N3.frac (26020447814982829989169) (880225017987361620745521) := by simp only [q11EdgeS005G037082F03LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G037082F03LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G037082F03LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G037082F03LogY = N3.frac (-161308548487) (938203079289) := by simp only [q11EdgeS005G037082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (938203079289 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (938203079289 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (880225017987361620745521 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-161308548487 : Int) * (-161308548487 : Int) * (880225017987361620745521 : Int) = (26020447814982829989169 : Int) * 938203079289 * 938203079289 := by decide +kernel
  have hBridge8 : (q11EdgeS005G037082F03LogY * q11EdgeS005G037082F03LogY) = N3.frac (26020447814982829989169) (880225017987361620745521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G037082F03LogY ^ 2) = (q11EdgeS005G037082F03LogY * q11EdgeS005G037082F03LogY) := pow_two q11EdgeS005G037082F03LogY
  have hBridge10 : (q11EdgeS005G037082F03LogY ^ 2) = N3.frac (26020447814982829989169) (880225017987361620745521) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (880225017987361620745521 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (880225017987361620745521 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (26020447814982829989169 : Int) * (880225017987361620745521 : Int) = (26020447814982829989169 : Int) * 1 * 880225017987361620745521 := by decide +kernel
  have hBridge15 : (q11EdgeS005G037082F03LogP0 * (q11EdgeS005G037082F03LogY ^ 2)) = N3.frac (26020447814982829989169) (880225017987361620745521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (880225017987361620745521 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (880225017987361620745521 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (26020447814982829989169 : Int) * 880225017987361620745521 = (26020447814982829989169 : Int) * 880225017987361620745521 := by decide +kernel
  have hBridge19 : (q11EdgeS005G037082F03LogP0 * (q11EdgeS005G037082F03LogY ^ 2)) = q11EdgeS005G037082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G037082F03LogY ^ 2) 0 q11EdgeS005G037082F03LogP0 q11EdgeS005G037082F03LogP1 q11EdgeS005G037082F03LogP0_exact hBridge19
theorem q11EdgeS005G037082F03LogP2_exact : (q11EdgeS005G037082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G037082F03LogP2 := by
  have hBridge1 : q11EdgeS005G037082F03LogP2 = N3.frac (677063704492244731483378254240741936657310561) (774796082290851088786630519918936045163841561441) := by simp only [q11EdgeS005G037082F03LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G037082F03LogP1 = N3.frac (26020447814982829989169) (880225017987361620745521) := by simp only [q11EdgeS005G037082F03LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G037082F03LogY = N3.frac (-161308548487) (938203079289) := by simp only [q11EdgeS005G037082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (938203079289 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (938203079289 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (880225017987361620745521 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-161308548487 : Int) * (-161308548487 : Int) * (880225017987361620745521 : Int) = (26020447814982829989169 : Int) * 938203079289 * 938203079289 := by decide +kernel
  have hBridge8 : (q11EdgeS005G037082F03LogY * q11EdgeS005G037082F03LogY) = N3.frac (26020447814982829989169) (880225017987361620745521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G037082F03LogY ^ 2) = (q11EdgeS005G037082F03LogY * q11EdgeS005G037082F03LogY) := pow_two q11EdgeS005G037082F03LogY
  have hBridge10 : (q11EdgeS005G037082F03LogY ^ 2) = N3.frac (26020447814982829989169) (880225017987361620745521) := hBridge9.trans hBridge8
  have hInt11 : (880225017987361620745521 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (880225017987361620745521 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (774796082290851088786630519918936045163841561441 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (26020447814982829989169 : Int) * (26020447814982829989169 : Int) * (774796082290851088786630519918936045163841561441 : Int) = (677063704492244731483378254240741936657310561 : Int) * 880225017987361620745521 * 880225017987361620745521 := by decide +kernel
  have hBridge15 : (q11EdgeS005G037082F03LogP1 * (q11EdgeS005G037082F03LogY ^ 2)) = N3.frac (677063704492244731483378254240741936657310561) (774796082290851088786630519918936045163841561441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (774796082290851088786630519918936045163841561441 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (774796082290851088786630519918936045163841561441 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (677063704492244731483378254240741936657310561 : Int) * 774796082290851088786630519918936045163841561441 = (677063704492244731483378254240741936657310561 : Int) * 774796082290851088786630519918936045163841561441 := by decide +kernel
  have hBridge19 : (q11EdgeS005G037082F03LogP1 * (q11EdgeS005G037082F03LogY ^ 2)) = q11EdgeS005G037082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G037082F03LogY ^ 2) 1 q11EdgeS005G037082F03LogP1 q11EdgeS005G037082F03LogP2 q11EdgeS005G037082F03LogP1_exact hBridge19
theorem q11EdgeS005G037082F03LogP3_exact : (q11EdgeS005G037082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G037082F03LogP3 := by
  have hBridge1 : q11EdgeS005G037082F03LogP3 = N3.frac (17617500790159409916632522578981955718351801580014992276732299313809) (681994895471001714129655151037053258028155740274559658351307619147055761) := by simp only [q11EdgeS005G037082F03LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G037082F03LogP2 = N3.frac (677063704492244731483378254240741936657310561) (774796082290851088786630519918936045163841561441) := by simp only [q11EdgeS005G037082F03LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G037082F03LogY = N3.frac (-161308548487) (938203079289) := by simp only [q11EdgeS005G037082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (938203079289 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (938203079289 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (880225017987361620745521 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-161308548487 : Int) * (-161308548487 : Int) * (880225017987361620745521 : Int) = (26020447814982829989169 : Int) * 938203079289 * 938203079289 := by decide +kernel
  have hBridge8 : (q11EdgeS005G037082F03LogY * q11EdgeS005G037082F03LogY) = N3.frac (26020447814982829989169) (880225017987361620745521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G037082F03LogY ^ 2) = (q11EdgeS005G037082F03LogY * q11EdgeS005G037082F03LogY) := pow_two q11EdgeS005G037082F03LogY
  have hBridge10 : (q11EdgeS005G037082F03LogY ^ 2) = N3.frac (26020447814982829989169) (880225017987361620745521) := hBridge9.trans hBridge8
  have hInt11 : (774796082290851088786630519918936045163841561441 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (880225017987361620745521 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (681994895471001714129655151037053258028155740274559658351307619147055761 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (677063704492244731483378254240741936657310561 : Int) * (26020447814982829989169 : Int) * (681994895471001714129655151037053258028155740274559658351307619147055761 : Int) = (17617500790159409916632522578981955718351801580014992276732299313809 : Int) * 774796082290851088786630519918936045163841561441 * 880225017987361620745521 := by decide +kernel
  have hBridge15 : (q11EdgeS005G037082F03LogP2 * (q11EdgeS005G037082F03LogY ^ 2)) = N3.frac (17617500790159409916632522578981955718351801580014992276732299313809) (681994895471001714129655151037053258028155740274559658351307619147055761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (681994895471001714129655151037053258028155740274559658351307619147055761 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (681994895471001714129655151037053258028155740274559658351307619147055761 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (17617500790159409916632522578981955718351801580014992276732299313809 : Int) * 681994895471001714129655151037053258028155740274559658351307619147055761 = (17617500790159409916632522578981955718351801580014992276732299313809 : Int) * 681994895471001714129655151037053258028155740274559658351307619147055761 := by decide +kernel
  have hBridge19 : (q11EdgeS005G037082F03LogP2 * (q11EdgeS005G037082F03LogY ^ 2)) = q11EdgeS005G037082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G037082F03LogY ^ 2) 2 q11EdgeS005G037082F03LogP2 q11EdgeS005G037082F03LogP3 q11EdgeS005G037082F03LogP2_exact hBridge19
theorem q11EdgeS005G037082F03LogP4_exact : (q11EdgeS005G037082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G037082F03LogP4 := by
  have hBridge1 : q11EdgeS005G037082F03LogP4 = N3.frac (458415259940761698587547866171724045376285918591376990635743612689393518448829365602134721) (600308969133251292159225277477997640566682995691074699247991105737570293739278138945424977996481) := by simp only [q11EdgeS005G037082F03LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G037082F03LogP3 = N3.frac (17617500790159409916632522578981955718351801580014992276732299313809) (681994895471001714129655151037053258028155740274559658351307619147055761) := by simp only [q11EdgeS005G037082F03LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G037082F03LogY = N3.frac (-161308548487) (938203079289) := by simp only [q11EdgeS005G037082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (938203079289 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (938203079289 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (880225017987361620745521 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-161308548487 : Int) * (-161308548487 : Int) * (880225017987361620745521 : Int) = (26020447814982829989169 : Int) * 938203079289 * 938203079289 := by decide +kernel
  have hBridge8 : (q11EdgeS005G037082F03LogY * q11EdgeS005G037082F03LogY) = N3.frac (26020447814982829989169) (880225017987361620745521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G037082F03LogY ^ 2) = (q11EdgeS005G037082F03LogY * q11EdgeS005G037082F03LogY) := pow_two q11EdgeS005G037082F03LogY
  have hBridge10 : (q11EdgeS005G037082F03LogY ^ 2) = N3.frac (26020447814982829989169) (880225017987361620745521) := hBridge9.trans hBridge8
  have hInt11 : (681994895471001714129655151037053258028155740274559658351307619147055761 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (880225017987361620745521 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (600308969133251292159225277477997640566682995691074699247991105737570293739278138945424977996481 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (17617500790159409916632522578981955718351801580014992276732299313809 : Int) * (26020447814982829989169 : Int) * (600308969133251292159225277477997640566682995691074699247991105737570293739278138945424977996481 : Int) = (458415259940761698587547866171724045376285918591376990635743612689393518448829365602134721 : Int) * 681994895471001714129655151037053258028155740274559658351307619147055761 * 880225017987361620745521 := by decide +kernel
  have hBridge15 : (q11EdgeS005G037082F03LogP3 * (q11EdgeS005G037082F03LogY ^ 2)) = N3.frac (458415259940761698587547866171724045376285918591376990635743612689393518448829365602134721) (600308969133251292159225277477997640566682995691074699247991105737570293739278138945424977996481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (600308969133251292159225277477997640566682995691074699247991105737570293739278138945424977996481 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (600308969133251292159225277477997640566682995691074699247991105737570293739278138945424977996481 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (458415259940761698587547866171724045376285918591376990635743612689393518448829365602134721 : Int) * 600308969133251292159225277477997640566682995691074699247991105737570293739278138945424977996481 = (458415259940761698587547866171724045376285918591376990635743612689393518448829365602134721 : Int) * 600308969133251292159225277477997640566682995691074699247991105737570293739278138945424977996481 := by decide +kernel
  have hBridge19 : (q11EdgeS005G037082F03LogP3 * (q11EdgeS005G037082F03LogY ^ 2)) = q11EdgeS005G037082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G037082F03LogY ^ 2) 3 q11EdgeS005G037082F03LogP3 q11EdgeS005G037082F03LogP4 q11EdgeS005G037082F03LogP3_exact hBridge19
theorem q11EdgeS005G037082F03LogP5_exact : (q11EdgeS005G037082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G037082F03LogP5 := by
  have hBridge1 : q11EdgeS005G037082F03LogP5 = N3.frac (11928170348880378774469769901752811197030440342861209329136343620511515947391388299739314961853425103003708836849) (528406973153290630617605971245516794791231482352559273538739466484816590110051370651833727187717389452979009480134511601) := by simp only [q11EdgeS005G037082F03LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G037082F03LogP4 = N3.frac (458415259940761698587547866171724045376285918591376990635743612689393518448829365602134721) (600308969133251292159225277477997640566682995691074699247991105737570293739278138945424977996481) := by simp only [q11EdgeS005G037082F03LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G037082F03LogY = N3.frac (-161308548487) (938203079289) := by simp only [q11EdgeS005G037082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (938203079289 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (938203079289 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (880225017987361620745521 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-161308548487 : Int) * (-161308548487 : Int) * (880225017987361620745521 : Int) = (26020447814982829989169 : Int) * 938203079289 * 938203079289 := by decide +kernel
  have hBridge8 : (q11EdgeS005G037082F03LogY * q11EdgeS005G037082F03LogY) = N3.frac (26020447814982829989169) (880225017987361620745521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G037082F03LogY ^ 2) = (q11EdgeS005G037082F03LogY * q11EdgeS005G037082F03LogY) := pow_two q11EdgeS005G037082F03LogY
  have hBridge10 : (q11EdgeS005G037082F03LogY ^ 2) = N3.frac (26020447814982829989169) (880225017987361620745521) := hBridge9.trans hBridge8
  have hInt11 : (600308969133251292159225277477997640566682995691074699247991105737570293739278138945424977996481 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (880225017987361620745521 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (528406973153290630617605971245516794791231482352559273538739466484816590110051370651833727187717389452979009480134511601 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (458415259940761698587547866171724045376285918591376990635743612689393518448829365602134721 : Int) * (26020447814982829989169 : Int) * (528406973153290630617605971245516794791231482352559273538739466484816590110051370651833727187717389452979009480134511601 : Int) = (11928170348880378774469769901752811197030440342861209329136343620511515947391388299739314961853425103003708836849 : Int) * 600308969133251292159225277477997640566682995691074699247991105737570293739278138945424977996481 * 880225017987361620745521 := by decide +kernel
  have hBridge15 : (q11EdgeS005G037082F03LogP4 * (q11EdgeS005G037082F03LogY ^ 2)) = N3.frac (11928170348880378774469769901752811197030440342861209329136343620511515947391388299739314961853425103003708836849) (528406973153290630617605971245516794791231482352559273538739466484816590110051370651833727187717389452979009480134511601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (528406973153290630617605971245516794791231482352559273538739466484816590110051370651833727187717389452979009480134511601 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (528406973153290630617605971245516794791231482352559273538739466484816590110051370651833727187717389452979009480134511601 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (11928170348880378774469769901752811197030440342861209329136343620511515947391388299739314961853425103003708836849 : Int) * 528406973153290630617605971245516794791231482352559273538739466484816590110051370651833727187717389452979009480134511601 = (11928170348880378774469769901752811197030440342861209329136343620511515947391388299739314961853425103003708836849 : Int) * 528406973153290630617605971245516794791231482352559273538739466484816590110051370651833727187717389452979009480134511601 := by decide +kernel
  have hBridge19 : (q11EdgeS005G037082F03LogP4 * (q11EdgeS005G037082F03LogY ^ 2)) = q11EdgeS005G037082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G037082F03LogY ^ 2) 4 q11EdgeS005G037082F03LogP4 q11EdgeS005G037082F03LogP5 q11EdgeS005G037082F03LogP4_exact hBridge19
theorem q11EdgeS005G037082F03LogP6_exact : (q11EdgeS005G037082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G037082F03LogP6 := by
  have hBridge1 : q11EdgeS005G037082F03LogP6 = N3.frac (310376334091267432764440012871335672326383082333753094400859761879717035051797984151191483705453112859347461879830732563573132258088481) (465117037448502554367190976948521948388212344535923491124322618467363887825760799210046892280432514068872487199473086164952255535911514843289121) := by simp only [q11EdgeS005G037082F03LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G037082F03LogP5 = N3.frac (11928170348880378774469769901752811197030440342861209329136343620511515947391388299739314961853425103003708836849) (528406973153290630617605971245516794791231482352559273538739466484816590110051370651833727187717389452979009480134511601) := by simp only [q11EdgeS005G037082F03LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G037082F03LogY = N3.frac (-161308548487) (938203079289) := by simp only [q11EdgeS005G037082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (938203079289 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (938203079289 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (880225017987361620745521 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-161308548487 : Int) * (-161308548487 : Int) * (880225017987361620745521 : Int) = (26020447814982829989169 : Int) * 938203079289 * 938203079289 := by decide +kernel
  have hBridge8 : (q11EdgeS005G037082F03LogY * q11EdgeS005G037082F03LogY) = N3.frac (26020447814982829989169) (880225017987361620745521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G037082F03LogY ^ 2) = (q11EdgeS005G037082F03LogY * q11EdgeS005G037082F03LogY) := pow_two q11EdgeS005G037082F03LogY
  have hBridge10 : (q11EdgeS005G037082F03LogY ^ 2) = N3.frac (26020447814982829989169) (880225017987361620745521) := hBridge9.trans hBridge8
  have hInt11 : (528406973153290630617605971245516794791231482352559273538739466484816590110051370651833727187717389452979009480134511601 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (880225017987361620745521 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (465117037448502554367190976948521948388212344535923491124322618467363887825760799210046892280432514068872487199473086164952255535911514843289121 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11928170348880378774469769901752811197030440342861209329136343620511515947391388299739314961853425103003708836849 : Int) * (26020447814982829989169 : Int) * (465117037448502554367190976948521948388212344535923491124322618467363887825760799210046892280432514068872487199473086164952255535911514843289121 : Int) = (310376334091267432764440012871335672326383082333753094400859761879717035051797984151191483705453112859347461879830732563573132258088481 : Int) * 528406973153290630617605971245516794791231482352559273538739466484816590110051370651833727187717389452979009480134511601 * 880225017987361620745521 := by decide +kernel
  have hBridge15 : (q11EdgeS005G037082F03LogP5 * (q11EdgeS005G037082F03LogY ^ 2)) = N3.frac (310376334091267432764440012871335672326383082333753094400859761879717035051797984151191483705453112859347461879830732563573132258088481) (465117037448502554367190976948521948388212344535923491124322618467363887825760799210046892280432514068872487199473086164952255535911514843289121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (465117037448502554367190976948521948388212344535923491124322618467363887825760799210046892280432514068872487199473086164952255535911514843289121 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (465117037448502554367190976948521948388212344535923491124322618467363887825760799210046892280432514068872487199473086164952255535911514843289121 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (310376334091267432764440012871335672326383082333753094400859761879717035051797984151191483705453112859347461879830732563573132258088481 : Int) * 465117037448502554367190976948521948388212344535923491124322618467363887825760799210046892280432514068872487199473086164952255535911514843289121 = (310376334091267432764440012871335672326383082333753094400859761879717035051797984151191483705453112859347461879830732563573132258088481 : Int) * 465117037448502554367190976948521948388212344535923491124322618467363887825760799210046892280432514068872487199473086164952255535911514843289121 := by decide +kernel
  have hBridge19 : (q11EdgeS005G037082F03LogP5 * (q11EdgeS005G037082F03LogY ^ 2)) = q11EdgeS005G037082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G037082F03LogY ^ 2) 5 q11EdgeS005G037082F03LogP5 q11EdgeS005G037082F03LogP6 q11EdgeS005G037082F03LogP5_exact hBridge19
def q11EdgeS005G037082F03LogPositive : QI := ⟨((2666614697153 : Rat) / 1099511627776), ((2666614697675 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G037082F03LogPositive_exact : logPos q11EdgeS005G037082F03LogArgument q11EdgeS005G037082F03LogK = q11EdgeS005G037082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G037082F03LogArgument q11EdgeS005G037082F03LogK q11EdgeS005G037082F03LogDown q11EdgeS005G037082F03LogUp q11EdgeS005G037082F03LogY q11EdgeS005G037082F03LogH0 q11EdgeS005G037082F03LogP6 q11EdgeS005G037082F03LogPositive
    q11EdgeS005G037082F03LogDown_exact q11EdgeS005G037082F03LogUp_exact q11EdgeS005G037082F03LogY_exact q11EdgeS005G037082F03LogH0_exact q11EdgeS005G037082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G037082F03LogDown = N3.frac (388447265401) (549755813888) := by simp only [q11EdgeS005G037082F03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G037082F03LogUp = N3.frac (776894530803) (1099511627776) := by simp only [q11EdgeS005G037082F03LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G037082F03LogY = N3.frac (-161308548487) (938203079289) := by simp only [q11EdgeS005G037082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G037082F03LogH0 = N3.frac (9784648303232533521901276942779601335427108178498677401647363517006316998776888065272834675117287864103991592981465880092) (9687461174476994894656109472834474571172577176463586681543556885554970818684275128616951665108152139971281840469132712685) := by simp only [q11EdgeS005G037082F03LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G037082F03LogP6 = N3.frac (310376334091267432764440012871335672326383082333753094400859761879717035051797984151191483705453112859347461879830732563573132258088481) (465117037448502554367190976948521948388212344535923491124322618467363887825760799210046892280432514068872487199473086164952255535911514843289121) := by simp only [q11EdgeS005G037082F03LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 549755813888 < (388447265401 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G037082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (938203079289 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-161308548487 : Int) * 1 < (0 : Int) * 938203079289 := by decide +kernel
  have hBridge16 : q11EdgeS005G037082F03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G037082F03LogY) = N3.frac (161308548487) (938203079289) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-161308548487) (938203079289))
  have hInt18 : (938203079289 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (9687461174476994894656109472834474571172577176463586681543556885554970818684275128616951665108152139971281840469132712685 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (9088805904386949104257494078129986537670479698392138160005534093605412185770124221151300575968944236937751562756627567396268711080965 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-161308548487 : Int) * (9784648303232533521901276942779601335427108178498677401647363517006316998776888065272834675117287864103991592981465880092 : Int) * (9088805904386949104257494078129986537670479698392138160005534093605412185770124221151300575968944236937751562756627567396268711080965 : Int) = (-1578347415250227412453465008151578446570273630465548154509004911558728334682493968172034673075091921838755394686691157811156510020804 : Int) * 938203079289 * 9687461174476994894656109472834474571172577176463586681543556885554970818684275128616951665108152139971281840469132712685 := by decide +kernel
  have hBridge22 : (q11EdgeS005G037082F03LogY * q11EdgeS005G037082F03LogH0) = N3.frac (-1578347415250227412453465008151578446570273630465548154509004911558728334682493968172034673075091921838755394686691157811156510020804) (9088805904386949104257494078129986537670479698392138160005534093605412185770124221151300575968944236937751562756627567396268711080965) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (9088805904386949104257494078129986537670479698392138160005534093605412185770124221151300575968944236937751562756627567396268711080965 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (9088805904386949104257494078129986537670479698392138160005534093605412185770124221151300575968944236937751562756627567396268711080965 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-1578347415250227412453465008151578446570273630465548154509004911558728334682493968172034673075091921838755394686691157811156510020804 : Int) * (9088805904386949104257494078129986537670479698392138160005534093605412185770124221151300575968944236937751562756627567396268711080965 : Int) = (-3156694830500454824906930016303156893140547260931096309018009823117456669364987936344069346150183843677510789373382315622313020041608 : Int) * 1 * 9088805904386949104257494078129986537670479698392138160005534093605412185770124221151300575968944236937751562756627567396268711080965 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G037082F03LogY * q11EdgeS005G037082F03LogH0)) = N3.frac (-3156694830500454824906930016303156893140547260931096309018009823117456669364987936344069346150183843677510789373382315622313020041608) (9088805904386949104257494078129986537670479698392138160005534093605412185770124221151300575968944236937751562756627567396268711080965) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (938203079289 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (465117037448502554367190976948521948388212344535923491124322618467363887825760799210046892280432514068872487199473086164952255535911514843289121 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (436374236763962224269280709366239508815022752033605613052150541370352297308607560918011633043586668020171982114837885418238229933458180147406483599114114969 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (161308548487 : Int) * (310376334091267432764440012871335672326383082333753094400859761879717035051797984151191483705453112859347461879830732563573132258088481 : Int) * (436374236763962224269280709366239508815022752033605613052150541370352297308607560918011633043586668020171982114837885418238229933458180147406483599114114969 : Int) = (50066355936978523761366684265658754391913109525970724144847375113661609610492833682981328988122553881977133265823059891083866414824329535324678247 : Int) * 938203079289 * 465117037448502554367190976948521948388212344535923491124322618467363887825760799210046892280432514068872487199473086164952255535911514843289121 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G037082F03LogY) * q11EdgeS005G037082F03LogP6) = N3.frac (50066355936978523761366684265658754391913109525970724144847375113661609610492833682981328988122553881977133265823059891083866414824329535324678247) (436374236763962224269280709366239508815022752033605613052150541370352297308607560918011633043586668020171982114837885418238229933458180147406483599114114969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (938203079289 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (938203079289 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (880225017987361620745521 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-161308548487 : Int) * (-161308548487 : Int) * (880225017987361620745521 : Int) = (26020447814982829989169 : Int) * 938203079289 * 938203079289 := by decide +kernel
  have hBridge37 : (q11EdgeS005G037082F03LogY * q11EdgeS005G037082F03LogY) = N3.frac (26020447814982829989169) (880225017987361620745521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G037082F03LogY ^ 2) = (q11EdgeS005G037082F03LogY * q11EdgeS005G037082F03LogY) := pow_two q11EdgeS005G037082F03LogY
  have hBridge39 : (q11EdgeS005G037082F03LogY ^ 2) = N3.frac (26020447814982829989169) (880225017987361620745521) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (880225017987361620745521 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (880225017987361620745521 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 880225017987361620745521 - (26020447814982829989169 : Int) * 1) * (880225017987361620745521 : Int) = (854204570172378790756352 : Int) * 1 * 880225017987361620745521 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G037082F03LogY ^ 2)) = N3.frac (854204570172378790756352) (880225017987361620745521) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (436374236763962224269280709366239508815022752033605613052150541370352297308607560918011633043586668020171982114837885418238229933458180147406483599114114969 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (880225017987361620745521 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (423474520414747218787176676367178543329464233573844601193636154386623002242244499562331721583254342203388092844041030748880792463411798243437216594319638528 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (854204570172378790756352 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (50066355936978523761366684265658754391913109525970724144847375113661609610492833682981328988122553881977133265823059891083866414824329535324678247 : Int) * 880225017987361620745521 * (423474520414747218787176676367178543329464233573844601193636154386623002242244499562331721583254342203388092844041030748880792463411798243437216594319638528 : Int) = (50066355936978523761366684265658754391913109525970724144847375113661609610492833682981328988122553881977133265823059891083866414824329535324678247 : Int) * 436374236763962224269280709366239508815022752033605613052150541370352297308607560918011633043586668020171982114837885418238229933458180147406483599114114969 * (854204570172378790756352 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G037082F03LogY) * q11EdgeS005G037082F03LogP6) / ((1 : Rat) - (q11EdgeS005G037082F03LogY ^ 2))) = N3.frac (50066355936978523761366684265658754391913109525970724144847375113661609610492833682981328988122553881977133265823059891083866414824329535324678247) (423474520414747218787176676367178543329464233573844601193636154386623002242244499562331721583254342203388092844041030748880792463411798243437216594319638528) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (423474520414747218787176676367178543329464233573844601193636154386623002242244499562331721583254342203388092844041030748880792463411798243437216594319638528 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (211737260207373609393588338183589271664732116786922300596818077193311501121122249781165860791627171101694046422020515374440396231705899121718608297159819264 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (50066355936978523761366684265658754391913109525970724144847375113661609610492833682981328988122553881977133265823059891083866414824329535324678247 : Int) * (211737260207373609393588338183589271664732116786922300596818077193311501121122249781165860791627171101694046422020515374440396231705899121718608297159819264 : Int) = (50066355936978523761366684265658754391913109525970724144847375113661609610492833682981328988122553881977133265823059891083866414824329535324678247 : Int) * 1 * 423474520414747218787176676367178543329464233573844601193636154386623002242244499562331721583254342203388092844041030748880792463411798243437216594319638528 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G037082F03LogY) * q11EdgeS005G037082F03LogP6) / ((1 : Rat) - (q11EdgeS005G037082F03LogY ^ 2)))) = N3.frac (50066355936978523761366684265658754391913109525970724144847375113661609610492833682981328988122553881977133265823059891083866414824329535324678247) (211737260207373609393588338183589271664732116786922300596818077193311501121122249781165860791627171101694046422020515374440396231705899121718608297159819264) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS005G037082F03LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS005G037082F03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS005G037082F03LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G037082F03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((776894530803 : Int) * 549755813888 - (388447265401 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge71 : (q11EdgeS005G037082F03LogUp - q11EdgeS005G037082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (776894530802 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (388447265401 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 549755813888 * (776894530802 : Int) = (1 : Int) * 1099511627776 * (388447265401 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G037082F03LogUp - q11EdgeS005G037082F03LogDown) / q11EdgeS005G037082F03LogDown) = N3.frac (1) (776894530802) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (9088805904386949104257494078129986537670479698392138160005534093605412185770124221151300575968944236937751562756627567396268711080965 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (211737260207373609393588338183589271664732116786922300596818077193311501121122249781165860791627171101694046422020515374440396231705899121718608297159819264 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (11645549311405548516647358600097409941560266423280726532824994245632132561661723737964122343539494410593172553211128345594221792743824451694523456343790059520 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-3156694830500454824906930016303156893140547260931096309018009823117456669364987936344069346150183843677510789373382315622313020041608 : Int) * 211737260207373609393588338183589271664732116786922300596818077193311501121122249781165860791627171101694046422020515374440396231705899121718608297159819264 - (50066355936978523761366684265658754391913109525970724144847375113661609610492833682981328988122553881977133265823059891083866414824329535324678247 : Int) * 9088805904386949104257494078129986537670479698392138160005534093605412185770124221151300575968944236937751562756627567396268711080965) * (11645549311405548516647358600097409941560266423280726532824994245632132561661723737964122343539494410593172553211128345594221792743824451694523456343790059520 : Int) = (-4044694729033166280807636892178362019762254360603686646164997918316961097427452529822717457810274092553737528294411711088863271052440683310556875486102744609 : Int) * 9088805904386949104257494078129986537670479698392138160005534093605412185770124221151300575968944236937751562756627567396268711080965 * 211737260207373609393588338183589271664732116786922300596818077193311501121122249781165860791627171101694046422020515374440396231705899121718608297159819264 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G037082F03LogY * q11EdgeS005G037082F03LogH0)) - ((2 : Rat) * (((-q11EdgeS005G037082F03LogY) * q11EdgeS005G037082F03LogP6) / ((1 : Rat) - (q11EdgeS005G037082F03LogY ^ 2))))) = N3.frac (-4044694729033166280807636892178362019762254360603686646164997918316961097427452529822717457810274092553737528294411711088863271052440683310556875486102744609) (11645549311405548516647358600097409941560266423280726532824994245632132561661723737964122343539494410593172553211128345594221792743824451694523456343790059520) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G037082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (11645549311405548516647358600097409941560266423280726532824994245632132561661723737964122343539494410593172553211128345594221792743824451694523456343790059520 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (1110606127872996188797698841104260439067865984275887158663272308886731392065212606235897287706326905307118659325707277831480197214491315049602838167552000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-4044694729033166280807636892178362019762254360603686646164997918316961097427452529822717457810274092553737528294411711088863271052440683310556875486102744609 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 11645549311405548516647358600097409941560266423280726532824994245632132561661723737964122343539494410593172553211128345594221792743824451694523456343790059520) * (1110606127872996188797698841104260439067865984275887158663272308886731392065212606235897287706326905307118659325707277831480197214491315049602838167552000000000000000000000 : Int) = (2693521876912794850529213560633234980836181662468740674276144037617550940752741149311235698427855515094013469366999312366470947484310928628818956129854511582511127473608111 : Int) * 11645549311405548516647358600097409941560266423280726532824994245632132561661723737964122343539494410593172553211128345594221792743824451694523456343790059520 * 250000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G037082F03LogY * q11EdgeS005G037082F03LogH0)) - ((2 : Rat) * (((-q11EdgeS005G037082F03LogY) * q11EdgeS005G037082F03LogP6) / ((1 : Rat) - (q11EdgeS005G037082F03LogY ^ 2))))) + ((q11EdgeS005G037082F03LogK : Rat) * L2.lo)) = N3.frac (2693521876912794850529213560633234980836181662468740674276144037617550940752741149311235698427855515094013469366999312366470947484310928628818956129854511582511127473608111) (1110606127872996188797698841104260439067865984275887158663272308886731392065212606235897287706326905307118659325707277831480197214491315049602838167552000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (9088805904386949104257494078129986537670479698392138160005534093605412185770124221151300575968944236937751562756627567396268711080965 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (211737260207373609393588338183589271664732116786922300596818077193311501121122249781165860791627171101694046422020515374440396231705899121718608297159819264 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (11645549311405548516647358600097409941560266423280726532824994245632132561661723737964122343539494410593172553211128345594221792743824451694523456343790059520 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-3156694830500454824906930016303156893140547260931096309018009823117456669364987936344069346150183843677510789373382315622313020041608 : Int) * 211737260207373609393588338183589271664732116786922300596818077193311501121122249781165860791627171101694046422020515374440396231705899121718608297159819264 + (50066355936978523761366684265658754391913109525970724144847375113661609610492833682981328988122553881977133265823059891083866414824329535324678247 : Int) * 9088805904386949104257494078129986537670479698392138160005534093605412185770124221151300575968944236937751562756627567396268711080965) * (11645549311405548516647358600097409941560266423280726532824994245632132561661723737964122343539494410593172553211128345594221792743824451694523456343790059520 : Int) = (-4044694723525867127739999278428026750539791377493244598308218262383749834924675472668505752682327903860256601276927051848326683033215377679880626600388137439 : Int) * 9088805904386949104257494078129986537670479698392138160005534093605412185770124221151300575968944236937751562756627567396268711080965 * 211737260207373609393588338183589271664732116786922300596818077193311501121122249781165860791627171101694046422020515374440396231705899121718608297159819264 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G037082F03LogY * q11EdgeS005G037082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G037082F03LogY) * q11EdgeS005G037082F03LogP6) / ((1 : Rat) - (q11EdgeS005G037082F03LogY ^ 2))))) = N3.frac (-4044694723525867127739999278428026750539791377493244598308218262383749834924675472668505752682327903860256601276927051848326683033215377679880626600388137439) (11645549311405548516647358600097409941560266423280726532824994245632132561661723737964122343539494410593172553211128345594221792743824451694523456343790059520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (11645549311405548516647358600097409941560266423280726532824994245632132561661723737964122343539494410593172553211128345594221792743824451694523456343790059520 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (776894530802 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (11645549311405548516647358600097409941560266423280726532824994245632132561661723737964122343539494410593172553211128345594221792743824451694523456343790059520 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-4044694723525867127739999278428026750539791377493244598308218262383749834924675472668505752682327903860256601276927051848326683033215377679880626600388137439 : Int) * 776894530802 + (1 : Int) * 11645549311405548516647358600097409941560266423280726532824994245632132561661723737964122343539494410593172553211128345594221792743824451694523456343790059520) * (11645549311405548516647358600097409941560266423280726532824994245632132561661723737964122343539494410593172553211128345594221792743824451694523456343790059520 : Int) = (-4044694723510877256078290357084537816871254304463018045093795410346346679426032945410976449602506217802662010937357649678798641941675277845056632686869811679 : Int) * 11645549311405548516647358600097409941560266423280726532824994245632132561661723737964122343539494410593172553211128345594221792743824451694523456343790059520 * 776894530802 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G037082F03LogY * q11EdgeS005G037082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G037082F03LogY) * q11EdgeS005G037082F03LogP6) / ((1 : Rat) - (q11EdgeS005G037082F03LogY ^ 2))))) + ((q11EdgeS005G037082F03LogUp - q11EdgeS005G037082F03LogDown) / q11EdgeS005G037082F03LogDown)) = N3.frac (-4044694723510877256078290357084537816871254304463018045093795410346346679426032945410976449602506217802662010937357649678798641941675277845056632686869811679) (11645549311405548516647358600097409941560266423280726532824994245632132561661723737964122343539494410593172553211128345594221792743824451694523456343790059520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G037082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (11645549311405548516647358600097409941560266423280726532824994245632132561661723737964122343539494410593172553211128345594221792743824451694523456343790059520 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (1110606127872996188797698841104260439067865984275887158663272308886731392065212606235897287706326905307118659325707277831480197214491315049602838167552000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-4044694723510877256078290357084537816871254304463018045093795410346346679426032945410976449602506217802662010937357649678798641941675277845056632686869811679 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 11645549311405548516647358600097409941560266423280726532824994245632132561661723737964122343539494410593172553211128345594221792743824451694523456343790059520) * (1110606127872996188797698841104260439067865984275887158663272308886731392065212606235897287706326905307118659325707277831480197214491315049602838167552000000000000000000000 : Int) = (2693521877439441371599305640972613947831191036185195966104055755381808116592424640197377431450012685361398189857570528859356281434697921927147082080687663470097539314559569 : Int) * 11645549311405548516647358600097409941560266423280726532824994245632132561661723737964122343539494410593172553211128345594221792743824451694523456343790059520 * 125000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G037082F03LogY * q11EdgeS005G037082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G037082F03LogY) * q11EdgeS005G037082F03LogP6) / ((1 : Rat) - (q11EdgeS005G037082F03LogY ^ 2))))) + ((q11EdgeS005G037082F03LogUp - q11EdgeS005G037082F03LogDown) / q11EdgeS005G037082F03LogDown)) + ((q11EdgeS005G037082F03LogK : Rat) * L2.hi)) = N3.frac (2693521877439441371599305640972613947831191036185195966104055755381808116592424640197377431450012685361398189857570528859356281434697921927147082080687663470097539314559569) (1110606127872996188797698841104260439067865984275887158663272308886731392065212606235897287706326905307118659325707277831480197214491315049602838167552000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1110606127872996188797698841104260439067865984275887158663272308886731392065212606235897287706326905307118659325707277831480197214491315049602838167552000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (2666614697153 : Int) * 1110606127872996188797698841104260439067865984275887158663272308886731392065212606235897287706326905307118659325707277831480197214491315049602838167552000000000000000000000 ≤ (2693521876912794850529213560633234980836181662468740674276144037617550940752741149311235698427855515094013469366999312366470947484310928628818956129854511582511127473608111 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (2693521876912794850529213560633234980836181662468740674276144037617550940752741149311235698427855515094013469366999312366470947484310928628818956129854511582511127473608111 : Int) * 1099511627776 < ((2666614697153 : Int)+1) * 1110606127872996188797698841104260439067865984275887158663272308886731392065212606235897287706326905307118659325707277831480197214491315049602838167552000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G037082F03LogY * q11EdgeS005G037082F03LogH0)) - ((2 : Rat) * (((-q11EdgeS005G037082F03LogY) * q11EdgeS005G037082F03LogP6) / ((1 : Rat) - (q11EdgeS005G037082F03LogY ^ 2))))) + ((q11EdgeS005G037082F03LogK : Rat) * L2.lo))) = N3.frac (2666614697153) 1099511627776 := root129_rdn_cert (2666614697153 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (1110606127872996188797698841104260439067865984275887158663272308886731392065212606235897287706326905307118659325707277831480197214491315049602838167552000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((2666614697675 : Int)-1) * 1110606127872996188797698841104260439067865984275887158663272308886731392065212606235897287706326905307118659325707277831480197214491315049602838167552000000000000000000000 < (2693521877439441371599305640972613947831191036185195966104055755381808116592424640197377431450012685361398189857570528859356281434697921927147082080687663470097539314559569 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (2693521877439441371599305640972613947831191036185195966104055755381808116592424640197377431450012685361398189857570528859356281434697921927147082080687663470097539314559569 : Int) * 1099511627776 ≤ (2666614697675 : Int) * 1110606127872996188797698841104260439067865984275887158663272308886731392065212606235897287706326905307118659325707277831480197214491315049602838167552000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G037082F03LogY * q11EdgeS005G037082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G037082F03LogY) * q11EdgeS005G037082F03LogP6) / ((1 : Rat) - (q11EdgeS005G037082F03LogY ^ 2))))) + ((q11EdgeS005G037082F03LogUp - q11EdgeS005G037082F03LogDown) / q11EdgeS005G037082F03LogDown)) + ((q11EdgeS005G037082F03LogK : Rat) * L2.hi))) = N3.frac (2666614697675) 1099511627776 := root129_rup_cert (2666614697675 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G037082F03LogPositive.lo = N3.frac (2666614697153) (1099511627776) := by simp only [q11EdgeS005G037082F03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G037082F03LogPositive.hi = N3.frac (2666614697675) (1099511627776) := by simp only [q11EdgeS005G037082F03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (2666614697153 : Int) * 1099511627776 = (2666614697153 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G037082F03LogY * q11EdgeS005G037082F03LogH0)) - ((2 : Rat) * (((-q11EdgeS005G037082F03LogY) * q11EdgeS005G037082F03LogP6) / ((1 : Rat) - (q11EdgeS005G037082F03LogY ^ 2))))) + ((q11EdgeS005G037082F03LogK : Rat) * L2.lo))) = q11EdgeS005G037082F03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (2666614697675 : Int) * 1099511627776 = (2666614697675 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G037082F03LogY * q11EdgeS005G037082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G037082F03LogY) * q11EdgeS005G037082F03LogP6) / ((1 : Rat) - (q11EdgeS005G037082F03LogY ^ 2))))) + ((q11EdgeS005G037082F03LogUp - q11EdgeS005G037082F03LogDown) / q11EdgeS005G037082F03LogDown)) + ((q11EdgeS005G037082F03LogK : Rat) * L2.hi))) = q11EdgeS005G037082F03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G037082F03LogValue : QI := ⟨((2666614697153 : Rat) / 1099511627776), ((2666614697675 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G037082F03LogValue_exact : logI q11EdgeS005G037082F03LogArgument = q11EdgeS005G037082F03LogValue := by
  refine q11LogI082_exact q11EdgeS005G037082F03LogArgument q11EdgeS005G037082F03LogK q11EdgeS005G037082F03LogPositive q11EdgeS005G037082F03LogValue q11EdgeS005G037082F03LogK_exact q11EdgeS005G037082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G037082F03LogArgument = N3.frac (7808233996145396303497415990133237827868201) (690670011401458990954349657763480025000000) := by simp only [q11EdgeS005G037082F03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (690670011401458990954349657763480025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 690670011401458990954349657763480025000000 < (7808233996145396303497415990133237827868201 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G037082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G037082F03LogPositive.lo = N3.frac (2666614697153) (1099511627776) := by simp only [q11EdgeS005G037082F03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G037082F03LogPositive.hi = N3.frac (2666614697675) (1099511627776) := by simp only [q11EdgeS005G037082F03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G037082F03LogValue.lo = N3.frac (2666614697153) (1099511627776) := by simp only [q11EdgeS005G037082F03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G037082F03LogValue.hi = N3.frac (2666614697675) (1099511627776) := by simp only [q11EdgeS005G037082F03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (2666614697153 : Int) * 1099511627776 = (2666614697153 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G037082F03LogPositive.lo = q11EdgeS005G037082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2666614697675 : Int) * 1099511627776 = (2666614697675 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G037082F03LogPositive.hi = q11EdgeS005G037082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G037082F03AtanMagnitude : Rat := ((930630960455781542383 : Rat) / 38827446071250000000)
def q11EdgeS005G037082F03AtanReduced : Rat := ((38827446071250000000 : Rat) / 930630960455781542383)
def q11EdgeS005G037082F03AtanRatio : Rat := ((38827446071250000000 : Rat) / 930630960455781542383)
def q11EdgeS005G037082F03AtanDown : Rat := ((11468355945 : Rat) / 274877906944)
def q11EdgeS005G037082F03AtanUp : Rat := ((45873423781 : Rat) / 1099511627776)
def q11EdgeS005G037082F03AtanIndex : Nat := 0
theorem q11EdgeS005G037082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G037082F03AtanArgument = q11EdgeS005G037082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS005G037082F03AtanArgument = N3.frac (930630960455781542383) (38827446071250000000) := by simp only [q11EdgeS005G037082F03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (38827446071250000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 38827446071250000000 ≤ (930630960455781542383 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G037082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G037082F03AtanMagnitude = N3.frac (930630960455781542383) (38827446071250000000) := by simp only [q11EdgeS005G037082F03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (38827446071250000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (38827446071250000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (930630960455781542383 : Int) * 38827446071250000000 = (930630960455781542383 : Int) * 38827446071250000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G037082F03AtanArgument = q11EdgeS005G037082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G037082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS005G037082F03AtanMagnitude = q11EdgeS005G037082F03AtanReduced := by
  have hBridge1 : q11EdgeS005G037082F03AtanMagnitude = N3.frac (930630960455781542383) (38827446071250000000) := by simp only [q11EdgeS005G037082F03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (38827446071250000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 38827446071250000000 < (930630960455781542383 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G037082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (38827446071250000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (930630960455781542383 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (930630960455781542383 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 38827446071250000000 * (930630960455781542383 : Int) = (38827446071250000000 : Int) * 1 * (930630960455781542383 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G037082F03AtanMagnitude) = N3.frac (38827446071250000000) (930630960455781542383) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G037082F03AtanReduced = N3.frac (38827446071250000000) (930630960455781542383) := by simp only [q11EdgeS005G037082F03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (930630960455781542383 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (930630960455781542383 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (38827446071250000000 : Int) * 930630960455781542383 = (38827446071250000000 : Int) * 930630960455781542383 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G037082F03AtanMagnitude) = q11EdgeS005G037082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G037082F03AtanIndex_exact : atIdx q11EdgeS005G037082F03AtanReduced = q11EdgeS005G037082F03AtanIndex := by
  have hBridge1 : q11EdgeS005G037082F03AtanReduced = N3.frac (38827446071250000000) (930630960455781542383) := by simp only [q11EdgeS005G037082F03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (930630960455781542383 : Int) := by decide +kernel
  have hInt11 : 0 < (8 : Int) := by decide +kernel
  have hInt12 : (38827446071250000000 : Int) * 8 < (1 : Int) * 930630960455781542383 := by decide +kernel
  have hBridge13 : q11EdgeS005G037082F03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS005G037082F03AtanIndex]
theorem q11EdgeS005G037082F03AtanRatio_exact : (q11EdgeS005G037082F03AtanReduced - (q11EdgeS005G037082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS005G037082F03AtanReduced * ((q11EdgeS005G037082F03AtanIndex : Rat) / 4)) = q11EdgeS005G037082F03AtanRatio := by
  have hBridge1 : q11EdgeS005G037082F03AtanReduced = N3.frac (38827446071250000000) (930630960455781542383) := by simp only [q11EdgeS005G037082F03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS005G037082F03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS005G037082F03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS005G037082F03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G037082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (930630960455781542383 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (930630960455781542383 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((38827446071250000000 : Int) * 1 - (0 : Int) * 930630960455781542383) * (930630960455781542383 : Int) = (38827446071250000000 : Int) * 930630960455781542383 * 1 := by decide +kernel
  have hBridge16 : (q11EdgeS005G037082F03AtanReduced - ((q11EdgeS005G037082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (38827446071250000000) (930630960455781542383) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (930630960455781542383 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (38827446071250000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 930630960455781542383 * 1 := by decide +kernel
  have hBridge22 : (q11EdgeS005G037082F03AtanReduced * ((q11EdgeS005G037082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G037082F03AtanReduced * ((q11EdgeS005G037082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (930630960455781542383 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (930630960455781542383 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (38827446071250000000 : Int) * 1 * (930630960455781542383 : Int) = (38827446071250000000 : Int) * 930630960455781542383 * (1 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G037082F03AtanReduced - ((q11EdgeS005G037082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G037082F03AtanReduced * ((q11EdgeS005G037082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (38827446071250000000) (930630960455781542383) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G037082F03AtanRatio = N3.frac (38827446071250000000) (930630960455781542383) := by simp only [q11EdgeS005G037082F03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (930630960455781542383 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (930630960455781542383 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (38827446071250000000 : Int) * 930630960455781542383 = (38827446071250000000 : Int) * 930630960455781542383 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G037082F03AtanReduced - ((q11EdgeS005G037082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G037082F03AtanReduced * ((q11EdgeS005G037082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G037082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G037082F03AtanDown_exact : rdn q11EdgeS005G037082F03AtanRatio = q11EdgeS005G037082F03AtanDown := by
  have hBridge1 : q11EdgeS005G037082F03AtanRatio = N3.frac (38827446071250000000) (930630960455781542383) := by simp only [q11EdgeS005G037082F03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (930630960455781542383 : Nat) := by decide +kernel
  have hInt3 : (45873423780 : Int) * 930630960455781542383 ≤ (38827446071250000000 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (38827446071250000000 : Int) * 1099511627776 < ((45873423780 : Int)+1) * 930630960455781542383 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G037082F03AtanRatio) = N3.frac (45873423780) 1099511627776 := root129_rdn_cert (45873423780 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G037082F03AtanDown = N3.frac (11468355945) (274877906944) := by simp only [q11EdgeS005G037082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (45873423780 : Int) * 274877906944 = (11468355945 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G037082F03AtanRatio) = q11EdgeS005G037082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G037082F03AtanUp_exact : rup q11EdgeS005G037082F03AtanRatio = q11EdgeS005G037082F03AtanUp := by
  have hBridge1 : q11EdgeS005G037082F03AtanRatio = N3.frac (38827446071250000000) (930630960455781542383) := by simp only [q11EdgeS005G037082F03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (930630960455781542383 : Nat) := by decide +kernel
  have hInt3 : ((45873423781 : Int)-1) * 930630960455781542383 < (38827446071250000000 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (38827446071250000000 : Int) * 1099511627776 ≤ (45873423781 : Int) * 930630960455781542383 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G037082F03AtanRatio) = N3.frac (45873423781) 1099511627776 := root129_rup_cert (45873423781 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G037082F03AtanUp = N3.frac (45873423781) (1099511627776) := by simp only [q11EdgeS005G037082F03AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (45873423781 : Int) * 1099511627776 = (45873423781 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G037082F03AtanRatio) = q11EdgeS005G037082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G037082F03AtanH0 : Rat := ((189512244816562289835530875674460664972523498425418761987617893810571188784773138303862128080836978804919688408805577 : Rat) / (77 * 2 ^ 380))
def q11EdgeS005G037082F03AtanH1 : Rat := ((2507010479055698103565720588618503312521597757690386760099462187895760006747329567285230389077 : Rat) / (231 * 2 ^ 304))
def q11EdgeS005G037082F03AtanH2 : Rat := ((33173412569300591216633103907147677923582912568478873738915360916540237 : Rat) / (385 * 2 ^ 228))
def q11EdgeS005G037082F03AtanH3 : Rat := ((62713997783462861057489230603792275207271046631 : Rat) / (77 * 2 ^ 152))
def q11EdgeS005G037082F03AtanH4 : Rat := ((829952792292326606023271 : Rat) / (99 * 2 ^ 76))
def q11EdgeS005G037082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G037082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G037082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G037082F03AtanP1 : Rat := ((131523188081216843025 : Rat) / (1 * 2 ^ 76))
def q11EdgeS005G037082F03AtanP2 : Rat := ((17298349003047140234483302990947491150625 : Rat) / (1 * 2 ^ 152))
def q11EdgeS005G037082F03AtanP3 : Rat := ((2275134009422298893494456377238541287731283577297887255640625 : Rat) / (1 * 2 ^ 228))
def q11EdgeS005G037082F03AtanP4 : Rat := ((299232878231221990465353083228914043929936494163915574205588945218012686437890625 : Rat) / (1 * 2 ^ 304))
def q11EdgeS005G037082F03AtanP5 : Rat := ((39356062123688867020932937105448736897439768397057177227099185302238439986202399752197209302744140625 : Rat) / (1 * 2 ^ 380))
def q11EdgeS005G037082F03AtanP6 : Rat := ((5176234760829985230282949469091319789269935314346500961485233477956062471929302190139670438752666170104353070879150390625 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS005G037082F03AtanH6_exact : hsum (-q11EdgeS005G037082F03AtanDown ^ 2) 6 0 = q11EdgeS005G037082F03AtanH6 := by
  have hBridge1 : q11EdgeS005G037082F03AtanDown = N3.frac (11468355945) (274877906944) := by simp only [q11EdgeS005G037082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11468355945 : Int) * (11468355945 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (131523188081216843025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G037082F03AtanDown * q11EdgeS005G037082F03AtanDown) = N3.frac (131523188081216843025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082F03AtanDown ^ 2) = (q11EdgeS005G037082F03AtanDown * q11EdgeS005G037082F03AtanDown) := pow_two q11EdgeS005G037082F03AtanDown
  have hBridge8 : (q11EdgeS005G037082F03AtanDown ^ 2) = N3.frac (131523188081216843025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G037082F03AtanDown ^ 2)) = N3.frac (-131523188081216843025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (131523188081216843025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G037082F03AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G037082F03AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G037082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G037082F03AtanH5_exact : hsum (-q11EdgeS005G037082F03AtanDown ^ 2) 5 1 = q11EdgeS005G037082F03AtanH5 := by
  have hBridge1 : q11EdgeS005G037082F03AtanDown = N3.frac (11468355945) (274877906944) := by simp only [q11EdgeS005G037082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11468355945 : Int) * (11468355945 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (131523188081216843025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G037082F03AtanDown * q11EdgeS005G037082F03AtanDown) = N3.frac (131523188081216843025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082F03AtanDown ^ 2) = (q11EdgeS005G037082F03AtanDown * q11EdgeS005G037082F03AtanDown) := pow_two q11EdgeS005G037082F03AtanDown
  have hBridge8 : (q11EdgeS005G037082F03AtanDown ^ 2) = N3.frac (131523188081216843025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G037082F03AtanDown ^ 2)) = N3.frac (-131523188081216843025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (131523188081216843025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G037082F03AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G037082F03AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G037082F03AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G037082F03AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-131523188081216843025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G037082F03AtanDown ^ 2)) * q11EdgeS005G037082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G037082F03AtanDown ^ 2)) * q11EdgeS005G037082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G037082F03AtanDown ^ 2)) * q11EdgeS005G037082F03AtanH6)) = q11EdgeS005G037082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G037082F03AtanDown ^ 2) 5 0 q11EdgeS005G037082F03AtanH6 q11EdgeS005G037082F03AtanH5 q11EdgeS005G037082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_b02b69edcdcdf84f : q11EdgeS005G037082F03AtanH4 = N3.frac (829952792292326606023271) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS005G037082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082F03AtanH4_exact : hsum (-q11EdgeS005G037082F03AtanDown ^ 2) 4 2 = q11EdgeS005G037082F03AtanH4 := by
  have hBridge1 : q11EdgeS005G037082F03AtanDown = N3.frac (11468355945) (274877906944) := by simp only [q11EdgeS005G037082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11468355945 : Int) * (11468355945 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (131523188081216843025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G037082F03AtanDown * q11EdgeS005G037082F03AtanDown) = N3.frac (131523188081216843025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082F03AtanDown ^ 2) = (q11EdgeS005G037082F03AtanDown * q11EdgeS005G037082F03AtanDown) := pow_two q11EdgeS005G037082F03AtanDown
  have hBridge8 : (q11EdgeS005G037082F03AtanDown ^ 2) = N3.frac (131523188081216843025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G037082F03AtanDown ^ 2)) = N3.frac (-131523188081216843025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (131523188081216843025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G037082F03AtanH4 = N3.frac (829952792292326606023271) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_b02b69edcdcdf84f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G037082F03AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G037082F03AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-131523188081216843025 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-131523188081216843025 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G037082F03AtanDown ^ 2)) * q11EdgeS005G037082F03AtanH5) = N3.frac (-131523188081216843025) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-131523188081216843025 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (829952792292326606023271 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G037082F03AtanDown ^ 2)) * q11EdgeS005G037082F03AtanH5)) = N3.frac (829952792292326606023271) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (829952792292326606023271 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (829952792292326606023271 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G037082F03AtanDown ^ 2)) * q11EdgeS005G037082F03AtanH5)) = q11EdgeS005G037082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G037082F03AtanDown ^ 2) 4 1 q11EdgeS005G037082F03AtanH5 q11EdgeS005G037082F03AtanH4 q11EdgeS005G037082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_2bf73b8c21b5e4c4 : q11EdgeS005G037082F03AtanH3 = N3.frac (62713997783462861057489230603792275207271046631) (((77 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS005G037082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082F03AtanH3_exact : hsum (-q11EdgeS005G037082F03AtanDown ^ 2) 3 3 = q11EdgeS005G037082F03AtanH3 := by
  have hBridge1 : q11EdgeS005G037082F03AtanDown = N3.frac (11468355945) (274877906944) := by simp only [q11EdgeS005G037082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11468355945 : Int) * (11468355945 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (131523188081216843025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G037082F03AtanDown * q11EdgeS005G037082F03AtanDown) = N3.frac (131523188081216843025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082F03AtanDown ^ 2) = (q11EdgeS005G037082F03AtanDown * q11EdgeS005G037082F03AtanDown) := pow_two q11EdgeS005G037082F03AtanDown
  have hBridge8 : (q11EdgeS005G037082F03AtanDown ^ 2) = N3.frac (131523188081216843025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G037082F03AtanDown ^ 2)) = N3.frac (-131523188081216843025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (131523188081216843025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G037082F03AtanH3 = N3.frac (62713997783462861057489230603792275207271046631) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_2bf73b8c21b5e4c4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G037082F03AtanH4 = N3.frac (829952792292326606023271) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_b02b69edcdcdf84f
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-131523188081216843025 : Int) * (829952792292326606023271 : Int) * (((11 * 2 ^ 152 : Nat) : Int) : Int) = (-12128670799910529867907435997930113367114975 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G037082F03AtanDown ^ 2)) * q11EdgeS005G037082F03AtanH4) = N3.frac (-12128670799910529867907435997930113367114975) (((11 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 152 : Nat) : Int) + (-12128670799910529867907435997930113367114975 : Int) * 7) * (((77 * 2 ^ 152 : Nat) : Int) : Int) = (62713997783462861057489230603792275207271046631 : Int) * 7 * ((11 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G037082F03AtanDown ^ 2)) * q11EdgeS005G037082F03AtanH4)) = N3.frac (62713997783462861057489230603792275207271046631) (((77 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (62713997783462861057489230603792275207271046631 : Int) * ((77 * 2 ^ 152 : Nat) : Int) = (62713997783462861057489230603792275207271046631 : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G037082F03AtanDown ^ 2)) * q11EdgeS005G037082F03AtanH4)) = q11EdgeS005G037082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G037082F03AtanDown ^ 2) 3 2 q11EdgeS005G037082F03AtanH4 q11EdgeS005G037082F03AtanH3 q11EdgeS005G037082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_b5264f709890fdeb : q11EdgeS005G037082F03AtanH2 = N3.frac (33173412569300591216633103907147677923582912568478873738915360916540237) (((385 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS005G037082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082F03AtanH2_exact : hsum (-q11EdgeS005G037082F03AtanDown ^ 2) 2 4 = q11EdgeS005G037082F03AtanH2 := by
  have hBridge1 : q11EdgeS005G037082F03AtanDown = N3.frac (11468355945) (274877906944) := by simp only [q11EdgeS005G037082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11468355945 : Int) * (11468355945 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (131523188081216843025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G037082F03AtanDown * q11EdgeS005G037082F03AtanDown) = N3.frac (131523188081216843025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082F03AtanDown ^ 2) = (q11EdgeS005G037082F03AtanDown * q11EdgeS005G037082F03AtanDown) := pow_two q11EdgeS005G037082F03AtanDown
  have hBridge8 : (q11EdgeS005G037082F03AtanDown ^ 2) = N3.frac (131523188081216843025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G037082F03AtanDown ^ 2)) = N3.frac (-131523188081216843025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (131523188081216843025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G037082F03AtanH2 = N3.frac (33173412569300591216633103907147677923582912568478873738915360916540237) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_b5264f709890fdeb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G037082F03AtanH3 = N3.frac (62713997783462861057489230603792275207271046631) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_2bf73b8c21b5e4c4
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-131523188081216843025 : Int) * (62713997783462861057489230603792275207271046631 : Int) * (((77 * 2 ^ 228 : Nat) : Int) : Int) = (-8248344925799402079331736012101413267609872018222311560857382098775 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G037082F03AtanDown ^ 2)) * q11EdgeS005G037082F03AtanH3) = N3.frac (-8248344925799402079331736012101413267609872018222311560857382098775) (((77 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 228 : Nat) : Int) + (-8248344925799402079331736012101413267609872018222311560857382098775 : Int) * 5) * (((385 * 2 ^ 228 : Nat) : Int) : Int) = (33173412569300591216633103907147677923582912568478873738915360916540237 : Int) * 5 * ((77 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G037082F03AtanDown ^ 2)) * q11EdgeS005G037082F03AtanH3)) = N3.frac (33173412569300591216633103907147677923582912568478873738915360916540237) (((385 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (33173412569300591216633103907147677923582912568478873738915360916540237 : Int) * ((385 * 2 ^ 228 : Nat) : Int) = (33173412569300591216633103907147677923582912568478873738915360916540237 : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G037082F03AtanDown ^ 2)) * q11EdgeS005G037082F03AtanH3)) = q11EdgeS005G037082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G037082F03AtanDown ^ 2) 2 3 q11EdgeS005G037082F03AtanH3 q11EdgeS005G037082F03AtanH2 q11EdgeS005G037082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_a81d782f1b1f4355 : q11EdgeS005G037082F03AtanH1 = N3.frac (2507010479055698103565720588618503312521597757690386760099462187895760006747329567285230389077) (((231 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS005G037082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082F03AtanH1_exact : hsum (-q11EdgeS005G037082F03AtanDown ^ 2) 1 5 = q11EdgeS005G037082F03AtanH1 := by
  have hBridge1 : q11EdgeS005G037082F03AtanDown = N3.frac (11468355945) (274877906944) := by simp only [q11EdgeS005G037082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11468355945 : Int) * (11468355945 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (131523188081216843025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G037082F03AtanDown * q11EdgeS005G037082F03AtanDown) = N3.frac (131523188081216843025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082F03AtanDown ^ 2) = (q11EdgeS005G037082F03AtanDown * q11EdgeS005G037082F03AtanDown) := pow_two q11EdgeS005G037082F03AtanDown
  have hBridge8 : (q11EdgeS005G037082F03AtanDown ^ 2) = N3.frac (131523188081216843025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G037082F03AtanDown ^ 2)) = N3.frac (-131523188081216843025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (131523188081216843025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G037082F03AtanH1 = N3.frac (2507010479055698103565720588618503312521597757690386760099462187895760006747329567285230389077) (((231 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_a81d782f1b1f4355
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G037082F03AtanH2 = N3.frac (33173412569300591216633103907147677923582912568478873738915360916540237) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_b5264f709890fdeb
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((77 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-131523188081216843025 : Int) * (33173412569300591216633103907147677923582912568478873738915360916540237 : Int) * (((77 * 2 ^ 304 : Nat) : Int) : Int) = (-872614596129584905668166500616860631270434435348900228087615236279251520367084910905059385 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G037082F03AtanDown ^ 2)) * q11EdgeS005G037082F03AtanH2) = N3.frac (-872614596129584905668166500616860631270434435348900228087615236279251520367084910905059385) (((77 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((231 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 304 : Nat) : Int) + (-872614596129584905668166500616860631270434435348900228087615236279251520367084910905059385 : Int) * 3) * (((231 * 2 ^ 304 : Nat) : Int) : Int) = (2507010479055698103565720588618503312521597757690386760099462187895760006747329567285230389077 : Int) * 3 * ((77 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G037082F03AtanDown ^ 2)) * q11EdgeS005G037082F03AtanH2)) = N3.frac (2507010479055698103565720588618503312521597757690386760099462187895760006747329567285230389077) (((231 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((231 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt31 : (((231 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt32 : (2507010479055698103565720588618503312521597757690386760099462187895760006747329567285230389077 : Int) * ((231 * 2 ^ 304 : Nat) : Int) = (2507010479055698103565720588618503312521597757690386760099462187895760006747329567285230389077 : Int) * ((231 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G037082F03AtanDown ^ 2)) * q11EdgeS005G037082F03AtanH2)) = q11EdgeS005G037082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G037082F03AtanDown ^ 2) 1 4 q11EdgeS005G037082F03AtanH2 q11EdgeS005G037082F03AtanH1 q11EdgeS005G037082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_c14d87761906ee3c : q11EdgeS005G037082F03AtanH0 = N3.frac (189512244816562289835530875674460664972523498425418761987617893810571188784773138303862128080836978804919688408805577) (((77 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS005G037082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082F03AtanH0_exact : hsum (-q11EdgeS005G037082F03AtanDown ^ 2) 0 6 = q11EdgeS005G037082F03AtanH0 := by
  have hBridge1 : q11EdgeS005G037082F03AtanDown = N3.frac (11468355945) (274877906944) := by simp only [q11EdgeS005G037082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11468355945 : Int) * (11468355945 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (131523188081216843025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G037082F03AtanDown * q11EdgeS005G037082F03AtanDown) = N3.frac (131523188081216843025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082F03AtanDown ^ 2) = (q11EdgeS005G037082F03AtanDown * q11EdgeS005G037082F03AtanDown) := pow_two q11EdgeS005G037082F03AtanDown
  have hBridge8 : (q11EdgeS005G037082F03AtanDown ^ 2) = N3.frac (131523188081216843025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G037082F03AtanDown ^ 2)) = N3.frac (-131523188081216843025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (131523188081216843025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G037082F03AtanH0 = N3.frac (189512244816562289835530875674460664972523498425418761987617893810571188784773138303862128080836978804919688408805577) (((77 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_c14d87761906ee3c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G037082F03AtanH1 = N3.frac (2507010479055698103565720588618503312521597757690386760099462187895760006747329567285230389077) (((231 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_a81d782f1b1f4355
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((231 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt22 : (((77 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-131523188081216843025 : Int) * (2507010479055698103565720588618503312521597757690386760099462187895760006747329567285230389077 : Int) * (((77 * 2 ^ 380 : Nat) : Int) : Int) = (-109910003586141373562004807480476464422746813696200101883268197361347240557187763569028270796677716462208794545975 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((231 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G037082F03AtanDown ^ 2)) * q11EdgeS005G037082F03AtanH1) = N3.frac (-109910003586141373562004807480476464422746813696200101883268197361347240557187763569028270796677716462208794545975) (((77 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((77 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 380 : Nat) : Int) + (-109910003586141373562004807480476464422746813696200101883268197361347240557187763569028270796677716462208794545975 : Int) * 1) * (((77 * 2 ^ 380 : Nat) : Int) : Int) = (189512244816562289835530875674460664972523498425418761987617893810571188784773138303862128080836978804919688408805577 : Int) * 1 * ((77 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G037082F03AtanDown ^ 2)) * q11EdgeS005G037082F03AtanH1)) = N3.frac (189512244816562289835530875674460664972523498425418761987617893810571188784773138303862128080836978804919688408805577) (((77 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (189512244816562289835530875674460664972523498425418761987617893810571188784773138303862128080836978804919688408805577 : Int) * ((77 * 2 ^ 380 : Nat) : Int) = (189512244816562289835530875674460664972523498425418761987617893810571188784773138303862128080836978804919688408805577 : Int) * ((77 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G037082F03AtanDown ^ 2)) * q11EdgeS005G037082F03AtanH1)) = q11EdgeS005G037082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G037082F03AtanDown ^ 2) 0 5 q11EdgeS005G037082F03AtanH1 q11EdgeS005G037082F03AtanH0 q11EdgeS005G037082F03AtanH1_exact hBridge33
theorem q11EdgeS005G037082F03AtanP0_exact : (q11EdgeS005G037082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G037082F03AtanP0 := by
  have hBridge1 : q11EdgeS005G037082F03AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G037082F03AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G037082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_5cbe23b65ec92af3 : q11EdgeS005G037082F03AtanP1 = N3.frac (131523188081216843025) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS005G037082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082F03AtanP1_exact : (q11EdgeS005G037082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G037082F03AtanP1 := by
  have hBridge1 : q11EdgeS005G037082F03AtanP1 = N3.frac (131523188081216843025) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_5cbe23b65ec92af3
  have hBridge2 : q11EdgeS005G037082F03AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G037082F03AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G037082F03AtanDown = N3.frac (11468355945) (274877906944) := by simp only [q11EdgeS005G037082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11468355945 : Int) * (11468355945 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (131523188081216843025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G037082F03AtanDown * q11EdgeS005G037082F03AtanDown) = N3.frac (131523188081216843025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G037082F03AtanDown ^ 2) = (q11EdgeS005G037082F03AtanDown * q11EdgeS005G037082F03AtanDown) := pow_two q11EdgeS005G037082F03AtanDown
  have hBridge10 : (q11EdgeS005G037082F03AtanDown ^ 2) = N3.frac (131523188081216843025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (131523188081216843025 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (131523188081216843025 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G037082F03AtanP0 * (q11EdgeS005G037082F03AtanDown ^ 2)) = N3.frac (131523188081216843025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (131523188081216843025 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (131523188081216843025 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G037082F03AtanP0 * (q11EdgeS005G037082F03AtanDown ^ 2)) = q11EdgeS005G037082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G037082F03AtanDown ^ 2) 0 q11EdgeS005G037082F03AtanP0 q11EdgeS005G037082F03AtanP1 q11EdgeS005G037082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_babcde0fa226d36d : q11EdgeS005G037082F03AtanP2 = N3.frac (17298349003047140234483302990947491150625) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS005G037082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082F03AtanP2_exact : (q11EdgeS005G037082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G037082F03AtanP2 := by
  have hBridge1 : q11EdgeS005G037082F03AtanP2 = N3.frac (17298349003047140234483302990947491150625) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_babcde0fa226d36d
  have hBridge2 : q11EdgeS005G037082F03AtanP1 = N3.frac (131523188081216843025) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_5cbe23b65ec92af3
  have hBridge3 : q11EdgeS005G037082F03AtanDown = N3.frac (11468355945) (274877906944) := by simp only [q11EdgeS005G037082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11468355945 : Int) * (11468355945 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (131523188081216843025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G037082F03AtanDown * q11EdgeS005G037082F03AtanDown) = N3.frac (131523188081216843025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G037082F03AtanDown ^ 2) = (q11EdgeS005G037082F03AtanDown * q11EdgeS005G037082F03AtanDown) := pow_two q11EdgeS005G037082F03AtanDown
  have hBridge10 : (q11EdgeS005G037082F03AtanDown ^ 2) = N3.frac (131523188081216843025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (131523188081216843025 : Int) * (131523188081216843025 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (17298349003047140234483302990947491150625 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G037082F03AtanP1 * (q11EdgeS005G037082F03AtanDown ^ 2)) = N3.frac (17298349003047140234483302990947491150625) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (17298349003047140234483302990947491150625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (17298349003047140234483302990947491150625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G037082F03AtanP1 * (q11EdgeS005G037082F03AtanDown ^ 2)) = q11EdgeS005G037082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G037082F03AtanDown ^ 2) 1 q11EdgeS005G037082F03AtanP1 q11EdgeS005G037082F03AtanP2 q11EdgeS005G037082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_d1830370a6e71915 : q11EdgeS005G037082F03AtanP3 = N3.frac (2275134009422298893494456377238541287731283577297887255640625) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS005G037082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082F03AtanP3_exact : (q11EdgeS005G037082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G037082F03AtanP3 := by
  have hBridge1 : q11EdgeS005G037082F03AtanP3 = N3.frac (2275134009422298893494456377238541287731283577297887255640625) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_d1830370a6e71915
  have hBridge2 : q11EdgeS005G037082F03AtanP2 = N3.frac (17298349003047140234483302990947491150625) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_babcde0fa226d36d
  have hBridge3 : q11EdgeS005G037082F03AtanDown = N3.frac (11468355945) (274877906944) := by simp only [q11EdgeS005G037082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11468355945 : Int) * (11468355945 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (131523188081216843025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G037082F03AtanDown * q11EdgeS005G037082F03AtanDown) = N3.frac (131523188081216843025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G037082F03AtanDown ^ 2) = (q11EdgeS005G037082F03AtanDown * q11EdgeS005G037082F03AtanDown) := pow_two q11EdgeS005G037082F03AtanDown
  have hBridge10 : (q11EdgeS005G037082F03AtanDown ^ 2) = N3.frac (131523188081216843025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (17298349003047140234483302990947491150625 : Int) * (131523188081216843025 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (2275134009422298893494456377238541287731283577297887255640625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G037082F03AtanP2 * (q11EdgeS005G037082F03AtanDown ^ 2)) = N3.frac (2275134009422298893494456377238541287731283577297887255640625) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2275134009422298893494456377238541287731283577297887255640625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (2275134009422298893494456377238541287731283577297887255640625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G037082F03AtanP2 * (q11EdgeS005G037082F03AtanDown ^ 2)) = q11EdgeS005G037082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G037082F03AtanDown ^ 2) 2 q11EdgeS005G037082F03AtanP2 q11EdgeS005G037082F03AtanP3 q11EdgeS005G037082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_9dd03c715dd42ddb : q11EdgeS005G037082F03AtanP4 = N3.frac (299232878231221990465353083228914043929936494163915574205588945218012686437890625) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS005G037082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082F03AtanP4_exact : (q11EdgeS005G037082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G037082F03AtanP4 := by
  have hBridge1 : q11EdgeS005G037082F03AtanP4 = N3.frac (299232878231221990465353083228914043929936494163915574205588945218012686437890625) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_9dd03c715dd42ddb
  have hBridge2 : q11EdgeS005G037082F03AtanP3 = N3.frac (2275134009422298893494456377238541287731283577297887255640625) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_d1830370a6e71915
  have hBridge3 : q11EdgeS005G037082F03AtanDown = N3.frac (11468355945) (274877906944) := by simp only [q11EdgeS005G037082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11468355945 : Int) * (11468355945 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (131523188081216843025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G037082F03AtanDown * q11EdgeS005G037082F03AtanDown) = N3.frac (131523188081216843025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G037082F03AtanDown ^ 2) = (q11EdgeS005G037082F03AtanDown * q11EdgeS005G037082F03AtanDown) := pow_two q11EdgeS005G037082F03AtanDown
  have hBridge10 : (q11EdgeS005G037082F03AtanDown ^ 2) = N3.frac (131523188081216843025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2275134009422298893494456377238541287731283577297887255640625 : Int) * (131523188081216843025 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (299232878231221990465353083228914043929936494163915574205588945218012686437890625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G037082F03AtanP3 * (q11EdgeS005G037082F03AtanDown ^ 2)) = N3.frac (299232878231221990465353083228914043929936494163915574205588945218012686437890625) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (299232878231221990465353083228914043929936494163915574205588945218012686437890625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (299232878231221990465353083228914043929936494163915574205588945218012686437890625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G037082F03AtanP3 * (q11EdgeS005G037082F03AtanDown ^ 2)) = q11EdgeS005G037082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G037082F03AtanDown ^ 2) 3 q11EdgeS005G037082F03AtanP3 q11EdgeS005G037082F03AtanP4 q11EdgeS005G037082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_904bbb7f5d11cdb3 : q11EdgeS005G037082F03AtanP5 = N3.frac (39356062123688867020932937105448736897439768397057177227099185302238439986202399752197209302744140625) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS005G037082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082F03AtanP5_exact : (q11EdgeS005G037082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G037082F03AtanP5 := by
  have hBridge1 : q11EdgeS005G037082F03AtanP5 = N3.frac (39356062123688867020932937105448736897439768397057177227099185302238439986202399752197209302744140625) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_904bbb7f5d11cdb3
  have hBridge2 : q11EdgeS005G037082F03AtanP4 = N3.frac (299232878231221990465353083228914043929936494163915574205588945218012686437890625) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_9dd03c715dd42ddb
  have hBridge3 : q11EdgeS005G037082F03AtanDown = N3.frac (11468355945) (274877906944) := by simp only [q11EdgeS005G037082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11468355945 : Int) * (11468355945 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (131523188081216843025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G037082F03AtanDown * q11EdgeS005G037082F03AtanDown) = N3.frac (131523188081216843025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G037082F03AtanDown ^ 2) = (q11EdgeS005G037082F03AtanDown * q11EdgeS005G037082F03AtanDown) := pow_two q11EdgeS005G037082F03AtanDown
  have hBridge10 : (q11EdgeS005G037082F03AtanDown ^ 2) = N3.frac (131523188081216843025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (299232878231221990465353083228914043929936494163915574205588945218012686437890625 : Int) * (131523188081216843025 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (39356062123688867020932937105448736897439768397057177227099185302238439986202399752197209302744140625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G037082F03AtanP4 * (q11EdgeS005G037082F03AtanDown ^ 2)) = N3.frac (39356062123688867020932937105448736897439768397057177227099185302238439986202399752197209302744140625) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (39356062123688867020932937105448736897439768397057177227099185302238439986202399752197209302744140625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (39356062123688867020932937105448736897439768397057177227099185302238439986202399752197209302744140625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G037082F03AtanP4 * (q11EdgeS005G037082F03AtanDown ^ 2)) = q11EdgeS005G037082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G037082F03AtanDown ^ 2) 4 q11EdgeS005G037082F03AtanP4 q11EdgeS005G037082F03AtanP5 q11EdgeS005G037082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_1bb4d6e2380892ff : q11EdgeS005G037082F03AtanP6 = N3.frac (5176234760829985230282949469091319789269935314346500961485233477956062471929302190139670438752666170104353070879150390625) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS005G037082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082F03AtanP6_exact : (q11EdgeS005G037082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G037082F03AtanP6 := by
  have hBridge1 : q11EdgeS005G037082F03AtanP6 = N3.frac (5176234760829985230282949469091319789269935314346500961485233477956062471929302190139670438752666170104353070879150390625) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_1bb4d6e2380892ff
  have hBridge2 : q11EdgeS005G037082F03AtanP5 = N3.frac (39356062123688867020932937105448736897439768397057177227099185302238439986202399752197209302744140625) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_904bbb7f5d11cdb3
  have hBridge3 : q11EdgeS005G037082F03AtanDown = N3.frac (11468355945) (274877906944) := by simp only [q11EdgeS005G037082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11468355945 : Int) * (11468355945 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (131523188081216843025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G037082F03AtanDown * q11EdgeS005G037082F03AtanDown) = N3.frac (131523188081216843025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G037082F03AtanDown ^ 2) = (q11EdgeS005G037082F03AtanDown * q11EdgeS005G037082F03AtanDown) := pow_two q11EdgeS005G037082F03AtanDown
  have hBridge10 : (q11EdgeS005G037082F03AtanDown ^ 2) = N3.frac (131523188081216843025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (39356062123688867020932937105448736897439768397057177227099185302238439986202399752197209302744140625 : Int) * (131523188081216843025 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (5176234760829985230282949469091319789269935314346500961485233477956062471929302190139670438752666170104353070879150390625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G037082F03AtanP5 * (q11EdgeS005G037082F03AtanDown ^ 2)) = N3.frac (5176234760829985230282949469091319789269935314346500961485233477956062471929302190139670438752666170104353070879150390625) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5176234760829985230282949469091319789269935314346500961485233477956062471929302190139670438752666170104353070879150390625 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (5176234760829985230282949469091319789269935314346500961485233477956062471929302190139670438752666170104353070879150390625 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G037082F03AtanP5 * (q11EdgeS005G037082F03AtanDown ^ 2)) = q11EdgeS005G037082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G037082F03AtanDown ^ 2) 5 q11EdgeS005G037082F03AtanP5 q11EdgeS005G037082F03AtanP6 q11EdgeS005G037082F03AtanP5_exact hBridge19
def q11EdgeS005G037082F03AtanSeries : QI := ⟨((2134820981402418241307318491185674620650177962781751762239380846963674695607933593769652860648301576021416294240333338867636571057471961170574707360395 : Rat) / (1001 * 2 ^ 494)), ((2134820981448982446482479265602179495575274351972740224558634711473423349834240650664436652014509171860773561222342237355382784343176178755797093088629 : Rat) / (1001 * 2 ^ 494))⟩
def q11EdgeS005G037082F03AtanShifted : QI := ⟨((2134820981402418241307318491185674620650177962781751762239380846963674695607933593769652860648301576021416294240333338867636571057471961170574707360395 : Rat) / (1001 * 2 ^ 494)), ((2134820981448982446482479265602179495575274351972740224558634711473423349834240650664436652014509171860773561222342237355382784343176178755797093088629 : Rat) / (1001 * 2 ^ 494))⟩
def q11EdgeS005G037082F03AtanPositive : QI := ⟨((7465993210939298068611494236314287040698446764073033257727787074038807295902715903261386087179087503085790091211868170252071146689818089513458877526750098381931556507 : Rat) / (95462799072265625 * 2 ^ 494)), ((7465993210943738777289849467532590038726579356722560740930716184519755763666747082419160702911582516383749704861325445836047572671851562887192882405180364154619810149 : Rat) / (95462799072265625 * 2 ^ 494))⟩
def q11EdgeS005G037082F03AtanValue : QI := ⟨((420315497961 : Rat) / 274877906944), ((840630995923 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_b771a4d2c343c69c : q11EdgeS005G037082F03AtanSeries.lo = N3.frac (2134820981402418241307318491185674620650177962781751762239380846963674695607933593769652860648301576021416294240333338867636571057471961170574707360395) (((1001 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G037082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_fdada1d2be58eda5 : q11EdgeS005G037082F03AtanSeries.hi = N3.frac (2134820981448982446482479265602179495575274351972740224558634711473423349834240650664436652014509171860773561222342237355382784343176178755797093088629) (((1001 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G037082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082F03AtanSeries_exact : atser q11EdgeS005G037082F03AtanRatio = q11EdgeS005G037082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G037082F03AtanRatio q11EdgeS005G037082F03AtanDown q11EdgeS005G037082F03AtanUp q11EdgeS005G037082F03AtanH0 q11EdgeS005G037082F03AtanP6 q11EdgeS005G037082F03AtanSeries
    q11EdgeS005G037082F03AtanDown_exact q11EdgeS005G037082F03AtanUp_exact q11EdgeS005G037082F03AtanH0_exact q11EdgeS005G037082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G037082F03AtanDown = N3.frac (11468355945) (274877906944) := by simp only [q11EdgeS005G037082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G037082F03AtanUp = N3.frac (45873423781) (1099511627776) := by simp only [q11EdgeS005G037082F03AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G037082F03AtanH0 = N3.frac (189512244816562289835530875674460664972523498425418761987617893810571188784773138303862128080836978804919688408805577) (((77 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_c14d87761906ee3c
  have hBridge7 : q11EdgeS005G037082F03AtanP6 = N3.frac (5176234760829985230282949469091319789269935314346500961485233477956062471929302190139670438752666170104353070879150390625) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_1bb4d6e2380892ff
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (274877906944 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 274877906944 ≤ (11468355945 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G037082F03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((77 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : (((77 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt15 : (11468355945 : Int) * (189512244816562289835530875674460664972523498425418761987617893810571188784773138303862128080836978804919688408805577 : Int) * (((77 * 2 ^ 418 : Nat) : Int) : Int) = (2173393879492317571098123590272256851806293124819349398155237688870842796745570346143404453036218206453239703810673029337105265 : Int) * 274877906944 * ((77 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G037082F03AtanDown * q11EdgeS005G037082F03AtanH0) = N3.frac (2173393879492317571098123590272256851806293124819349398155237688870842796745570346143404453036218206453239703810673029337105265) (((77 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (11468355945 : Int) * (5176234760829985230282949469091319789269935314346500961485233477956062471929302190139670438752666170104353070879150390625 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (59362902692080214249977657575988031053170009872051138091597393386630435498741808391989809856609897456516638810795910758873291015625 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G037082F03AtanDown * q11EdgeS005G037082F03AtanP6) = N3.frac (59362902692080214249977657575988031053170009872051138091597393386630435498741808391989809856609897456516638810795910758873291015625) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (59362902692080214249977657575988031053170009872051138091597393386630435498741808391989809856609897456516638810795910758873291015625 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (59362902692080214249977657575988031053170009872051138091597393386630435498741808391989809856609897456516638810795910758873291015625 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G037082F03AtanDown * q11EdgeS005G037082F03AtanP6) / (13 : Rat)) = N3.frac (59362902692080214249977657575988031053170009872051138091597393386630435498741808391989809856609897456516638810795910758873291015625) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((77 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : ((2173393879492317571098123590272256851806293124819349398155237688870842796745570346143404453036218206453239703810673029337105265 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (59362902692080214249977657575988031053170009872051138091597393386630435498741808391989809856609897456516638810795910758873291015625 : Int) * ((77 * 2 ^ 418 : Nat) : Int)) * (((1001 * 2 ^ 494 : Nat) : Int) : Int) = (2134820981402418241307318491185674620650177962781751762239380846963674695607933593769652860648301576021416294240333338867636571057471961170574707360395 : Int) * ((77 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G037082F03AtanDown * q11EdgeS005G037082F03AtanH0) - ((q11EdgeS005G037082F03AtanDown * q11EdgeS005G037082F03AtanP6) / (13 : Rat))) = N3.frac (2134820981402418241307318491185674620650177962781751762239380846963674695607933593769652860648301576021416294240333338867636571057471961170574707360395) (((1001 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((77 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt37 : ((2173393879492317571098123590272256851806293124819349398155237688870842796745570346143404453036218206453239703810673029337105265 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (59362902692080214249977657575988031053170009872051138091597393386630435498741808391989809856609897456516638810795910758873291015625 : Int) * ((77 * 2 ^ 418 : Nat) : Int)) * (((1001 * 2 ^ 494 : Nat) : Int) : Int) = (2134820981402418250449205505766027615146737229483908544427562367259549961713932175310739927454540068387847012158257547171198947920042218037061523766645 : Int) * ((77 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G037082F03AtanDown * q11EdgeS005G037082F03AtanH0) + ((q11EdgeS005G037082F03AtanDown * q11EdgeS005G037082F03AtanP6) / (13 : Rat))) = N3.frac (2134820981402418250449205505766027615146737229483908544427562367259549961713932175310739927454540068387847012158257547171198947920042218037061523766645) (((1001 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((45873423781 : Int) * 274877906944 - (11468355945 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := by decide +kernel
  have hBridge43 : (q11EdgeS005G037082F03AtanUp - q11EdgeS005G037082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt47 : ((2134820981402418250449205505766027615146737229483908544427562367259549961713932175310739927454540068387847012158257547171198947920042218037061523766645 : Int) * 1099511627776 + (1 : Int) * ((1001 * 2 ^ 494 : Nat) : Int)) * (((1001 * 2 ^ 494 : Nat) : Int) : Int) = (2134820981448982446482479265602179495575274351972740224558634711473423349834240650664436652014509171860773561222342237355382784343176178755797093088629 : Int) * ((1001 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G037082F03AtanDown * q11EdgeS005G037082F03AtanH0) + ((q11EdgeS005G037082F03AtanDown * q11EdgeS005G037082F03AtanP6) / (13 : Rat))) + (q11EdgeS005G037082F03AtanUp - q11EdgeS005G037082F03AtanDown)) = N3.frac (2134820981448982446482479265602179495575274351972740224558634711473423349834240650664436652014509171860773561222342237355382784343176178755797093088629) (((1001 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G037082F03AtanSeries.lo = N3.frac (2134820981402418241307318491185674620650177962781751762239380846963674695607933593769652860648301576021416294240333338867636571057471961170574707360395) (((1001 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b771a4d2c343c69c
  have hBridge52 : q11EdgeS005G037082F03AtanSeries.hi = N3.frac (2134820981448982446482479265602179495575274351972740224558634711473423349834240650664436652014509171860773561222342237355382784343176178755797093088629) (((1001 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_fdada1d2be58eda5
  have hInt53 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt54 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt55 : (2134820981402418241307318491185674620650177962781751762239380846963674695607933593769652860648301576021416294240333338867636571057471961170574707360395 : Int) * ((1001 * 2 ^ 494 : Nat) : Int) = (2134820981402418241307318491185674620650177962781751762239380846963674695607933593769652860648301576021416294240333338867636571057471961170574707360395 : Int) * ((1001 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G037082F03AtanDown * q11EdgeS005G037082F03AtanH0) - ((q11EdgeS005G037082F03AtanDown * q11EdgeS005G037082F03AtanP6) / (13 : Rat))) = q11EdgeS005G037082F03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt58 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt59 : (2134820981448982446482479265602179495575274351972740224558634711473423349834240650664436652014509171860773561222342237355382784343176178755797093088629 : Int) * ((1001 * 2 ^ 494 : Nat) : Int) = (2134820981448982446482479265602179495575274351972740224558634711473423349834240650664436652014509171860773561222342237355382784343176178755797093088629 : Int) * ((1001 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G037082F03AtanDown * q11EdgeS005G037082F03AtanH0) + ((q11EdgeS005G037082F03AtanDown * q11EdgeS005G037082F03AtanP6) / (13 : Rat))) + (q11EdgeS005G037082F03AtanUp - q11EdgeS005G037082F03AtanDown)) = q11EdgeS005G037082F03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_595ed7c049166485 : q11EdgeS005G037082F03AtanShifted.lo = N3.frac (2134820981402418241307318491185674620650177962781751762239380846963674695607933593769652860648301576021416294240333338867636571057471961170574707360395) (((1001 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G037082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_53db6023bc0f29db : q11EdgeS005G037082F03AtanShifted.hi = N3.frac (2134820981448982446482479265602179495575274351972740224558634711473423349834240650664436652014509171860773561222342237355382784343176178755797093088629) (((1001 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G037082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082F03AtanShifted_exact : atanS q11EdgeS005G037082F03AtanReduced = q11EdgeS005G037082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G037082F03AtanReduced q11EdgeS005G037082F03AtanRatio q11EdgeS005G037082F03AtanIndex q11EdgeS005G037082F03AtanSeries q11EdgeS005G037082F03AtanShifted
    q11EdgeS005G037082F03AtanIndex_exact q11EdgeS005G037082F03AtanRatio_exact q11EdgeS005G037082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G037082F03AtanSeries.lo = N3.frac (2134820981402418241307318491185674620650177962781751762239380846963674695607933593769652860648301576021416294240333338867636571057471961170574707360395) (((1001 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b771a4d2c343c69c
  have hBridge5 : q11EdgeS005G037082F03AtanSeries.hi = N3.frac (2134820981448982446482479265602179495575274351972740224558634711473423349834240650664436652014509171860773561222342237355382784343176178755797093088629) (((1001 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_fdada1d2be58eda5
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt8 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt9 : ((0 : Int) * ((1001 * 2 ^ 494 : Nat) : Int) + (2134820981402418241307318491185674620650177962781751762239380846963674695607933593769652860648301576021416294240333338867636571057471961170574707360395 : Int) * 1) * (((1001 * 2 ^ 494 : Nat) : Int) : Int) = (2134820981402418241307318491185674620650177962781751762239380846963674695607933593769652860648301576021416294240333338867636571057471961170574707360395 : Int) * 1 * ((1001 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS005G037082F03AtanSeries.lo) = N3.frac (2134820981402418241307318491185674620650177962781751762239380846963674695607933593769652860648301576021416294240333338867636571057471961170574707360395) (((1001 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt13 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt14 : ((0 : Int) * ((1001 * 2 ^ 494 : Nat) : Int) + (2134820981448982446482479265602179495575274351972740224558634711473423349834240650664436652014509171860773561222342237355382784343176178755797093088629 : Int) * 1) * (((1001 * 2 ^ 494 : Nat) : Int) : Int) = (2134820981448982446482479265602179495575274351972740224558634711473423349834240650664436652014509171860773561222342237355382784343176178755797093088629 : Int) * 1 * ((1001 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS005G037082F03AtanSeries.hi) = N3.frac (2134820981448982446482479265602179495575274351972740224558634711473423349834240650664436652014509171860773561222342237355382784343176178755797093088629) (((1001 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS005G037082F03AtanShifted.lo = N3.frac (2134820981402418241307318491185674620650177962781751762239380846963674695607933593769652860648301576021416294240333338867636571057471961170574707360395) (((1001 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_595ed7c049166485
  have hBridge17 : q11EdgeS005G037082F03AtanShifted.hi = N3.frac (2134820981448982446482479265602179495575274351972740224558634711473423349834240650664436652014509171860773561222342237355382784343176178755797093088629) (((1001 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_53db6023bc0f29db
  have hInt18 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt19 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt20 : (2134820981402418241307318491185674620650177962781751762239380846963674695607933593769652860648301576021416294240333338867636571057471961170574707360395 : Int) * ((1001 * 2 ^ 494 : Nat) : Int) = (2134820981402418241307318491185674620650177962781751762239380846963674695607933593769652860648301576021416294240333338867636571057471961170574707360395 : Int) * ((1001 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS005G037082F03AtanSeries.lo) = q11EdgeS005G037082F03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt23 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt24 : (2134820981448982446482479265602179495575274351972740224558634711473423349834240650664436652014509171860773561222342237355382784343176178755797093088629 : Int) * ((1001 * 2 ^ 494 : Nat) : Int) = (2134820981448982446482479265602179495575274351972740224558634711473423349834240650664436652014509171860773561222342237355382784343176178755797093088629 : Int) * ((1001 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS005G037082F03AtanSeries.hi) = q11EdgeS005G037082F03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS005G037082F03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_846871a040e28eef : q11EdgeS005G037082F03AtanPositive.lo = N3.frac (7465993210939298068611494236314287040698446764073033257727787074038807295902715903261386087179087503085790091211868170252071146689818089513458877526750098381931556507) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G037082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ed2b27e7b831ecf0 : q11EdgeS005G037082F03AtanPositive.hi = N3.frac (7465993210943738777289849467532590038726579356722560740930716184519755763666747082419160702911582516383749704861325445836047572671851562887192882405180364154619810149) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G037082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082F03AtanPositive_exact : atanP q11EdgeS005G037082F03AtanMagnitude = q11EdgeS005G037082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G037082F03AtanMagnitude q11EdgeS005G037082F03AtanReduced q11EdgeS005G037082F03AtanShifted q11EdgeS005G037082F03AtanPositive
    q11EdgeS005G037082F03AtanReduced_exact q11EdgeS005G037082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G037082F03AtanMagnitude = N3.frac (930630960455781542383) (38827446071250000000) := by simp only [q11EdgeS005G037082F03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (38827446071250000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 38827446071250000000 < (930630960455781542383 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G037082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G037082F03AtanShifted.lo = N3.frac (2134820981402418241307318491185674620650177962781751762239380846963674695607933593769652860648301576021416294240333338867636571057471961170574707360395) (((1001 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_595ed7c049166485
  have hBridge24 : q11EdgeS005G037082F03AtanShifted.hi = N3.frac (2134820981448982446482479265602179495575274351972740224558634711473423349834240650664436652014509171860773561222342237355382784343176178755797093088629) (((1001 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_53db6023bc0f29db
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((1001 * 2 ^ 494 : Nat) : Int) - (2134820981448982446482479265602179495575274351972740224558634711473423349834240650664436652014509171860773561222342237355382784343176178755797093088629 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) = (7465993210939298068611494236314287040698446764073033257727787074038807295902715903261386087179087503085790091211868170252071146689818089513458877526750098381931556507 : Int) * 100000000000000000000 * ((1001 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G037082F03AtanShifted.hi) = N3.frac (7465993210939298068611494236314287040698446764073033257727787074038807295902715903261386087179087503085790091211868170252071146689818089513458877526750098381931556507) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt42 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((1001 * 2 ^ 494 : Nat) : Int) - (2134820981402418241307318491185674620650177962781751762239380846963674695607933593769652860648301576021416294240333338867636571057471961170574707360395 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) = (7465993210943738777289849467532590038726579356722560740930716184519755763666747082419160702911582516383749704861325445836047572671851562887192882405180364154619810149 : Int) * 200000000000000000000 * ((1001 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G037082F03AtanShifted.lo) = N3.frac (7465993210943738777289849467532590038726579356722560740930716184519755763666747082419160702911582516383749704861325445836047572671851562887192882405180364154619810149) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G037082F03AtanPositive.lo = N3.frac (7465993210939298068611494236314287040698446764073033257727787074038807295902715903261386087179087503085790091211868170252071146689818089513458877526750098381931556507) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_846871a040e28eef
  have hBridge46 : q11EdgeS005G037082F03AtanPositive.hi = N3.frac (7465993210943738777289849467532590038726579356722560740930716184519755763666747082419160702911582516383749704861325445836047572671851562887192882405180364154619810149) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_ed2b27e7b831ecf0
  have hInt47 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (7465993210939298068611494236314287040698446764073033257727787074038807295902715903261386087179087503085790091211868170252071146689818089513458877526750098381931556507 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) = (7465993210939298068611494236314287040698446764073033257727787074038807295902715903261386087179087503085790091211868170252071146689818089513458877526750098381931556507 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G037082F03AtanShifted.hi) = q11EdgeS005G037082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (7465993210943738777289849467532590038726579356722560740930716184519755763666747082419160702911582516383749704861325445836047572671851562887192882405180364154619810149 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) = (7465993210943738777289849467532590038726579356722560740930716184519755763666747082419160702911582516383749704861325445836047572671851562887192882405180364154619810149 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G037082F03AtanShifted.lo) = q11EdgeS005G037082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G037082F03AtanValue_exact : atanI q11EdgeS005G037082F03AtanArgument = q11EdgeS005G037082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G037082F03AtanArgument q11EdgeS005G037082F03AtanMagnitude q11EdgeS005G037082F03AtanPositive q11EdgeS005G037082F03AtanValue
    q11EdgeS005G037082F03AtanMagnitude_exact q11EdgeS005G037082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G037082F03AtanArgument = N3.frac (930630960455781542383) (38827446071250000000) := by simp only [q11EdgeS005G037082F03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (38827446071250000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 38827446071250000000 ≤ (930630960455781542383 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G037082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G037082F03AtanPositive.lo = N3.frac (7465993210939298068611494236314287040698446764073033257727787074038807295902715903261386087179087503085790091211868170252071146689818089513458877526750098381931556507) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_846871a040e28eef
  have hBridge10 : q11EdgeS005G037082F03AtanPositive.hi = N3.frac (7465993210943738777289849467532590038726579356722560740930716184519755763666747082419160702911582516383749704861325445836047572671851562887192882405180364154619810149) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_ed2b27e7b831ecf0
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1681261991844 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) ≤ (7465993210939298068611494236314287040698446764073033257727787074038807295902715903261386087179087503085790091211868170252071146689818089513458877526750098381931556507 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2362332010886121021658169365473573913827033362995320182375669847967637689055046062053604087786015037504276101823552373864247107150009253641491485485709442032894738432 rfl
  have hInt13 : (7465993210939298068611494236314287040698446764073033257727787074038807295902715903261386087179087503085790091211868170252071146689818089513458877526750098381931556507 : Int) * 1099511627776 < ((1681261991844 : Int)+1) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2520277831092485577737110051749800261257883419516611258264980334196420296192743603165812176536727873637890707633522672258164492310877580095377992914290557967105261567 rfl
  have hBridge14 : (rdn q11EdgeS005G037082F03AtanPositive.lo) = N3.frac (1681261991844) 1099511627776 := root129_rdn_cert (1681261991844 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1681261991846 : Int)-1) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) < (7465993210943738777289849467532590038726579356722560740930716184519755763666747082419160702911582516383749704861325445836047572671851562887192882405180364154619810149 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2362332996324884317464070914543184924383212314184473137778411693406564563188708866602678472505613029584946228670618442058239147362552527031008518518469607343075098623 rfl
  have hInt17 : (7465993210943738777289849467532590038726579356722560740930716184519755763666747082419160702911582516383749704861325445836047572671851562887192882405180364154619810149 : Int) * 1099511627776 ≤ (1681261991846 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2520276845653722281931208502680189250701704468327458302862238488757493422059080798616737791817129881557220580786456604064172452098334306705860959881530392656924901376 rfl
  have hBridge18 : (rup q11EdgeS005G037082F03AtanPositive.hi) = N3.frac (1681261991846) 1099511627776 := root129_rup_cert (1681261991846 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G037082F03AtanValue.lo = N3.frac (420315497961) (274877906944) := by simp only [q11EdgeS005G037082F03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G037082F03AtanValue.hi = N3.frac (840630995923) (549755813888) := by simp only [q11EdgeS005G037082F03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1681261991844 : Int) * 274877906944 = (420315497961 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G037082F03AtanPositive.lo) = q11EdgeS005G037082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1681261991846 : Int) * 549755813888 = (840630995923 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G037082F03AtanPositive.hi) = q11EdgeS005G037082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G037082F03 : EV := ⟨⟨((15954102121 : Rat) / 17179869184), ((510531268311 : Rat) / 549755813888)⟩, ⟨((2666614697153 : Rat) / 2199023255552), ((2666614697675 : Rat) / 2199023255552)⟩, ⟨((420315497961 : Rat) / 274877906944), ((840630995923 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS005G037082F03AtU_exact : edge q11EdgeS005G037082F03U q11EdgeS005G037082Y = q11EdgeS005G037082F03 := by
  refine q11Edge082_exact q11EdgeS005G037082F03U q11EdgeS005G037082Y q11EdgeS005G037082F03LogArgument q11EdgeS005G037082F03AtanArgument q11EdgeS005G037082F03LogValue q11EdgeS005G037082F03AtanValue q11EdgeS005G037082F03
    q11EdgeS005G037082F03LogArgument_exact q11EdgeS005G037082F03AtanArgument_exact q11EdgeS005G037082F03LogValue_exact q11EdgeS005G037082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G037082F03U = N3.frac (2791892881367344627149) (831065587905948005000) := by simp only [q11EdgeS005G037082F03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G037082Y = N3.frac (23296467642750000) (166213117581189601) := by simp only [q11EdgeS005G037082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt17 : 0 < (831065587905948005000 : Int) := by decide +kernel
  have hInt18 : (0 : Int) * 831065587905948005000 ≤ (2791892881367344627149 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G037082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (166213117581189601 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 166213117581189601 ≤ (23296467642750000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G037082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G037082F03LogValue.lo = N3.frac (2666614697153) (1099511627776) := by simp only [q11EdgeS005G037082F03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G037082F03LogValue.hi = N3.frac (2666614697675) (1099511627776) := by simp only [q11EdgeS005G037082F03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (2666614697153 : Int) * (2199023255552 : Int) = (2666614697153 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082F03LogValue.lo) = N3.frac (2666614697153) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (2666614697675 : Int) * (2199023255552 : Int) = (2666614697675 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082F03LogValue.hi) = N3.frac (2666614697675) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G037082F03AtanValue.lo = N3.frac (420315497961) (274877906944) := by simp only [q11EdgeS005G037082F03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G037082F03AtanValue.hi = N3.frac (840630995923) (549755813888) := by simp only [q11EdgeS005G037082F03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((2666614697153 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (467591441601 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082F03LogValue.lo) - (1 : Rat)) = N3.frac (467591441601) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (831065587905948005000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (1827532554694174620339939573760000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (2791892881367344627149 : Int) * (467591441601 : Int) * (1827532554694174620339939573760000 : Int) = (1305465217194126346253982752625549 : Int) * 831065587905948005000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G037082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082F03LogValue.lo) - (1 : Rat))) = N3.frac (1305465217194126346253982752625549) (1827532554694174620339939573760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (166213117581189601 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (2855519616709647844281155584 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (23296467642750000 : Int) * (420315497961 : Int) * (2855519616709647844281155584 : Int) = (611991649874674381339546875 : Int) * 166213117581189601 * 274877906944 := by decide +kernel
  have hBridge52 : (q11EdgeS005G037082Y * q11EdgeS005G037082F03AtanValue.lo) = N3.frac (611991649874674381339546875) (2855519616709647844281155584) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1827532554694174620339939573760000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2855519616709647844281155584 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (1827532554694174620339939573760000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((1305465217194126346253982752625549 : Int) * 2855519616709647844281155584 + (611991649874674381339546875 : Int) * 1827532554694174620339939573760000) * (1827532554694174620339939573760000 : Int) = (1697139873113917950311292752625549 : Int) * 1827532554694174620339939573760000 * 2855519616709647844281155584 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G037082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G037082Y * q11EdgeS005G037082F03AtanValue.lo)) = N3.frac (1697139873113917950311292752625549) (1827532554694174620339939573760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((2666614697675 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (467591442123 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082F03LogValue.hi) - (1 : Rat)) = N3.frac (467591442123) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (831065587905948005000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (10813802098782098345206743040000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (2791892881367344627149 : Int) * (467591442123 : Int) * (10813802098782098345206743040000 : Int) = (7724646264210026214957021585783 : Int) * 831065587905948005000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G037082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082F03LogValue.hi) - (1 : Rat))) = N3.frac (7724646264210026214957021585783) (10813802098782098345206743040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (166213117581189601 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (5711039233419295688562311168 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (23296467642750000 : Int) * (840630995923 : Int) * (5711039233419295688562311168 : Int) = (1223983299750804791906765625 : Int) * 166213117581189601 * 549755813888 := by decide +kernel
  have hBridge72 : (q11EdgeS005G037082Y * q11EdgeS005G037082F03AtanValue.hi) = N3.frac (1223983299750804791906765625) (5711039233419295688562311168) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (10813802098782098345206743040000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (5711039233419295688562311168 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1827532554694174620339939573760000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((7724646264210026214957021585783 : Int) * 5711039233419295688562311168 + (1223983299750804791906765625 : Int) * 10813802098782098345206743040000) * (1827532554694174620339939573760000 : Int) = (1697139874571751963737901647997327 : Int) * 10813802098782098345206743040000 * 5711039233419295688562311168 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G037082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G037082Y * q11EdgeS005G037082F03AtanValue.hi)) = N3.frac (1697139874571751963737901647997327) (1827532554694174620339939573760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1827532554694174620339939573760000 : Nat) := by decide +kernel
  have hInt79 : (1021062535744 : Int) * 1827532554694174620339939573760000 ≤ (1697139873113917950311292752625549 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (1697139873113917950311292752625549 : Int) * 1099511627776 < ((1021062535744 : Int)+1) * 1827532554694174620339939573760000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G037082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G037082Y * q11EdgeS005G037082F03AtanValue.lo))) = N3.frac (1021062535744) 1099511627776 := root129_rdn_cert (1021062535744 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1827532554694174620339939573760000 : Nat) := by decide +kernel
  have hInt83 : ((1021062536622 : Int)-1) * 1827532554694174620339939573760000 < (1697139874571751963737901647997327 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (1697139874571751963737901647997327 : Int) * 1099511627776 ≤ (1021062536622 : Int) * 1827532554694174620339939573760000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G037082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G037082Y * q11EdgeS005G037082F03AtanValue.hi))) = N3.frac (1021062536622) 1099511627776 := root129_rup_cert (1021062536622 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G037082F03.g.lo = N3.frac (15954102121) (17179869184) := by simp only [q11EdgeS005G037082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1021062535744 : Int) * 17179869184 = (15954102121 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G037082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G037082Y * q11EdgeS005G037082F03AtanValue.lo))) = q11EdgeS005G037082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G037082F03.g.hi = N3.frac (510531268311) (549755813888) := by simp only [q11EdgeS005G037082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (1021062536622 : Int) * 549755813888 = (510531268311 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G037082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G037082Y * q11EdgeS005G037082F03AtanValue.hi))) = q11EdgeS005G037082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G037082F03.l.lo = N3.frac (2666614697153) (2199023255552) := by simp only [q11EdgeS005G037082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (2666614697153 : Int) * 2199023255552 = (2666614697153 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082F03LogValue.lo) = q11EdgeS005G037082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G037082F03.l.hi = N3.frac (2666614697675) (2199023255552) := by simp only [q11EdgeS005G037082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (2666614697675 : Int) * 2199023255552 = (2666614697675 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082F03LogValue.hi) = q11EdgeS005G037082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G037082F03.a.lo = N3.frac (420315497961) (274877906944) := by simp only [q11EdgeS005G037082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (420315497961 : Int) * 274877906944 = (420315497961 : Int) * 274877906944 := by decide +kernel
  have hBridge110 : q11EdgeS005G037082F03AtanValue.lo = q11EdgeS005G037082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G037082F03.a.hi = N3.frac (840630995923) (549755813888) := by simp only [q11EdgeS005G037082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (840630995923 : Int) * 549755813888 = (840630995923 : Int) * 549755813888 := by decide +kernel
  have hBridge115 : q11EdgeS005G037082F03AtanValue.hi = q11EdgeS005G037082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G037082F03_exact : edge (q11EdgeS005G037082X + frequencyEdge 3) q11EdgeS005G037082Y = q11EdgeS005G037082F03 := by
  rw [q11EdgeS005G037082F03U_exact]
  exact q11EdgeS005G037082F03AtU_exact

end Li2Lean.P0.Q11Data
end
