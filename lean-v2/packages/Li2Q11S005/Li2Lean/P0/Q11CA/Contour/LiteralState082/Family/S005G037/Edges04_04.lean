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

def q11EdgeS005G037082P04U : Rat := ((-740135867232934394101 : Rat) / 831065587905948005000)
def q11EdgeS005G037082P04LogArgument : Rat := ((561369237080390332059074135589199983598201 : Rat) / 690670011401458990954349657763480025000000)
def q11EdgeS005G037082P04AtanArgument : Rat := ((-740135867232934394101 : Rat) / 116482338213750000000)
theorem q11EdgeS005G037082P04U_exact : q11EdgeS005G037082X - pinnedEdge 4 = q11EdgeS005G037082P04U := by
  have hBridge1 : q11EdgeS005G037082X = N3.frac (-116836676303473390351) (831065587905948005000) := by simp only [q11EdgeS005G037082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (831065587905948005000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (831065587905948005000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((-116836676303473390351 : Int) * 32 - (24 : Int) * 831065587905948005000) * (831065587905948005000 : Int) = (-740135867232934394101 : Int) * 831065587905948005000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G037082X - pinnedEdge 4) = N3.frac (-740135867232934394101) (831065587905948005000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G037082P04U = N3.frac (-740135867232934394101) (831065587905948005000) := by simp only [q11EdgeS005G037082P04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (831065587905948005000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (831065587905948005000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-740135867232934394101 : Int) * 831065587905948005000 = (-740135867232934394101 : Int) * 831065587905948005000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G037082X - pinnedEdge 4) = q11EdgeS005G037082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G037082P04LogArgument_exact : q11EdgeS005G037082P04U ^ 2 + q11EdgeS005G037082Y ^ 2 = q11EdgeS005G037082P04LogArgument := by
  have hBridge1 : q11EdgeS005G037082P04U = N3.frac (-740135867232934394101) (831065587905948005000) := by simp only [q11EdgeS005G037082P04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (831065587905948005000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (831065587905948005000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (690670011401458990954349657763480025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-740135867232934394101 : Int) * (-740135867232934394101 : Int) * (690670011401458990954349657763480025000000 : Int) = (547801101964647888518385073089199983598201 : Int) * 831065587905948005000 * 831065587905948005000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G037082P04U * q11EdgeS005G037082P04U) = N3.frac (547801101964647888518385073089199983598201) (690670011401458990954349657763480025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082P04U ^ 2) = (q11EdgeS005G037082P04U * q11EdgeS005G037082P04U) := pow_two q11EdgeS005G037082P04U
  have hBridge8 : (q11EdgeS005G037082P04U ^ 2) = N3.frac (547801101964647888518385073089199983598201) (690670011401458990954349657763480025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((547801101964647888518385073089199983598201 : Int) * 27626800456058359638173986310539201 + (542725404629697741627562500000000 : Int) * 690670011401458990954349657763480025000000) * (690670011401458990954349657763480025000000 : Int) = (561369237080390332059074135589199983598201 : Int) * 690670011401458990954349657763480025000000 * 27626800456058359638173986310539201 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G037082P04U ^ 2) + (q11EdgeS005G037082Y ^ 2)) = N3.frac (561369237080390332059074135589199983598201) (690670011401458990954349657763480025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G037082P04LogArgument = N3.frac (561369237080390332059074135589199983598201) (690670011401458990954349657763480025000000) := by simp only [q11EdgeS005G037082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (690670011401458990954349657763480025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (690670011401458990954349657763480025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (561369237080390332059074135589199983598201 : Int) * 690670011401458990954349657763480025000000 = (561369237080390332059074135589199983598201 : Int) * 690670011401458990954349657763480025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G037082P04U ^ 2) + (q11EdgeS005G037082Y ^ 2)) = q11EdgeS005G037082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G037082P04AtanArgument_exact : q11EdgeS005G037082P04U / q11EdgeS005G037082Y = q11EdgeS005G037082P04AtanArgument := by
  have hBridge1 : q11EdgeS005G037082P04U = N3.frac (-740135867232934394101) (831065587905948005000) := by simp only [q11EdgeS005G037082P04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G037082Y = N3.frac (23296467642750000) (166213117581189601) := by simp only [q11EdgeS005G037082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (831065587905948005000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (166213117581189601 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (116482338213750000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (23296467642750000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-740135867232934394101 : Int) * 166213117581189601 * (116482338213750000000 : Int) = (-740135867232934394101 : Int) * 831065587905948005000 * (23296467642750000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G037082P04U / q11EdgeS005G037082Y) = N3.frac (-740135867232934394101) (116482338213750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G037082P04AtanArgument = N3.frac (-740135867232934394101) (116482338213750000000) := by simp only [q11EdgeS005G037082P04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (116482338213750000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (116482338213750000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-740135867232934394101 : Int) * 116482338213750000000 = (-740135867232934394101 : Int) * 116482338213750000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G037082P04U / q11EdgeS005G037082Y) = q11EdgeS005G037082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G037082P04LogK : Int := 0
def q11EdgeS005G037082P04LogDown : Rat := ((893671353115 : Rat) / 1099511627776)
def q11EdgeS005G037082P04LogUp : Rat := ((223417838279 : Rat) / 274877906944)
def q11EdgeS005G037082P04LogY : Rat := ((-205840274661 : Rat) / 1993182980891)
theorem q11EdgeS005G037082P04LogK_exact : logRed q11EdgeS005G037082P04LogArgument = q11EdgeS005G037082P04LogK := by
  have hBridge1 : q11EdgeS005G037082P04LogArgument = N3.frac (561369237080390332059074135589199983598201) (690670011401458990954349657763480025000000) := by simp only [q11EdgeS005G037082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (690670011401458990954349657763480025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-89266121623675681276792400271048433358199 : Int) * 561369237080390332059074135589199983598201 + (72554553934267276998026834073755081809357 : Int) * 690670011401458990954349657763480025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G037082P04LogArgument.num = (561369237080390332059074135589199983598201 : Int) ∧ q11EdgeS005G037082P04LogArgument.den = (690670011401458990954349657763480025000000 : Nat) := N3.canonical hInt2 (-89266121623675681276792400271048433358199) (72554553934267276998026834073755081809357) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 138 ≤ 561369237080390332059074135589199983598201 := by decide +kernel
  have hInt6 : (561369237080390332059074135589199983598201 : Nat) < 2 ^ (138 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 561369237080390332059074135589199983598201 = 138 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 138 ≤ 690670011401458990954349657763480025000000 := by decide +kernel
  have hInt9 : (690670011401458990954349657763480025000000 : Nat) < 2 ^ (138 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 690670011401458990954349657763480025000000 = 138 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (690670011401458990954349657763480025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (690670011401458990954349657763480025000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (561369237080390332059074135589199983598201 : Int) * 1 * (690670011401458990954349657763480025000000 : Int) = (561369237080390332059074135589199983598201 : Int) * 690670011401458990954349657763480025000000 * (1 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G037082P04LogArgument / pow2z (0 : Int)) = N3.frac (561369237080390332059074135589199983598201) (690670011401458990954349657763480025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (690670011401458990954349657763480025000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (561369237080390332059074135589199983598201 : Int) * 3 ≤ (4 : Int) * 690670011401458990954349657763480025000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G037082P04LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (690670011401458990954349657763480025000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 690670011401458990954349657763480025000000 ≤ (561369237080390332059074135589199983598201 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G037082P04LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (138 : Int) - 138 = 0 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G037082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G037082P04LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 561369237080390332059074135589199983598201 : Int) - (Nat.log2 690670011401458990954349657763480025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G037082P04LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS005G037082P04LogDown_exact : rdn (q11EdgeS005G037082P04LogArgument / pow2z q11EdgeS005G037082P04LogK) = q11EdgeS005G037082P04LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G037082P04LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G037082P04LogK]
  have hBridge8 : pow2z q11EdgeS005G037082P04LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G037082P04LogArgument = N3.frac (561369237080390332059074135589199983598201) (690670011401458990954349657763480025000000) := by simp only [q11EdgeS005G037082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (690670011401458990954349657763480025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (690670011401458990954349657763480025000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (561369237080390332059074135589199983598201 : Int) * 1 * (690670011401458990954349657763480025000000 : Int) = (561369237080390332059074135589199983598201 : Int) * 690670011401458990954349657763480025000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G037082P04LogArgument / pow2z q11EdgeS005G037082P04LogK) = N3.frac (561369237080390332059074135589199983598201) (690670011401458990954349657763480025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (690670011401458990954349657763480025000000 : Nat) := by decide +kernel
  have hInt17 : (893671353115 : Int) * 690670011401458990954349657763480025000000 ≤ (561369237080390332059074135589199983598201 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (561369237080390332059074135589199983598201 : Int) * 1099511627776 < ((893671353115 : Int)+1) * 690670011401458990954349657763480025000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G037082P04LogArgument / pow2z q11EdgeS005G037082P04LogK)) = N3.frac (893671353115) 1099511627776 := root129_rdn_cert (893671353115 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G037082P04LogDown = N3.frac (893671353115) (1099511627776) := by simp only [q11EdgeS005G037082P04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (893671353115 : Int) * 1099511627776 = (893671353115 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G037082P04LogArgument / pow2z q11EdgeS005G037082P04LogK)) = q11EdgeS005G037082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G037082P04LogUp_exact : rup (q11EdgeS005G037082P04LogArgument / pow2z q11EdgeS005G037082P04LogK) = q11EdgeS005G037082P04LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G037082P04LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G037082P04LogK]
  have hBridge8 : pow2z q11EdgeS005G037082P04LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G037082P04LogArgument = N3.frac (561369237080390332059074135589199983598201) (690670011401458990954349657763480025000000) := by simp only [q11EdgeS005G037082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (690670011401458990954349657763480025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (690670011401458990954349657763480025000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (561369237080390332059074135589199983598201 : Int) * 1 * (690670011401458990954349657763480025000000 : Int) = (561369237080390332059074135589199983598201 : Int) * 690670011401458990954349657763480025000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G037082P04LogArgument / pow2z q11EdgeS005G037082P04LogK) = N3.frac (561369237080390332059074135589199983598201) (690670011401458990954349657763480025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (690670011401458990954349657763480025000000 : Nat) := by decide +kernel
  have hInt17 : ((893671353116 : Int)-1) * 690670011401458990954349657763480025000000 < (561369237080390332059074135589199983598201 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (561369237080390332059074135589199983598201 : Int) * 1099511627776 ≤ (893671353116 : Int) * 690670011401458990954349657763480025000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G037082P04LogArgument / pow2z q11EdgeS005G037082P04LogK)) = N3.frac (893671353116) 1099511627776 := root129_rup_cert (893671353116 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G037082P04LogUp = N3.frac (223417838279) (274877906944) := by simp only [q11EdgeS005G037082P04LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (893671353116 : Int) * 274877906944 = (223417838279 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G037082P04LogArgument / pow2z q11EdgeS005G037082P04LogK)) = q11EdgeS005G037082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G037082P04LogY_exact : logCoordinate q11EdgeS005G037082P04LogDown = q11EdgeS005G037082P04LogY := by
  have hBridge1 : q11EdgeS005G037082P04LogDown = N3.frac (893671353115) (1099511627776) := by simp only [q11EdgeS005G037082P04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((893671353115 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-205840274661 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G037082P04LogDown - (1 : Rat)) = N3.frac (-205840274661) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((893671353115 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1993182980891 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G037082P04LogDown + (1 : Rat)) = N3.frac (1993182980891) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1993182980891 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1993182980891 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-205840274661 : Int) * 1099511627776 * (1993182980891 : Int) = (-205840274661 : Int) * 1099511627776 * (1993182980891 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G037082P04LogDown - (1 : Rat)) / (q11EdgeS005G037082P04LogDown + (1 : Rat))) = N3.frac (-205840274661) (1993182980891) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G037082P04LogDown = ((q11EdgeS005G037082P04LogDown - (1 : Rat)) / (q11EdgeS005G037082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G037082P04LogDown = N3.frac (-205840274661) (1993182980891) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G037082P04LogY = N3.frac (-205840274661) (1993182980891) := by simp only [q11EdgeS005G037082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1993182980891 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1993182980891 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-205840274661 : Int) * 1993182980891 = (-205840274661 : Int) * 1993182980891 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G037082P04LogDown = q11EdgeS005G037082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G037082P04LogH0 : Rat := ((54624252953489436249817250020042570420053313464876497735904370358261066152433915207582320399574740109453275734904844270929396 : Rat) / 54429505877661872346920852226019813850547586247780601383703663884837573305116459081465132908097622433231308968218352384837055)
def q11EdgeS005G037082P04LogH1 : Rat := ((13788959457546264493237126546221193020421636156408206006433302759163790120167921944644128174759147063 : Rat) / 41101843945186591345135177943753073979132030627058439129570141494865113062252066941912019960027336965)
def q11EdgeS005G037082P04LogH2 : Rat := ((695022840087757502015305040078679154747465735213342267990370014303781760416 : Rat) / 3448622924590354650464628935672684696552181863390513602843354342138193326255)
def q11EdgeS005G037082P04LogH3 : Rat := ((175065351795616553167234369935210568074035572487111 : Rat) / 1215288549726787388172358571214978390044995764886397)
def q11EdgeS005G037082P04LogH4 : Rat := ((44081894316501500450676980 : Rat) / 393305061136039714644234219)
def q11EdgeS005G037082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G037082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G037082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G037082P04LogP1 : Rat := ((42370218672515918664921 : Rat) / 3972778395313532471153881)
def q11EdgeS005G037082P04LogP2 : Rat := ((1795235430356816616883604303278637867075936241 : Rat) / 15782968178269966080160500924869849221363581362161)
def q11EdgeS005G037082P04LogP3 : Rat := ((76064517752866542509610127205070310054109052991740944039582839301961 : Rat) / 62702234992551902735720526103139721755494215698009338233515533493421696841)
def q11EdgeS005G037082P04LogP4 : Rat := ((3222870250408424565411683360776812573767301582939951074822478553571117159446242206697210081 : Rat) / 249102084516282371788698048143958024115951700770051146239819039362818867043951920860072848242589921)
def q11EdgeS005G037082P04LogP5 : Rat := ((136553717262951085064313915056495551851906862433049343745204999404473972661507338668164593187242457981884982268601 : Rat) / 989627379593852224489470040473087524555410659050556388794612070633410423729390165117547871056320407876932890331242770633401)
def q11EdgeS005G037082P04LogP6 : Rat := ((5785810860976149409714955198699058904437398106866133571824928103407133362088826588552712977444507660537883734565007549572868385738445521 : Rat) / 3931570273061200310120056796943569525924428726499931895850425532747596998216139979854649380717100622082597707168265946363552822646033419451709379281)
theorem q11EdgeS005G037082P04LogH6_exact : hsum (q11EdgeS005G037082P04LogY ^ 2) 6 0 = q11EdgeS005G037082P04LogH6 := by
  have hBridge1 : q11EdgeS005G037082P04LogY = N3.frac (-205840274661) (1993182980891) := by simp only [q11EdgeS005G037082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1993182980891 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1993182980891 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3972778395313532471153881 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-205840274661 : Int) * (-205840274661 : Int) * (3972778395313532471153881 : Int) = (42370218672515918664921 : Int) * 1993182980891 * 1993182980891 := by decide +kernel
  have hBridge6 : (q11EdgeS005G037082P04LogY * q11EdgeS005G037082P04LogY) = N3.frac (42370218672515918664921) (3972778395313532471153881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082P04LogY ^ 2) = (q11EdgeS005G037082P04LogY * q11EdgeS005G037082P04LogY) := pow_two q11EdgeS005G037082P04LogY
  have hBridge8 : (q11EdgeS005G037082P04LogY ^ 2) = N3.frac (42370218672515918664921) (3972778395313532471153881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G037082P04LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G037082P04LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G037082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G037082P04LogH5_exact : hsum (q11EdgeS005G037082P04LogY ^ 2) 5 1 = q11EdgeS005G037082P04LogH5 := by
  have hBridge1 : q11EdgeS005G037082P04LogY = N3.frac (-205840274661) (1993182980891) := by simp only [q11EdgeS005G037082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1993182980891 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1993182980891 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3972778395313532471153881 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-205840274661 : Int) * (-205840274661 : Int) * (3972778395313532471153881 : Int) = (42370218672515918664921 : Int) * 1993182980891 * 1993182980891 := by decide +kernel
  have hBridge6 : (q11EdgeS005G037082P04LogY * q11EdgeS005G037082P04LogY) = N3.frac (42370218672515918664921) (3972778395313532471153881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082P04LogY ^ 2) = (q11EdgeS005G037082P04LogY * q11EdgeS005G037082P04LogY) := pow_two q11EdgeS005G037082P04LogY
  have hBridge8 : (q11EdgeS005G037082P04LogY ^ 2) = N3.frac (42370218672515918664921) (3972778395313532471153881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G037082P04LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G037082P04LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G037082P04LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G037082P04LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3972778395313532471153881 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (42370218672515918664921 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3972778395313532471153881 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G037082P04LogY ^ 2) * q11EdgeS005G037082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G037082P04LogY ^ 2) * q11EdgeS005G037082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G037082P04LogY ^ 2) * q11EdgeS005G037082P04LogH6)) = q11EdgeS005G037082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G037082P04LogY ^ 2) 5 0 q11EdgeS005G037082P04LogH6 q11EdgeS005G037082P04LogH5 q11EdgeS005G037082P04LogH6_exact hBridge32
theorem q11EdgeS005G037082P04LogH4_exact : hsum (q11EdgeS005G037082P04LogY ^ 2) 4 2 = q11EdgeS005G037082P04LogH4 := by
  have hBridge1 : q11EdgeS005G037082P04LogY = N3.frac (-205840274661) (1993182980891) := by simp only [q11EdgeS005G037082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1993182980891 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1993182980891 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3972778395313532471153881 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-205840274661 : Int) * (-205840274661 : Int) * (3972778395313532471153881 : Int) = (42370218672515918664921 : Int) * 1993182980891 * 1993182980891 := by decide +kernel
  have hBridge6 : (q11EdgeS005G037082P04LogY * q11EdgeS005G037082P04LogY) = N3.frac (42370218672515918664921) (3972778395313532471153881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082P04LogY ^ 2) = (q11EdgeS005G037082P04LogY * q11EdgeS005G037082P04LogY) := pow_two q11EdgeS005G037082P04LogY
  have hBridge8 : (q11EdgeS005G037082P04LogY ^ 2) = N3.frac (42370218672515918664921) (3972778395313532471153881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G037082P04LogH4 = N3.frac (44081894316501500450676980) (393305061136039714644234219) := by simp only [q11EdgeS005G037082P04LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G037082P04LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G037082P04LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3972778395313532471153881 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (43700562348448857182692691 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (42370218672515918664921 : Int) * (1 : Int) * (43700562348448857182692691 : Int) = (42370218672515918664921 : Int) * 3972778395313532471153881 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G037082P04LogY ^ 2) * q11EdgeS005G037082P04LogH5) = N3.frac (42370218672515918664921) (43700562348448857182692691) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (43700562348448857182692691 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (393305061136039714644234219 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 43700562348448857182692691 + (42370218672515918664921 : Int) * 9) * (393305061136039714644234219 : Int) = (44081894316501500450676980 : Int) * 9 * 43700562348448857182692691 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G037082P04LogY ^ 2) * q11EdgeS005G037082P04LogH5)) = N3.frac (44081894316501500450676980) (393305061136039714644234219) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (393305061136039714644234219 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (393305061136039714644234219 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (44081894316501500450676980 : Int) * 393305061136039714644234219 = (44081894316501500450676980 : Int) * 393305061136039714644234219 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G037082P04LogY ^ 2) * q11EdgeS005G037082P04LogH5)) = q11EdgeS005G037082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G037082P04LogY ^ 2) 4 1 q11EdgeS005G037082P04LogH5 q11EdgeS005G037082P04LogH4 q11EdgeS005G037082P04LogH5_exact hBridge32
theorem q11EdgeS005G037082P04LogH3_exact : hsum (q11EdgeS005G037082P04LogY ^ 2) 3 3 = q11EdgeS005G037082P04LogH3 := by
  have hBridge1 : q11EdgeS005G037082P04LogY = N3.frac (-205840274661) (1993182980891) := by simp only [q11EdgeS005G037082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1993182980891 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1993182980891 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3972778395313532471153881 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-205840274661 : Int) * (-205840274661 : Int) * (3972778395313532471153881 : Int) = (42370218672515918664921 : Int) * 1993182980891 * 1993182980891 := by decide +kernel
  have hBridge6 : (q11EdgeS005G037082P04LogY * q11EdgeS005G037082P04LogY) = N3.frac (42370218672515918664921) (3972778395313532471153881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082P04LogY ^ 2) = (q11EdgeS005G037082P04LogY * q11EdgeS005G037082P04LogY) := pow_two q11EdgeS005G037082P04LogY
  have hBridge8 : (q11EdgeS005G037082P04LogY ^ 2) = N3.frac (42370218672515918664921) (3972778395313532471153881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G037082P04LogH3 = N3.frac (175065351795616553167234369935210568074035572487111) (1215288549726787388172358571214978390044995764886397) := by simp only [q11EdgeS005G037082P04LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G037082P04LogH4 = N3.frac (44081894316501500450676980) (393305061136039714644234219) := by simp only [q11EdgeS005G037082P04LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3972778395313532471153881 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (393305061136039714644234219 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (173612649960969626881765510173568341434999394983771 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (42370218672515918664921 : Int) * (44081894316501500450676980 : Int) * (173612649960969626881765510173568341434999394983771 : Int) = (207528833520989469352694251663175234148025357620 : Int) * 3972778395313532471153881 * 393305061136039714644234219 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G037082P04LogY ^ 2) * q11EdgeS005G037082P04LogH4) = N3.frac (207528833520989469352694251663175234148025357620) (173612649960969626881765510173568341434999394983771) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (173612649960969626881765510173568341434999394983771 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1215288549726787388172358571214978390044995764886397 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 173612649960969626881765510173568341434999394983771 + (207528833520989469352694251663175234148025357620 : Int) * 7) * (1215288549726787388172358571214978390044995764886397 : Int) = (175065351795616553167234369935210568074035572487111 : Int) * 7 * 173612649960969626881765510173568341434999394983771 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G037082P04LogY ^ 2) * q11EdgeS005G037082P04LogH4)) = N3.frac (175065351795616553167234369935210568074035572487111) (1215288549726787388172358571214978390044995764886397) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1215288549726787388172358571214978390044995764886397 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1215288549726787388172358571214978390044995764886397 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (175065351795616553167234369935210568074035572487111 : Int) * 1215288549726787388172358571214978390044995764886397 = (175065351795616553167234369935210568074035572487111 : Int) * 1215288549726787388172358571214978390044995764886397 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G037082P04LogY ^ 2) * q11EdgeS005G037082P04LogH4)) = q11EdgeS005G037082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G037082P04LogY ^ 2) 3 2 q11EdgeS005G037082P04LogH4 q11EdgeS005G037082P04LogH3 q11EdgeS005G037082P04LogH4_exact hBridge32
theorem q11EdgeS005G037082P04LogH2_exact : hsum (q11EdgeS005G037082P04LogY ^ 2) 2 4 = q11EdgeS005G037082P04LogH2 := by
  have hBridge1 : q11EdgeS005G037082P04LogY = N3.frac (-205840274661) (1993182980891) := by simp only [q11EdgeS005G037082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1993182980891 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1993182980891 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3972778395313532471153881 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-205840274661 : Int) * (-205840274661 : Int) * (3972778395313532471153881 : Int) = (42370218672515918664921 : Int) * 1993182980891 * 1993182980891 := by decide +kernel
  have hBridge6 : (q11EdgeS005G037082P04LogY * q11EdgeS005G037082P04LogY) = N3.frac (42370218672515918664921) (3972778395313532471153881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082P04LogY ^ 2) = (q11EdgeS005G037082P04LogY * q11EdgeS005G037082P04LogY) := pow_two q11EdgeS005G037082P04LogY
  have hBridge8 : (q11EdgeS005G037082P04LogY ^ 2) = N3.frac (42370218672515918664921) (3972778395313532471153881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G037082P04LogH2 = N3.frac (695022840087757502015305040078679154747465735213342267990370014303781760416) (3448622924590354650464628935672684696552181863390513602843354342138193326255) := by simp only [q11EdgeS005G037082P04LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G037082P04LogH3 = N3.frac (175065351795616553167234369935210568074035572487111) (1215288549726787388172358571214978390044995764886397) := by simp only [q11EdgeS005G037082P04LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3972778395313532471153881 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1215288549726787388172358571214978390044995764886397 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (689724584918070930092925787134536939310436372678102720568670868427638665251 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (42370218672515918664921 : Int) * (175065351795616553167234369935210568074035572487111 : Int) * (689724584918070930092925787134536939310436372678102720568670868427638665251 : Int) = (1059651033937314384475850588828443087405872507047909484339829175228619033 : Int) * 3972778395313532471153881 * 1215288549726787388172358571214978390044995764886397 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G037082P04LogY ^ 2) * q11EdgeS005G037082P04LogH3) = N3.frac (1059651033937314384475850588828443087405872507047909484339829175228619033) (689724584918070930092925787134536939310436372678102720568670868427638665251) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (689724584918070930092925787134536939310436372678102720568670868427638665251 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (3448622924590354650464628935672684696552181863390513602843354342138193326255 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 689724584918070930092925787134536939310436372678102720568670868427638665251 + (1059651033937314384475850588828443087405872507047909484339829175228619033 : Int) * 5) * (3448622924590354650464628935672684696552181863390513602843354342138193326255 : Int) = (695022840087757502015305040078679154747465735213342267990370014303781760416 : Int) * 5 * 689724584918070930092925787134536939310436372678102720568670868427638665251 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G037082P04LogY ^ 2) * q11EdgeS005G037082P04LogH3)) = N3.frac (695022840087757502015305040078679154747465735213342267990370014303781760416) (3448622924590354650464628935672684696552181863390513602843354342138193326255) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3448622924590354650464628935672684696552181863390513602843354342138193326255 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (3448622924590354650464628935672684696552181863390513602843354342138193326255 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (695022840087757502015305040078679154747465735213342267990370014303781760416 : Int) * 3448622924590354650464628935672684696552181863390513602843354342138193326255 = (695022840087757502015305040078679154747465735213342267990370014303781760416 : Int) * 3448622924590354650464628935672684696552181863390513602843354342138193326255 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G037082P04LogY ^ 2) * q11EdgeS005G037082P04LogH3)) = q11EdgeS005G037082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G037082P04LogY ^ 2) 2 3 q11EdgeS005G037082P04LogH3 q11EdgeS005G037082P04LogH2 q11EdgeS005G037082P04LogH3_exact hBridge32
theorem q11EdgeS005G037082P04LogH1_exact : hsum (q11EdgeS005G037082P04LogY ^ 2) 1 5 = q11EdgeS005G037082P04LogH1 := by
  have hBridge1 : q11EdgeS005G037082P04LogY = N3.frac (-205840274661) (1993182980891) := by simp only [q11EdgeS005G037082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1993182980891 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1993182980891 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3972778395313532471153881 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-205840274661 : Int) * (-205840274661 : Int) * (3972778395313532471153881 : Int) = (42370218672515918664921 : Int) * 1993182980891 * 1993182980891 := by decide +kernel
  have hBridge6 : (q11EdgeS005G037082P04LogY * q11EdgeS005G037082P04LogY) = N3.frac (42370218672515918664921) (3972778395313532471153881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082P04LogY ^ 2) = (q11EdgeS005G037082P04LogY * q11EdgeS005G037082P04LogY) := pow_two q11EdgeS005G037082P04LogY
  have hBridge8 : (q11EdgeS005G037082P04LogY ^ 2) = N3.frac (42370218672515918664921) (3972778395313532471153881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G037082P04LogH1 = N3.frac (13788959457546264493237126546221193020421636156408206006433302759163790120167921944644128174759147063) (41101843945186591345135177943753073979132030627058439129570141494865113062252066941912019960027336965) := by simp only [q11EdgeS005G037082P04LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G037082P04LogH2 = N3.frac (695022840087757502015305040078679154747465735213342267990370014303781760416) (3448622924590354650464628935672684696552181863390513602843354342138193326255) := by simp only [q11EdgeS005G037082P04LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3972778395313532471153881 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3448622924590354650464628935672684696552181863390513602843354342138193326255 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (13700614648395530448378392647917691326377343542352813043190047164955037687417355647304006653342445655 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (42370218672515918664921 : Int) * (695022840087757502015305040078679154747465735213342267990370014303781760416 : Int) * (13700614648395530448378392647917691326377343542352813043190047164955037687417355647304006653342445655 : Int) = (29448269716911348286244632767833898014764204685130987747751864736250810916855432446707173805567136 : Int) * 3972778395313532471153881 * 3448622924590354650464628935672684696552181863390513602843354342138193326255 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G037082P04LogY ^ 2) * q11EdgeS005G037082P04LogH2) = N3.frac (29448269716911348286244632767833898014764204685130987747751864736250810916855432446707173805567136) (13700614648395530448378392647917691326377343542352813043190047164955037687417355647304006653342445655) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (13700614648395530448378392647917691326377343542352813043190047164955037687417355647304006653342445655 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (41101843945186591345135177943753073979132030627058439129570141494865113062252066941912019960027336965 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 13700614648395530448378392647917691326377343542352813043190047164955037687417355647304006653342445655 + (29448269716911348286244632767833898014764204685130987747751864736250810916855432446707173805567136 : Int) * 3) * (41101843945186591345135177943753073979132030627058439129570141494865113062252066941912019960027336965 : Int) = (13788959457546264493237126546221193020421636156408206006433302759163790120167921944644128174759147063 : Int) * 3 * 13700614648395530448378392647917691326377343542352813043190047164955037687417355647304006653342445655 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G037082P04LogY ^ 2) * q11EdgeS005G037082P04LogH2)) = N3.frac (13788959457546264493237126546221193020421636156408206006433302759163790120167921944644128174759147063) (41101843945186591345135177943753073979132030627058439129570141494865113062252066941912019960027336965) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (41101843945186591345135177943753073979132030627058439129570141494865113062252066941912019960027336965 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (41101843945186591345135177943753073979132030627058439129570141494865113062252066941912019960027336965 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (13788959457546264493237126546221193020421636156408206006433302759163790120167921944644128174759147063 : Int) * 41101843945186591345135177943753073979132030627058439129570141494865113062252066941912019960027336965 = (13788959457546264493237126546221193020421636156408206006433302759163790120167921944644128174759147063 : Int) * 41101843945186591345135177943753073979132030627058439129570141494865113062252066941912019960027336965 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G037082P04LogY ^ 2) * q11EdgeS005G037082P04LogH2)) = q11EdgeS005G037082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G037082P04LogY ^ 2) 1 4 q11EdgeS005G037082P04LogH2 q11EdgeS005G037082P04LogH1 q11EdgeS005G037082P04LogH2_exact hBridge32
theorem q11EdgeS005G037082P04LogH0_exact : hsum (q11EdgeS005G037082P04LogY ^ 2) 0 6 = q11EdgeS005G037082P04LogH0 := by
  have hBridge1 : q11EdgeS005G037082P04LogY = N3.frac (-205840274661) (1993182980891) := by simp only [q11EdgeS005G037082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1993182980891 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1993182980891 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3972778395313532471153881 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-205840274661 : Int) * (-205840274661 : Int) * (3972778395313532471153881 : Int) = (42370218672515918664921 : Int) * 1993182980891 * 1993182980891 := by decide +kernel
  have hBridge6 : (q11EdgeS005G037082P04LogY * q11EdgeS005G037082P04LogY) = N3.frac (42370218672515918664921) (3972778395313532471153881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082P04LogY ^ 2) = (q11EdgeS005G037082P04LogY * q11EdgeS005G037082P04LogY) := pow_two q11EdgeS005G037082P04LogY
  have hBridge8 : (q11EdgeS005G037082P04LogY ^ 2) = N3.frac (42370218672515918664921) (3972778395313532471153881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G037082P04LogH0 = N3.frac (54624252953489436249817250020042570420053313464876497735904370358261066152433915207582320399574740109453275734904844270929396) (54429505877661872346920852226019813850547586247780601383703663884837573305116459081465132908097622433231308968218352384837055) := by simp only [q11EdgeS005G037082P04LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G037082P04LogH1 = N3.frac (13788959457546264493237126546221193020421636156408206006433302759163790120167921944644128174759147063) (41101843945186591345135177943753073979132030627058439129570141494865113062252066941912019960027336965) := by simp only [q11EdgeS005G037082P04LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3972778395313532471153881 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (41101843945186591345135177943753073979132030627058439129570141494865113062252066941912019960027336965 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (54429505877661872346920852226019813850547586247780601383703663884837573305116459081465132908097622433231308968218352384837055 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (42370218672515918664921 : Int) * (13788959457546264493237126546221193020421636156408206006433302759163790120167921944644128174759147063 : Int) * (54429505877661872346920852226019813850547586247780601383703663884837573305116459081465132908097622433231308968218352384837055 : Int) = (194747075827563902896397794022756569505727217095896352200706473423492847317456126117187491477117676221966766686491886092341 : Int) * 3972778395313532471153881 * 41101843945186591345135177943753073979132030627058439129570141494865113062252066941912019960027336965 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G037082P04LogY ^ 2) * q11EdgeS005G037082P04LogH1) = N3.frac (194747075827563902896397794022756569505727217095896352200706473423492847317456126117187491477117676221966766686491886092341) (54429505877661872346920852226019813850547586247780601383703663884837573305116459081465132908097622433231308968218352384837055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (54429505877661872346920852226019813850547586247780601383703663884837573305116459081465132908097622433231308968218352384837055 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (54429505877661872346920852226019813850547586247780601383703663884837573305116459081465132908097622433231308968218352384837055 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 54429505877661872346920852226019813850547586247780601383703663884837573305116459081465132908097622433231308968218352384837055 + (194747075827563902896397794022756569505727217095896352200706473423492847317456126117187491477117676221966766686491886092341 : Int) * 1) * (54429505877661872346920852226019813850547586247780601383703663884837573305116459081465132908097622433231308968218352384837055 : Int) = (54624252953489436249817250020042570420053313464876497735904370358261066152433915207582320399574740109453275734904844270929396 : Int) * 1 * 54429505877661872346920852226019813850547586247780601383703663884837573305116459081465132908097622433231308968218352384837055 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G037082P04LogY ^ 2) * q11EdgeS005G037082P04LogH1)) = N3.frac (54624252953489436249817250020042570420053313464876497735904370358261066152433915207582320399574740109453275734904844270929396) (54429505877661872346920852226019813850547586247780601383703663884837573305116459081465132908097622433231308968218352384837055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (54429505877661872346920852226019813850547586247780601383703663884837573305116459081465132908097622433231308968218352384837055 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (54429505877661872346920852226019813850547586247780601383703663884837573305116459081465132908097622433231308968218352384837055 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (54624252953489436249817250020042570420053313464876497735904370358261066152433915207582320399574740109453275734904844270929396 : Int) * 54429505877661872346920852226019813850547586247780601383703663884837573305116459081465132908097622433231308968218352384837055 = (54624252953489436249817250020042570420053313464876497735904370358261066152433915207582320399574740109453275734904844270929396 : Int) * 54429505877661872346920852226019813850547586247780601383703663884837573305116459081465132908097622433231308968218352384837055 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G037082P04LogY ^ 2) * q11EdgeS005G037082P04LogH1)) = q11EdgeS005G037082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G037082P04LogY ^ 2) 0 5 q11EdgeS005G037082P04LogH1 q11EdgeS005G037082P04LogH0 q11EdgeS005G037082P04LogH1_exact hBridge32
theorem q11EdgeS005G037082P04LogP0_exact : (q11EdgeS005G037082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G037082P04LogP0 := by
  have hBridge1 : q11EdgeS005G037082P04LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G037082P04LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G037082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G037082P04LogP1_exact : (q11EdgeS005G037082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G037082P04LogP1 := by
  have hBridge1 : q11EdgeS005G037082P04LogP1 = N3.frac (42370218672515918664921) (3972778395313532471153881) := by simp only [q11EdgeS005G037082P04LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G037082P04LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G037082P04LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G037082P04LogY = N3.frac (-205840274661) (1993182980891) := by simp only [q11EdgeS005G037082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1993182980891 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1993182980891 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3972778395313532471153881 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-205840274661 : Int) * (-205840274661 : Int) * (3972778395313532471153881 : Int) = (42370218672515918664921 : Int) * 1993182980891 * 1993182980891 := by decide +kernel
  have hBridge8 : (q11EdgeS005G037082P04LogY * q11EdgeS005G037082P04LogY) = N3.frac (42370218672515918664921) (3972778395313532471153881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G037082P04LogY ^ 2) = (q11EdgeS005G037082P04LogY * q11EdgeS005G037082P04LogY) := pow_two q11EdgeS005G037082P04LogY
  have hBridge10 : (q11EdgeS005G037082P04LogY ^ 2) = N3.frac (42370218672515918664921) (3972778395313532471153881) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3972778395313532471153881 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3972778395313532471153881 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (42370218672515918664921 : Int) * (3972778395313532471153881 : Int) = (42370218672515918664921 : Int) * 1 * 3972778395313532471153881 := by decide +kernel
  have hBridge15 : (q11EdgeS005G037082P04LogP0 * (q11EdgeS005G037082P04LogY ^ 2)) = N3.frac (42370218672515918664921) (3972778395313532471153881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3972778395313532471153881 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3972778395313532471153881 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (42370218672515918664921 : Int) * 3972778395313532471153881 = (42370218672515918664921 : Int) * 3972778395313532471153881 := by decide +kernel
  have hBridge19 : (q11EdgeS005G037082P04LogP0 * (q11EdgeS005G037082P04LogY ^ 2)) = q11EdgeS005G037082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G037082P04LogY ^ 2) 0 q11EdgeS005G037082P04LogP0 q11EdgeS005G037082P04LogP1 q11EdgeS005G037082P04LogP0_exact hBridge19
theorem q11EdgeS005G037082P04LogP2_exact : (q11EdgeS005G037082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G037082P04LogP2 := by
  have hBridge1 : q11EdgeS005G037082P04LogP2 = N3.frac (1795235430356816616883604303278637867075936241) (15782968178269966080160500924869849221363581362161) := by simp only [q11EdgeS005G037082P04LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G037082P04LogP1 = N3.frac (42370218672515918664921) (3972778395313532471153881) := by simp only [q11EdgeS005G037082P04LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G037082P04LogY = N3.frac (-205840274661) (1993182980891) := by simp only [q11EdgeS005G037082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1993182980891 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1993182980891 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3972778395313532471153881 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-205840274661 : Int) * (-205840274661 : Int) * (3972778395313532471153881 : Int) = (42370218672515918664921 : Int) * 1993182980891 * 1993182980891 := by decide +kernel
  have hBridge8 : (q11EdgeS005G037082P04LogY * q11EdgeS005G037082P04LogY) = N3.frac (42370218672515918664921) (3972778395313532471153881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G037082P04LogY ^ 2) = (q11EdgeS005G037082P04LogY * q11EdgeS005G037082P04LogY) := pow_two q11EdgeS005G037082P04LogY
  have hBridge10 : (q11EdgeS005G037082P04LogY ^ 2) = N3.frac (42370218672515918664921) (3972778395313532471153881) := hBridge9.trans hBridge8
  have hInt11 : (3972778395313532471153881 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3972778395313532471153881 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (15782968178269966080160500924869849221363581362161 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (42370218672515918664921 : Int) * (42370218672515918664921 : Int) * (15782968178269966080160500924869849221363581362161 : Int) = (1795235430356816616883604303278637867075936241 : Int) * 3972778395313532471153881 * 3972778395313532471153881 := by decide +kernel
  have hBridge15 : (q11EdgeS005G037082P04LogP1 * (q11EdgeS005G037082P04LogY ^ 2)) = N3.frac (1795235430356816616883604303278637867075936241) (15782968178269966080160500924869849221363581362161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15782968178269966080160500924869849221363581362161 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (15782968178269966080160500924869849221363581362161 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1795235430356816616883604303278637867075936241 : Int) * 15782968178269966080160500924869849221363581362161 = (1795235430356816616883604303278637867075936241 : Int) * 15782968178269966080160500924869849221363581362161 := by decide +kernel
  have hBridge19 : (q11EdgeS005G037082P04LogP1 * (q11EdgeS005G037082P04LogY ^ 2)) = q11EdgeS005G037082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G037082P04LogY ^ 2) 1 q11EdgeS005G037082P04LogP1 q11EdgeS005G037082P04LogP2 q11EdgeS005G037082P04LogP1_exact hBridge19
theorem q11EdgeS005G037082P04LogP3_exact : (q11EdgeS005G037082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G037082P04LogP3 := by
  have hBridge1 : q11EdgeS005G037082P04LogP3 = N3.frac (76064517752866542509610127205070310054109052991740944039582839301961) (62702234992551902735720526103139721755494215698009338233515533493421696841) := by simp only [q11EdgeS005G037082P04LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G037082P04LogP2 = N3.frac (1795235430356816616883604303278637867075936241) (15782968178269966080160500924869849221363581362161) := by simp only [q11EdgeS005G037082P04LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G037082P04LogY = N3.frac (-205840274661) (1993182980891) := by simp only [q11EdgeS005G037082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1993182980891 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1993182980891 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3972778395313532471153881 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-205840274661 : Int) * (-205840274661 : Int) * (3972778395313532471153881 : Int) = (42370218672515918664921 : Int) * 1993182980891 * 1993182980891 := by decide +kernel
  have hBridge8 : (q11EdgeS005G037082P04LogY * q11EdgeS005G037082P04LogY) = N3.frac (42370218672515918664921) (3972778395313532471153881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G037082P04LogY ^ 2) = (q11EdgeS005G037082P04LogY * q11EdgeS005G037082P04LogY) := pow_two q11EdgeS005G037082P04LogY
  have hBridge10 : (q11EdgeS005G037082P04LogY ^ 2) = N3.frac (42370218672515918664921) (3972778395313532471153881) := hBridge9.trans hBridge8
  have hInt11 : (15782968178269966080160500924869849221363581362161 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3972778395313532471153881 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (62702234992551902735720526103139721755494215698009338233515533493421696841 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1795235430356816616883604303278637867075936241 : Int) * (42370218672515918664921 : Int) * (62702234992551902735720526103139721755494215698009338233515533493421696841 : Int) = (76064517752866542509610127205070310054109052991740944039582839301961 : Int) * 15782968178269966080160500924869849221363581362161 * 3972778395313532471153881 := by decide +kernel
  have hBridge15 : (q11EdgeS005G037082P04LogP2 * (q11EdgeS005G037082P04LogY ^ 2)) = N3.frac (76064517752866542509610127205070310054109052991740944039582839301961) (62702234992551902735720526103139721755494215698009338233515533493421696841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (62702234992551902735720526103139721755494215698009338233515533493421696841 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (62702234992551902735720526103139721755494215698009338233515533493421696841 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (76064517752866542509610127205070310054109052991740944039582839301961 : Int) * 62702234992551902735720526103139721755494215698009338233515533493421696841 = (76064517752866542509610127205070310054109052991740944039582839301961 : Int) * 62702234992551902735720526103139721755494215698009338233515533493421696841 := by decide +kernel
  have hBridge19 : (q11EdgeS005G037082P04LogP2 * (q11EdgeS005G037082P04LogY ^ 2)) = q11EdgeS005G037082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G037082P04LogY ^ 2) 2 q11EdgeS005G037082P04LogP2 q11EdgeS005G037082P04LogP3 q11EdgeS005G037082P04LogP2_exact hBridge19
theorem q11EdgeS005G037082P04LogP4_exact : (q11EdgeS005G037082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G037082P04LogP4 := by
  have hBridge1 : q11EdgeS005G037082P04LogP4 = N3.frac (3222870250408424565411683360776812573767301582939951074822478553571117159446242206697210081) (249102084516282371788698048143958024115951700770051146239819039362818867043951920860072848242589921) := by simp only [q11EdgeS005G037082P04LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G037082P04LogP3 = N3.frac (76064517752866542509610127205070310054109052991740944039582839301961) (62702234992551902735720526103139721755494215698009338233515533493421696841) := by simp only [q11EdgeS005G037082P04LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G037082P04LogY = N3.frac (-205840274661) (1993182980891) := by simp only [q11EdgeS005G037082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1993182980891 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1993182980891 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3972778395313532471153881 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-205840274661 : Int) * (-205840274661 : Int) * (3972778395313532471153881 : Int) = (42370218672515918664921 : Int) * 1993182980891 * 1993182980891 := by decide +kernel
  have hBridge8 : (q11EdgeS005G037082P04LogY * q11EdgeS005G037082P04LogY) = N3.frac (42370218672515918664921) (3972778395313532471153881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G037082P04LogY ^ 2) = (q11EdgeS005G037082P04LogY * q11EdgeS005G037082P04LogY) := pow_two q11EdgeS005G037082P04LogY
  have hBridge10 : (q11EdgeS005G037082P04LogY ^ 2) = N3.frac (42370218672515918664921) (3972778395313532471153881) := hBridge9.trans hBridge8
  have hInt11 : (62702234992551902735720526103139721755494215698009338233515533493421696841 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3972778395313532471153881 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (249102084516282371788698048143958024115951700770051146239819039362818867043951920860072848242589921 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (76064517752866542509610127205070310054109052991740944039582839301961 : Int) * (42370218672515918664921 : Int) * (249102084516282371788698048143958024115951700770051146239819039362818867043951920860072848242589921 : Int) = (3222870250408424565411683360776812573767301582939951074822478553571117159446242206697210081 : Int) * 62702234992551902735720526103139721755494215698009338233515533493421696841 * 3972778395313532471153881 := by decide +kernel
  have hBridge15 : (q11EdgeS005G037082P04LogP3 * (q11EdgeS005G037082P04LogY ^ 2)) = N3.frac (3222870250408424565411683360776812573767301582939951074822478553571117159446242206697210081) (249102084516282371788698048143958024115951700770051146239819039362818867043951920860072848242589921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (249102084516282371788698048143958024115951700770051146239819039362818867043951920860072848242589921 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (249102084516282371788698048143958024115951700770051146239819039362818867043951920860072848242589921 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3222870250408424565411683360776812573767301582939951074822478553571117159446242206697210081 : Int) * 249102084516282371788698048143958024115951700770051146239819039362818867043951920860072848242589921 = (3222870250408424565411683360776812573767301582939951074822478553571117159446242206697210081 : Int) * 249102084516282371788698048143958024115951700770051146239819039362818867043951920860072848242589921 := by decide +kernel
  have hBridge19 : (q11EdgeS005G037082P04LogP3 * (q11EdgeS005G037082P04LogY ^ 2)) = q11EdgeS005G037082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G037082P04LogY ^ 2) 3 q11EdgeS005G037082P04LogP3 q11EdgeS005G037082P04LogP4 q11EdgeS005G037082P04LogP3_exact hBridge19
theorem q11EdgeS005G037082P04LogP5_exact : (q11EdgeS005G037082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G037082P04LogP5 := by
  have hBridge1 : q11EdgeS005G037082P04LogP5 = N3.frac (136553717262951085064313915056495551851906862433049343745204999404473972661507338668164593187242457981884982268601) (989627379593852224489470040473087524555410659050556388794612070633410423729390165117547871056320407876932890331242770633401) := by simp only [q11EdgeS005G037082P04LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G037082P04LogP4 = N3.frac (3222870250408424565411683360776812573767301582939951074822478553571117159446242206697210081) (249102084516282371788698048143958024115951700770051146239819039362818867043951920860072848242589921) := by simp only [q11EdgeS005G037082P04LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G037082P04LogY = N3.frac (-205840274661) (1993182980891) := by simp only [q11EdgeS005G037082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1993182980891 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1993182980891 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3972778395313532471153881 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-205840274661 : Int) * (-205840274661 : Int) * (3972778395313532471153881 : Int) = (42370218672515918664921 : Int) * 1993182980891 * 1993182980891 := by decide +kernel
  have hBridge8 : (q11EdgeS005G037082P04LogY * q11EdgeS005G037082P04LogY) = N3.frac (42370218672515918664921) (3972778395313532471153881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G037082P04LogY ^ 2) = (q11EdgeS005G037082P04LogY * q11EdgeS005G037082P04LogY) := pow_two q11EdgeS005G037082P04LogY
  have hBridge10 : (q11EdgeS005G037082P04LogY ^ 2) = N3.frac (42370218672515918664921) (3972778395313532471153881) := hBridge9.trans hBridge8
  have hInt11 : (249102084516282371788698048143958024115951700770051146239819039362818867043951920860072848242589921 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3972778395313532471153881 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (989627379593852224489470040473087524555410659050556388794612070633410423729390165117547871056320407876932890331242770633401 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3222870250408424565411683360776812573767301582939951074822478553571117159446242206697210081 : Int) * (42370218672515918664921 : Int) * (989627379593852224489470040473087524555410659050556388794612070633410423729390165117547871056320407876932890331242770633401 : Int) = (136553717262951085064313915056495551851906862433049343745204999404473972661507338668164593187242457981884982268601 : Int) * 249102084516282371788698048143958024115951700770051146239819039362818867043951920860072848242589921 * 3972778395313532471153881 := by decide +kernel
  have hBridge15 : (q11EdgeS005G037082P04LogP4 * (q11EdgeS005G037082P04LogY ^ 2)) = N3.frac (136553717262951085064313915056495551851906862433049343745204999404473972661507338668164593187242457981884982268601) (989627379593852224489470040473087524555410659050556388794612070633410423729390165117547871056320407876932890331242770633401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (989627379593852224489470040473087524555410659050556388794612070633410423729390165117547871056320407876932890331242770633401 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (989627379593852224489470040473087524555410659050556388794612070633410423729390165117547871056320407876932890331242770633401 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (136553717262951085064313915056495551851906862433049343745204999404473972661507338668164593187242457981884982268601 : Int) * 989627379593852224489470040473087524555410659050556388794612070633410423729390165117547871056320407876932890331242770633401 = (136553717262951085064313915056495551851906862433049343745204999404473972661507338668164593187242457981884982268601 : Int) * 989627379593852224489470040473087524555410659050556388794612070633410423729390165117547871056320407876932890331242770633401 := by decide +kernel
  have hBridge19 : (q11EdgeS005G037082P04LogP4 * (q11EdgeS005G037082P04LogY ^ 2)) = q11EdgeS005G037082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G037082P04LogY ^ 2) 4 q11EdgeS005G037082P04LogP4 q11EdgeS005G037082P04LogP5 q11EdgeS005G037082P04LogP4_exact hBridge19
theorem q11EdgeS005G037082P04LogP6_exact : (q11EdgeS005G037082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G037082P04LogP6 := by
  have hBridge1 : q11EdgeS005G037082P04LogP6 = N3.frac (5785810860976149409714955198699058904437398106866133571824928103407133362088826588552712977444507660537883734565007549572868385738445521) (3931570273061200310120056796943569525924428726499931895850425532747596998216139979854649380717100622082597707168265946363552822646033419451709379281) := by simp only [q11EdgeS005G037082P04LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G037082P04LogP5 = N3.frac (136553717262951085064313915056495551851906862433049343745204999404473972661507338668164593187242457981884982268601) (989627379593852224489470040473087524555410659050556388794612070633410423729390165117547871056320407876932890331242770633401) := by simp only [q11EdgeS005G037082P04LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G037082P04LogY = N3.frac (-205840274661) (1993182980891) := by simp only [q11EdgeS005G037082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1993182980891 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1993182980891 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3972778395313532471153881 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-205840274661 : Int) * (-205840274661 : Int) * (3972778395313532471153881 : Int) = (42370218672515918664921 : Int) * 1993182980891 * 1993182980891 := by decide +kernel
  have hBridge8 : (q11EdgeS005G037082P04LogY * q11EdgeS005G037082P04LogY) = N3.frac (42370218672515918664921) (3972778395313532471153881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G037082P04LogY ^ 2) = (q11EdgeS005G037082P04LogY * q11EdgeS005G037082P04LogY) := pow_two q11EdgeS005G037082P04LogY
  have hBridge10 : (q11EdgeS005G037082P04LogY ^ 2) = N3.frac (42370218672515918664921) (3972778395313532471153881) := hBridge9.trans hBridge8
  have hInt11 : (989627379593852224489470040473087524555410659050556388794612070633410423729390165117547871056320407876932890331242770633401 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3972778395313532471153881 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3931570273061200310120056796943569525924428726499931895850425532747596998216139979854649380717100622082597707168265946363552822646033419451709379281 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (136553717262951085064313915056495551851906862433049343745204999404473972661507338668164593187242457981884982268601 : Int) * (42370218672515918664921 : Int) * (3931570273061200310120056796943569525924428726499931895850425532747596998216139979854649380717100622082597707168265946363552822646033419451709379281 : Int) = (5785810860976149409714955198699058904437398106866133571824928103407133362088826588552712977444507660537883734565007549572868385738445521 : Int) * 989627379593852224489470040473087524555410659050556388794612070633410423729390165117547871056320407876932890331242770633401 * 3972778395313532471153881 := by decide +kernel
  have hBridge15 : (q11EdgeS005G037082P04LogP5 * (q11EdgeS005G037082P04LogY ^ 2)) = N3.frac (5785810860976149409714955198699058904437398106866133571824928103407133362088826588552712977444507660537883734565007549572868385738445521) (3931570273061200310120056796943569525924428726499931895850425532747596998216139979854649380717100622082597707168265946363552822646033419451709379281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3931570273061200310120056796943569525924428726499931895850425532747596998216139979854649380717100622082597707168265946363552822646033419451709379281 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3931570273061200310120056796943569525924428726499931895850425532747596998216139979854649380717100622082597707168265946363552822646033419451709379281 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (5785810860976149409714955198699058904437398106866133571824928103407133362088826588552712977444507660537883734565007549572868385738445521 : Int) * 3931570273061200310120056796943569525924428726499931895850425532747596998216139979854649380717100622082597707168265946363552822646033419451709379281 = (5785810860976149409714955198699058904437398106866133571824928103407133362088826588552712977444507660537883734565007549572868385738445521 : Int) * 3931570273061200310120056796943569525924428726499931895850425532747596998216139979854649380717100622082597707168265946363552822646033419451709379281 := by decide +kernel
  have hBridge19 : (q11EdgeS005G037082P04LogP5 * (q11EdgeS005G037082P04LogY ^ 2)) = q11EdgeS005G037082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G037082P04LogY ^ 2) 5 q11EdgeS005G037082P04LogP5 q11EdgeS005G037082P04LogP6 q11EdgeS005G037082P04LogP5_exact hBridge19
def q11EdgeS005G037082P04LogPositive : QI := ⟨((-227910389611 : Rat) / 1099511627776), ((-28488798701 : Rat) / 137438953472)⟩
theorem q11EdgeS005G037082P04LogPositive_exact : logPos q11EdgeS005G037082P04LogArgument q11EdgeS005G037082P04LogK = q11EdgeS005G037082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G037082P04LogArgument q11EdgeS005G037082P04LogK q11EdgeS005G037082P04LogDown q11EdgeS005G037082P04LogUp q11EdgeS005G037082P04LogY q11EdgeS005G037082P04LogH0 q11EdgeS005G037082P04LogP6 q11EdgeS005G037082P04LogPositive
    q11EdgeS005G037082P04LogDown_exact q11EdgeS005G037082P04LogUp_exact q11EdgeS005G037082P04LogY_exact q11EdgeS005G037082P04LogH0_exact q11EdgeS005G037082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G037082P04LogDown = N3.frac (893671353115) (1099511627776) := by simp only [q11EdgeS005G037082P04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G037082P04LogUp = N3.frac (223417838279) (274877906944) := by simp only [q11EdgeS005G037082P04LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G037082P04LogY = N3.frac (-205840274661) (1993182980891) := by simp only [q11EdgeS005G037082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G037082P04LogH0 = N3.frac (54624252953489436249817250020042570420053313464876497735904370358261066152433915207582320399574740109453275734904844270929396) (54429505877661872346920852226019813850547586247780601383703663884837573305116459081465132908097622433231308968218352384837055) := by simp only [q11EdgeS005G037082P04LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G037082P04LogP6 = N3.frac (5785810860976149409714955198699058904437398106866133571824928103407133362088826588552712977444507660537883734565007549572868385738445521) (3931570273061200310120056796943569525924428726499931895850425532747596998216139979854649380717100622082597707168265946363552822646033419451709379281) := by simp only [q11EdgeS005G037082P04LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (893671353115 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G037082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1993182980891 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-205840274661 : Int) * 1 < (0 : Int) * 1993182980891 := by decide +kernel
  have hBridge16 : q11EdgeS005G037082P04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G037082P04LogY) = N3.frac (205840274661) (1993182980891) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-205840274661) (1993182980891))
  have hInt18 : (1993182980891 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (54429505877661872346920852226019813850547586247780601383703663884837573305116459081465132908097622433231308968218352384837055 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (108487964773662295893812026325104285443063366729996256798935108051778895697650750973901501417443518633497813026583277187782180074213716005 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-205840274661 : Int) * (54624252953489436249817250020042570420053313464876497735904370358261066152433915207582320399574740109453275734904844270929396 : Int) * (108487964773662295893812026325104285443063366729996256798935108051778895697650750973901501417443518633497813026583277187782180074213716005 : Int) = (-11243871231098206016024432555181270450176208185873307870402300235774724827159687599980329660816167771727555479818979769427539170378834756 : Int) * 1993182980891 * 54429505877661872346920852226019813850547586247780601383703663884837573305116459081465132908097622433231308968218352384837055 := by decide +kernel
  have hBridge22 : (q11EdgeS005G037082P04LogY * q11EdgeS005G037082P04LogH0) = N3.frac (-11243871231098206016024432555181270450176208185873307870402300235774724827159687599980329660816167771727555479818979769427539170378834756) (108487964773662295893812026325104285443063366729996256798935108051778895697650750973901501417443518633497813026583277187782180074213716005) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (108487964773662295893812026325104285443063366729996256798935108051778895697650750973901501417443518633497813026583277187782180074213716005 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (108487964773662295893812026325104285443063366729996256798935108051778895697650750973901501417443518633497813026583277187782180074213716005 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-11243871231098206016024432555181270450176208185873307870402300235774724827159687599980329660816167771727555479818979769427539170378834756 : Int) * (108487964773662295893812026325104285443063366729996256798935108051778895697650750973901501417443518633497813026583277187782180074213716005 : Int) = (-22487742462196412032048865110362540900352416371746615740804600471549449654319375199960659321632335543455110959637959538855078340757669512 : Int) * 1 * 108487964773662295893812026325104285443063366729996256798935108051778895697650750973901501417443518633497813026583277187782180074213716005 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G037082P04LogY * q11EdgeS005G037082P04LogH0)) = N3.frac (-22487742462196412032048865110362540900352416371746615740804600471549449654319375199960659321632335543455110959637959538855078340757669512) (108487964773662295893812026325104285443063366729996256798935108051778895697650750973901501417443518633497813026583277187782180074213716005) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1993182980891 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (3931570273061200310120056796943569525924428726499931895850425532747596998216139979854649380717100622082597707168265946363552822646033419451709379281 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (7836338956442566069799548440618209405595960551481405221279640116832672122421609494554410741563357753101382558390406237492351336638957941139963843420726894319371 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (205840274661 : Int) * (5785810860976149409714955198699058904437398106866133571824928103407133362088826588552712977444507660537883734565007549572868385738445521 : Int) * (7836338956442566069799548440618209405595960551481405221279640116832672122421609494554410741563357753101382558390406237492351336638957941139963843420726894319371 : Int) = (1190952896759927481065899399819524114771611777997526364383556171811902141159020429666890077753876554731036538918545573363617801754005321349825243381 : Int) * 1993182980891 * 3931570273061200310120056796943569525924428726499931895850425532747596998216139979854649380717100622082597707168265946363552822646033419451709379281 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G037082P04LogY) * q11EdgeS005G037082P04LogP6) = N3.frac (1190952896759927481065899399819524114771611777997526364383556171811902141159020429666890077753876554731036538918545573363617801754005321349825243381) (7836338956442566069799548440618209405595960551481405221279640116832672122421609494554410741563357753101382558390406237492351336638957941139963843420726894319371) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1993182980891 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1993182980891 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (3972778395313532471153881 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-205840274661 : Int) * (-205840274661 : Int) * (3972778395313532471153881 : Int) = (42370218672515918664921 : Int) * 1993182980891 * 1993182980891 := by decide +kernel
  have hBridge37 : (q11EdgeS005G037082P04LogY * q11EdgeS005G037082P04LogY) = N3.frac (42370218672515918664921) (3972778395313532471153881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G037082P04LogY ^ 2) = (q11EdgeS005G037082P04LogY * q11EdgeS005G037082P04LogY) := pow_two q11EdgeS005G037082P04LogY
  have hBridge39 : (q11EdgeS005G037082P04LogY ^ 2) = N3.frac (42370218672515918664921) (3972778395313532471153881) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (3972778395313532471153881 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (3972778395313532471153881 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 3972778395313532471153881 - (42370218672515918664921 : Int) * 1) * (3972778395313532471153881 : Int) = (3930408176641016552488960 : Int) * 1 * 3972778395313532471153881 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G037082P04LogY ^ 2)) = N3.frac (3930408176641016552488960) (3972778395313532471153881) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (7836338956442566069799548440618209405595960551481405221279640116832672122421609494554410741563357753101382558390406237492351336638957941139963843420726894319371 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (3972778395313532471153881 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (7752763342064451971085941030132766854715344501249507913471711201502074780978250749815199118538543423231632489092144012374719185673534999442683854431270060687360 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (3930408176641016552488960 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1190952896759927481065899399819524114771611777997526364383556171811902141159020429666890077753876554731036538918545573363617801754005321349825243381 : Int) * 3972778395313532471153881 * (7752763342064451971085941030132766854715344501249507913471711201502074780978250749815199118538543423231632489092144012374719185673534999442683854431270060687360 : Int) = (1190952896759927481065899399819524114771611777997526364383556171811902141159020429666890077753876554731036538918545573363617801754005321349825243381 : Int) * 7836338956442566069799548440618209405595960551481405221279640116832672122421609494554410741563357753101382558390406237492351336638957941139963843420726894319371 * (3930408176641016552488960 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G037082P04LogY) * q11EdgeS005G037082P04LogP6) / ((1 : Rat) - (q11EdgeS005G037082P04LogY ^ 2))) = N3.frac (1190952896759927481065899399819524114771611777997526364383556171811902141159020429666890077753876554731036538918545573363617801754005321349825243381) (7752763342064451971085941030132766854715344501249507913471711201502074780978250749815199118538543423231632489092144012374719185673534999442683854431270060687360) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (7752763342064451971085941030132766854715344501249507913471711201502074780978250749815199118538543423231632489092144012374719185673534999442683854431270060687360 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (3876381671032225985542970515066383427357672250624753956735855600751037390489125374907599559269271711615816244546072006187359592836767499721341927215635030343680 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (1190952896759927481065899399819524114771611777997526364383556171811902141159020429666890077753876554731036538918545573363617801754005321349825243381 : Int) * (3876381671032225985542970515066383427357672250624753956735855600751037390489125374907599559269271711615816244546072006187359592836767499721341927215635030343680 : Int) = (1190952896759927481065899399819524114771611777997526364383556171811902141159020429666890077753876554731036538918545573363617801754005321349825243381 : Int) * 1 * 7752763342064451971085941030132766854715344501249507913471711201502074780978250749815199118538543423231632489092144012374719185673534999442683854431270060687360 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G037082P04LogY) * q11EdgeS005G037082P04LogP6) / ((1 : Rat) - (q11EdgeS005G037082P04LogY ^ 2)))) = N3.frac (1190952896759927481065899399819524114771611777997526364383556171811902141159020429666890077753876554731036538918545573363617801754005321349825243381) (3876381671032225985542970515066383427357672250624753956735855600751037390489125374907599559269271711615816244546072006187359592836767499721341927215635030343680) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge61 : (q11EdgeS005G037082P04LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS005G037082P04LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge62 : (q11EdgeS005G037082P04LogK : Rat) = N3.frac (0) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G037082P04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((223417838279 : Int) * 1099511627776 - (893671353115 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := by decide +kernel
  have hBridge71 : (q11EdgeS005G037082P04LogUp - q11EdgeS005G037082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (893671353115 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (893671353115 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 1099511627776 * (893671353115 : Int) = (1 : Int) * 1099511627776 * (893671353115 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G037082P04LogUp - q11EdgeS005G037082P04LogDown) / q11EdgeS005G037082P04LogDown) = N3.frac (1) (893671353115) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (108487964773662295893812026325104285443063366729996256798935108051778895697650750973901501417443518633497813026583277187782180074213716005 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (3876381671032225985542970515066383427357672250624753956735855600751037390489125374907599559269271711615816244546072006187359592836767499721341927215635030343680 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (42640198381354485840972675665730217700934394756872293524094411608261411295380379123983595151961988827773978690006792068060955521204442496934761199371985333780480 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-22487742462196412032048865110362540900352416371746615740804600471549449654319375199960659321632335543455110959637959538855078340757669512 : Int) * 3876381671032225985542970515066383427357672250624753956735855600751037390489125374907599559269271711615816244546072006187359592836767499721341927215635030343680 - (1190952896759927481065899399819524114771611777997526364383556171811902141159020429666890077753876554731036538918545573363617801754005321349825243381 : Int) * 108487964773662295893812026325104285443063366729996256798935108051778895697650750973901501417443518633497813026583277187782180074213716005) * (42640198381354485840972675665730217700934394756872293524094411608261411295380379123983595151961988827773978690006792068060955521204442496934761199371985333780480 : Int) = (-8838600684774516873364996642607815664860799476375978072969010976084231942117057499814271922380679726629648054944664437220657664944142528466461218098311348535943 : Int) * 108487964773662295893812026325104285443063366729996256798935108051778895697650750973901501417443518633497813026583277187782180074213716005 * 3876381671032225985542970515066383427357672250624753956735855600751037390489125374907599559269271711615816244546072006187359592836767499721341927215635030343680 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G037082P04LogY * q11EdgeS005G037082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS005G037082P04LogY) * q11EdgeS005G037082P04LogP6) / ((1 : Rat) - (q11EdgeS005G037082P04LogY ^ 2))))) = N3.frac (-8838600684774516873364996642607815664860799476375978072969010976084231942117057499814271922380679726629648054944664437220657664944142528466461218098311348535943) (42640198381354485840972675665730217700934394756872293524094411608261411295380379123983595151961988827773978690006792068060955521204442496934761199371985333780480) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G037082P04LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (42640198381354485840972675665730217700934394756872293524094411608261411295380379123983595151961988827773978690006792068060955521204442496934761199371985333780480 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (42640198381354485840972675665730217700934394756872293524094411608261411295380379123983595151961988827773978690006792068060955521204442496934761199371985333780480 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-8838600684774516873364996642607815664860799476375978072969010976084231942117057499814271922380679726629648054944664437220657664944142528466461218098311348535943 : Int) * 1 + (0 : Int) * 42640198381354485840972675665730217700934394756872293524094411608261411295380379123983595151961988827773978690006792068060955521204442496934761199371985333780480) * (42640198381354485840972675665730217700934394756872293524094411608261411295380379123983595151961988827773978690006792068060955521204442496934761199371985333780480 : Int) = (-8838600684774516873364996642607815664860799476375978072969010976084231942117057499814271922380679726629648054944664437220657664944142528466461218098311348535943 : Int) * 42640198381354485840972675665730217700934394756872293524094411608261411295380379123983595151961988827773978690006792068060955521204442496934761199371985333780480 * 1 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G037082P04LogY * q11EdgeS005G037082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS005G037082P04LogY) * q11EdgeS005G037082P04LogP6) / ((1 : Rat) - (q11EdgeS005G037082P04LogY ^ 2))))) + ((q11EdgeS005G037082P04LogK : Rat) * L2.lo)) = N3.frac (-8838600684774516873364996642607815664860799476375978072969010976084231942117057499814271922380679726629648054944664437220657664944142528466461218098311348535943) (42640198381354485840972675665730217700934394756872293524094411608261411295380379123983595151961988827773978690006792068060955521204442496934761199371985333780480) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (108487964773662295893812026325104285443063366729996256798935108051778895697650750973901501417443518633497813026583277187782180074213716005 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (3876381671032225985542970515066383427357672250624753956735855600751037390489125374907599559269271711615816244546072006187359592836767499721341927215635030343680 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (42640198381354485840972675665730217700934394756872293524094411608261411295380379123983595151961988827773978690006792068060955521204442496934761199371985333780480 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-22487742462196412032048865110362540900352416371746615740804600471549449654319375199960659321632335543455110959637959538855078340757669512 : Int) * 3876381671032225985542970515066383427357672250624753956735855600751037390489125374907599559269271711615816244546072006187359592836767499721341927215635030343680 + (1190952896759927481065899399819524114771611777997526364383556171811902141159020429666890077753876554731036538918545573363617801754005321349825243381 : Int) * 108487964773662295893812026325104285443063366729996256798935108051778895697650750973901501417443518633497813026583277187782180074213716005) * (42640198381354485840972675665730217700934394756872293524094411608261411295380379123983595151961988827773978690006792068060955521204442496934761199371985333780480 : Int) = (-8838600684748315909636278238024365878064769945851002613853065396067793706337195652708773472928008144919062770740581633364449662330142936827873101028615193181561 : Int) * 108487964773662295893812026325104285443063366729996256798935108051778895697650750973901501417443518633497813026583277187782180074213716005 * 3876381671032225985542970515066383427357672250624753956735855600751037390489125374907599559269271711615816244546072006187359592836767499721341927215635030343680 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G037082P04LogY * q11EdgeS005G037082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G037082P04LogY) * q11EdgeS005G037082P04LogP6) / ((1 : Rat) - (q11EdgeS005G037082P04LogY ^ 2))))) = N3.frac (-8838600684748315909636278238024365878064769945851002613853065396067793706337195652708773472928008144919062770740581633364449662330142936827873101028615193181561) (42640198381354485840972675665730217700934394756872293524094411608261411295380379123983595151961988827773978690006792068060955521204442496934761199371985333780480) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (42640198381354485840972675665730217700934394756872293524094411608261411295380379123983595151961988827773978690006792068060955521204442496934761199371985333780480 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (893671353115 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (42640198381354485840972675665730217700934394756872293524094411608261411295380379123983595151961988827773978690006792068060955521204442496934761199371985333780480 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-8838600684748315909636278238024365878064769945851002613853065396067793706337195652708773472928008144919062770740581633364449662330142936827873101028615193181561 : Int) * 893671353115 + (1 : Int) * 42640198381354485840972675665730217700934394756872293524094411608261411295380379123983595151961988827773978690006792068060955521204442496934761199371985333780480) * (42640198381354485840972675665730217700934394756872293524094411608261411295380379123983595151961988827773978690006792068060955521204442496934761199371985333780480 : Int) = (-8838600684700602398139320326675916829300577795346820236364580185428040087218233309628386392791022842072269292959278366339891791825999339854783230881429859679609 : Int) * 42640198381354485840972675665730217700934394756872293524094411608261411295380379123983595151961988827773978690006792068060955521204442496934761199371985333780480 * 893671353115 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G037082P04LogY * q11EdgeS005G037082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G037082P04LogY) * q11EdgeS005G037082P04LogP6) / ((1 : Rat) - (q11EdgeS005G037082P04LogY ^ 2))))) + ((q11EdgeS005G037082P04LogUp - q11EdgeS005G037082P04LogDown) / q11EdgeS005G037082P04LogDown)) = N3.frac (-8838600684700602398139320326675916829300577795346820236364580185428040087218233309628386392791022842072269292959278366339891791825999339854783230881429859679609) (42640198381354485840972675665730217700934394756872293524094411608261411295380379123983595151961988827773978690006792068060955521204442496934761199371985333780480) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G037082P04LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (42640198381354485840972675665730217700934394756872293524094411608261411295380379123983595151961988827773978690006792068060955521204442496934761199371985333780480 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (42640198381354485840972675665730217700934394756872293524094411608261411295380379123983595151961988827773978690006792068060955521204442496934761199371985333780480 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-8838600684700602398139320326675916829300577795346820236364580185428040087218233309628386392791022842072269292959278366339891791825999339854783230881429859679609 : Int) * 1 + (0 : Int) * 42640198381354485840972675665730217700934394756872293524094411608261411295380379123983595151961988827773978690006792068060955521204442496934761199371985333780480) * (42640198381354485840972675665730217700934394756872293524094411608261411295380379123983595151961988827773978690006792068060955521204442496934761199371985333780480 : Int) = (-8838600684700602398139320326675916829300577795346820236364580185428040087218233309628386392791022842072269292959278366339891791825999339854783230881429859679609 : Int) * 42640198381354485840972675665730217700934394756872293524094411608261411295380379123983595151961988827773978690006792068060955521204442496934761199371985333780480 * 1 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G037082P04LogY * q11EdgeS005G037082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G037082P04LogY) * q11EdgeS005G037082P04LogP6) / ((1 : Rat) - (q11EdgeS005G037082P04LogY ^ 2))))) + ((q11EdgeS005G037082P04LogUp - q11EdgeS005G037082P04LogDown) / q11EdgeS005G037082P04LogDown)) + ((q11EdgeS005G037082P04LogK : Rat) * L2.hi)) = N3.frac (-8838600684700602398139320326675916829300577795346820236364580185428040087218233309628386392791022842072269292959278366339891791825999339854783230881429859679609) (42640198381354485840972675665730217700934394756872293524094411608261411295380379123983595151961988827773978690006792068060955521204442496934761199371985333780480) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (42640198381354485840972675665730217700934394756872293524094411608261411295380379123983595151961988827773978690006792068060955521204442496934761199371985333780480 : Nat) := by decide +kernel
  have hInt114 : (-227910389611 : Int) * 42640198381354485840972675665730217700934394756872293524094411608261411295380379123983595151961988827773978690006792068060955521204442496934761199371985333780480 ≤ (-8838600684774516873364996642607815664860799476375978072969010976084231942117057499814271922380679726629648054944664437220657664944142528466461218098311348535943 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (-8838600684774516873364996642607815664860799476375978072969010976084231942117057499814271922380679726629648054944664437220657664944142528466461218098311348535943 : Int) * 1099511627776 < ((-227910389611 : Int)+1) * 42640198381354485840972675665730217700934394756872293524094411608261411295380379123983595151961988827773978690006792068060955521204442496934761199371985333780480 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G037082P04LogY * q11EdgeS005G037082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS005G037082P04LogY) * q11EdgeS005G037082P04LogP6) / ((1 : Rat) - (q11EdgeS005G037082P04LogY ^ 2))))) + ((q11EdgeS005G037082P04LogK : Rat) * L2.lo))) = N3.frac (-227910389611) 1099511627776 := root129_rdn_cert (-227910389611 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (42640198381354485840972675665730217700934394756872293524094411608261411295380379123983595151961988827773978690006792068060955521204442496934761199371985333780480 : Nat) := by decide +kernel
  have hInt118 : ((-227910389608 : Int)-1) * 42640198381354485840972675665730217700934394756872293524094411608261411295380379123983595151961988827773978690006792068060955521204442496934761199371985333780480 < (-8838600684700602398139320326675916829300577795346820236364580185428040087218233309628386392791022842072269292959278366339891791825999339854783230881429859679609 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (-8838600684700602398139320326675916829300577795346820236364580185428040087218233309628386392791022842072269292959278366339891791825999339854783230881429859679609 : Int) * 1099511627776 ≤ (-227910389608 : Int) * 42640198381354485840972675665730217700934394756872293524094411608261411295380379123983595151961988827773978690006792068060955521204442496934761199371985333780480 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G037082P04LogY * q11EdgeS005G037082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G037082P04LogY) * q11EdgeS005G037082P04LogP6) / ((1 : Rat) - (q11EdgeS005G037082P04LogY ^ 2))))) + ((q11EdgeS005G037082P04LogUp - q11EdgeS005G037082P04LogDown) / q11EdgeS005G037082P04LogDown)) + ((q11EdgeS005G037082P04LogK : Rat) * L2.hi))) = N3.frac (-227910389608) 1099511627776 := root129_rup_cert (-227910389608 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G037082P04LogPositive.lo = N3.frac (-227910389611) (1099511627776) := by simp only [q11EdgeS005G037082P04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G037082P04LogPositive.hi = N3.frac (-28488798701) (137438953472) := by simp only [q11EdgeS005G037082P04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (-227910389611 : Int) * 1099511627776 = (-227910389611 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G037082P04LogY * q11EdgeS005G037082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS005G037082P04LogY) * q11EdgeS005G037082P04LogP6) / ((1 : Rat) - (q11EdgeS005G037082P04LogY ^ 2))))) + ((q11EdgeS005G037082P04LogK : Rat) * L2.lo))) = q11EdgeS005G037082P04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (-227910389608 : Int) * 137438953472 = (-28488798701 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G037082P04LogY * q11EdgeS005G037082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G037082P04LogY) * q11EdgeS005G037082P04LogP6) / ((1 : Rat) - (q11EdgeS005G037082P04LogY ^ 2))))) + ((q11EdgeS005G037082P04LogUp - q11EdgeS005G037082P04LogDown) / q11EdgeS005G037082P04LogDown)) + ((q11EdgeS005G037082P04LogK : Rat) * L2.hi))) = q11EdgeS005G037082P04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G037082P04LogValue : QI := ⟨((-227910389611 : Rat) / 1099511627776), ((-28488798701 : Rat) / 137438953472)⟩
theorem q11EdgeS005G037082P04LogValue_exact : logI q11EdgeS005G037082P04LogArgument = q11EdgeS005G037082P04LogValue := by
  refine q11LogI082_exact q11EdgeS005G037082P04LogArgument q11EdgeS005G037082P04LogK q11EdgeS005G037082P04LogPositive q11EdgeS005G037082P04LogValue q11EdgeS005G037082P04LogK_exact q11EdgeS005G037082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G037082P04LogArgument = N3.frac (561369237080390332059074135589199983598201) (690670011401458990954349657763480025000000) := by simp only [q11EdgeS005G037082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (690670011401458990954349657763480025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 690670011401458990954349657763480025000000 < (561369237080390332059074135589199983598201 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G037082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G037082P04LogPositive.lo = N3.frac (-227910389611) (1099511627776) := by simp only [q11EdgeS005G037082P04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G037082P04LogPositive.hi = N3.frac (-28488798701) (137438953472) := by simp only [q11EdgeS005G037082P04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G037082P04LogValue.lo = N3.frac (-227910389611) (1099511627776) := by simp only [q11EdgeS005G037082P04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G037082P04LogValue.hi = N3.frac (-28488798701) (137438953472) := by simp only [q11EdgeS005G037082P04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (-227910389611 : Int) * 1099511627776 = (-227910389611 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G037082P04LogPositive.lo = q11EdgeS005G037082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (-28488798701 : Int) * 137438953472 = (-28488798701 : Int) * 137438953472 := by decide +kernel
  have hBridge20 : q11EdgeS005G037082P04LogPositive.hi = q11EdgeS005G037082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G037082P04AtanMagnitude : Rat := ((740135867232934394101 : Rat) / 116482338213750000000)
def q11EdgeS005G037082P04AtanReduced : Rat := ((116482338213750000000 : Rat) / 740135867232934394101)
def q11EdgeS005G037082P04AtanRatio : Rat := ((-274206514377934394101 : Rat) / 3077025807145487576404)
def q11EdgeS005G037082P04AtanDown : Rat := ((-12247754401 : Rat) / 137438953472)
def q11EdgeS005G037082P04AtanUp : Rat := ((-97982035207 : Rat) / 1099511627776)
def q11EdgeS005G037082P04AtanIndex : Nat := 1
theorem q11EdgeS005G037082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G037082P04AtanArgument = q11EdgeS005G037082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS005G037082P04AtanArgument = N3.frac (-740135867232934394101) (116482338213750000000) := by simp only [q11EdgeS005G037082P04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (116482338213750000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-740135867232934394101 : Int) * 1 < (0 : Int) * 116482338213750000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G037082P04AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G037082P04AtanArgument) = N3.frac (740135867232934394101) (116482338213750000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-740135867232934394101) (116482338213750000000))
  have hBridge8 : q11EdgeS005G037082P04AtanMagnitude = N3.frac (740135867232934394101) (116482338213750000000) := by simp only [q11EdgeS005G037082P04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (116482338213750000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (116482338213750000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (740135867232934394101 : Int) * 116482338213750000000 = (740135867232934394101 : Int) * 116482338213750000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G037082P04AtanArgument) = q11EdgeS005G037082P04AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G037082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS005G037082P04AtanMagnitude = q11EdgeS005G037082P04AtanReduced := by
  have hBridge1 : q11EdgeS005G037082P04AtanMagnitude = N3.frac (740135867232934394101) (116482338213750000000) := by simp only [q11EdgeS005G037082P04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (116482338213750000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 116482338213750000000 < (740135867232934394101 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G037082P04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (116482338213750000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (740135867232934394101 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (740135867232934394101 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 116482338213750000000 * (740135867232934394101 : Int) = (116482338213750000000 : Int) * 1 * (740135867232934394101 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G037082P04AtanMagnitude) = N3.frac (116482338213750000000) (740135867232934394101) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G037082P04AtanReduced = N3.frac (116482338213750000000) (740135867232934394101) := by simp only [q11EdgeS005G037082P04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (740135867232934394101 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (740135867232934394101 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (116482338213750000000 : Int) * 740135867232934394101 = (116482338213750000000 : Int) * 740135867232934394101 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G037082P04AtanMagnitude) = q11EdgeS005G037082P04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G037082P04AtanIndex_exact : atIdx q11EdgeS005G037082P04AtanReduced = q11EdgeS005G037082P04AtanIndex := by
  have hBridge1 : q11EdgeS005G037082P04AtanReduced = N3.frac (116482338213750000000) (740135867232934394101) := by simp only [q11EdgeS005G037082P04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (740135867232934394101 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 740135867232934394101 ≤ (116482338213750000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G037082P04AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (740135867232934394101 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (116482338213750000000 : Int) * 8 < (3 : Int) * 740135867232934394101 := by decide +kernel
  have hBridge25 : q11EdgeS005G037082P04AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G037082P04AtanIndex]
theorem q11EdgeS005G037082P04AtanRatio_exact : (q11EdgeS005G037082P04AtanReduced - (q11EdgeS005G037082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS005G037082P04AtanReduced * ((q11EdgeS005G037082P04AtanIndex : Rat) / 4)) = q11EdgeS005G037082P04AtanRatio := by
  have hBridge1 : q11EdgeS005G037082P04AtanReduced = N3.frac (116482338213750000000) (740135867232934394101) := by simp only [q11EdgeS005G037082P04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G037082P04AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G037082P04AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G037082P04AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G037082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (740135867232934394101 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2960543468931737576404 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((116482338213750000000 : Int) * 4 - (1 : Int) * 740135867232934394101) * (2960543468931737576404 : Int) = (-274206514377934394101 : Int) * 740135867232934394101 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G037082P04AtanReduced - ((q11EdgeS005G037082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (-274206514377934394101) (2960543468931737576404) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (740135867232934394101 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (740135867232934394101 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (116482338213750000000 : Int) * (1 : Int) * (740135867232934394101 : Int) = (29120584553437500000 : Int) * 740135867232934394101 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G037082P04AtanReduced * ((q11EdgeS005G037082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (29120584553437500000) (740135867232934394101) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (740135867232934394101 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (740135867232934394101 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 740135867232934394101 + (29120584553437500000 : Int) * 1) * (740135867232934394101 : Int) = (769256451786371894101 : Int) * 1 * 740135867232934394101 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G037082P04AtanReduced * ((q11EdgeS005G037082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (769256451786371894101) (740135867232934394101) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2960543468931737576404 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (740135867232934394101 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (3077025807145487576404 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (769256451786371894101 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-274206514377934394101 : Int) * 740135867232934394101 * (3077025807145487576404 : Int) = (-274206514377934394101 : Int) * 2960543468931737576404 * (769256451786371894101 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G037082P04AtanReduced - ((q11EdgeS005G037082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G037082P04AtanReduced * ((q11EdgeS005G037082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-274206514377934394101) (3077025807145487576404) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G037082P04AtanRatio = N3.frac (-274206514377934394101) (3077025807145487576404) := by simp only [q11EdgeS005G037082P04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (3077025807145487576404 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (3077025807145487576404 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-274206514377934394101 : Int) * 3077025807145487576404 = (-274206514377934394101 : Int) * 3077025807145487576404 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G037082P04AtanReduced - ((q11EdgeS005G037082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G037082P04AtanReduced * ((q11EdgeS005G037082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G037082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G037082P04AtanDown_exact : rdn q11EdgeS005G037082P04AtanRatio = q11EdgeS005G037082P04AtanDown := by
  have hBridge1 : q11EdgeS005G037082P04AtanRatio = N3.frac (-274206514377934394101) (3077025807145487576404) := by simp only [q11EdgeS005G037082P04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (3077025807145487576404 : Nat) := by decide +kernel
  have hInt3 : (-97982035208 : Int) * 3077025807145487576404 ≤ (-274206514377934394101 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-274206514377934394101 : Int) * 1099511627776 < ((-97982035208 : Int)+1) * 3077025807145487576404 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G037082P04AtanRatio) = N3.frac (-97982035208) 1099511627776 := root129_rdn_cert (-97982035208 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G037082P04AtanDown = N3.frac (-12247754401) (137438953472) := by simp only [q11EdgeS005G037082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-97982035208 : Int) * 137438953472 = (-12247754401 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G037082P04AtanRatio) = q11EdgeS005G037082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G037082P04AtanUp_exact : rup q11EdgeS005G037082P04AtanRatio = q11EdgeS005G037082P04AtanUp := by
  have hBridge1 : q11EdgeS005G037082P04AtanRatio = N3.frac (-274206514377934394101) (3077025807145487576404) := by simp only [q11EdgeS005G037082P04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (3077025807145487576404 : Nat) := by decide +kernel
  have hInt3 : ((-97982035207 : Int)-1) * 3077025807145487576404 < (-274206514377934394101 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-274206514377934394101 : Int) * 1099511627776 ≤ (-97982035207 : Int) * 3077025807145487576404 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G037082P04AtanRatio) = N3.frac (-97982035207) 1099511627776 := root129_rup_cert (-97982035207 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G037082P04AtanUp = N3.frac (-97982035207) (1099511627776) := by simp only [q11EdgeS005G037082P04AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-97982035207 : Int) * 1099511627776 = (-97982035207 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G037082P04AtanRatio) = q11EdgeS005G037082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G037082P04AtanH0 : Rat := ((8311050980438633537760636128032338477533363171470983749123183489788916123142777413015719935323034757384534708362757 : Rat) / (3465 * 2 ^ 370))
def q11EdgeS005G037082P04AtanH1 : Rat := ((146351827954107962822516219097769439510522072719582179075308441587821238133810711706571475003 : Rat) / (3465 * 2 ^ 296))
def q11EdgeS005G037082P04AtanH2 : Rat := ((4644478735317994580426342047871832081896561789693633743666359526105477 : Rat) / (3465 * 2 ^ 222))
def q11EdgeS005G037082P04AtanH3 : Rat := ((35107613813468577690261122116310846742517231039 : Rat) / (693 * 2 ^ 148))
def q11EdgeS005G037082P04AtanH4 : Rat := ((206434057855459455583415 : Rat) / (99 * 2 ^ 74))
def q11EdgeS005G037082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G037082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G037082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G037082P04AtanP1 : Rat := ((150007487867214868801 : Rat) / (1 * 2 ^ 74))
def q11EdgeS005G037082P04AtanP2 : Rat := ((22502246416232616067807054843535643177601 : Rat) / (1 * 2 ^ 148))
def q11EdgeS005G037082P04AtanP3 : Rat := ((3375505456268093417348498477890259613919595079917401956926401 : Rat) / (1 * 2 ^ 222))
def q11EdgeS005G037082P04AtanP4 : Rat := ((506351093776853613212284735899932751259618368357084195721026505956996496428115201 : Rat) / (1 * 2 ^ 296))
def q11EdgeS005G037082P04AtanP5 : Rat := ((75956455556282346641781784513281902890366551564619429651645799930120181457526199046434476162928744001 : Rat) / (1 * 2 ^ 370))
def q11EdgeS005G037082P04AtanP6 : Rat := ((11394037085295669522026957411478129576719341966061330455326911820469565548549370486468327739436229000133748115738930812801 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS005G037082P04AtanH6_exact : hsum (-q11EdgeS005G037082P04AtanDown ^ 2) 6 0 = q11EdgeS005G037082P04AtanH6 := by
  have hBridge1 : q11EdgeS005G037082P04AtanDown = N3.frac (-12247754401) (137438953472) := by simp only [q11EdgeS005G037082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-12247754401 : Int) * (-12247754401 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (150007487867214868801 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G037082P04AtanDown * q11EdgeS005G037082P04AtanDown) = N3.frac (150007487867214868801) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082P04AtanDown ^ 2) = (q11EdgeS005G037082P04AtanDown * q11EdgeS005G037082P04AtanDown) := pow_two q11EdgeS005G037082P04AtanDown
  have hBridge8 : (q11EdgeS005G037082P04AtanDown ^ 2) = N3.frac (150007487867214868801) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G037082P04AtanDown ^ 2)) = N3.frac (-150007487867214868801) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (150007487867214868801) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G037082P04AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G037082P04AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G037082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G037082P04AtanH5_exact : hsum (-q11EdgeS005G037082P04AtanDown ^ 2) 5 1 = q11EdgeS005G037082P04AtanH5 := by
  have hBridge1 : q11EdgeS005G037082P04AtanDown = N3.frac (-12247754401) (137438953472) := by simp only [q11EdgeS005G037082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-12247754401 : Int) * (-12247754401 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (150007487867214868801 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G037082P04AtanDown * q11EdgeS005G037082P04AtanDown) = N3.frac (150007487867214868801) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082P04AtanDown ^ 2) = (q11EdgeS005G037082P04AtanDown * q11EdgeS005G037082P04AtanDown) := pow_two q11EdgeS005G037082P04AtanDown
  have hBridge8 : (q11EdgeS005G037082P04AtanDown ^ 2) = N3.frac (150007487867214868801) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G037082P04AtanDown ^ 2)) = N3.frac (-150007487867214868801) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (150007487867214868801) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G037082P04AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G037082P04AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G037082P04AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G037082P04AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-150007487867214868801 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G037082P04AtanDown ^ 2)) * q11EdgeS005G037082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G037082P04AtanDown ^ 2)) * q11EdgeS005G037082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G037082P04AtanDown ^ 2)) * q11EdgeS005G037082P04AtanH6)) = q11EdgeS005G037082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G037082P04AtanDown ^ 2) 5 0 q11EdgeS005G037082P04AtanH6 q11EdgeS005G037082P04AtanH5 q11EdgeS005G037082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_6fdc7e7b298552e9 : q11EdgeS005G037082P04AtanH4 = N3.frac (206434057855459455583415) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS005G037082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082P04AtanH4_exact : hsum (-q11EdgeS005G037082P04AtanDown ^ 2) 4 2 = q11EdgeS005G037082P04AtanH4 := by
  have hBridge1 : q11EdgeS005G037082P04AtanDown = N3.frac (-12247754401) (137438953472) := by simp only [q11EdgeS005G037082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-12247754401 : Int) * (-12247754401 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (150007487867214868801 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G037082P04AtanDown * q11EdgeS005G037082P04AtanDown) = N3.frac (150007487867214868801) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082P04AtanDown ^ 2) = (q11EdgeS005G037082P04AtanDown * q11EdgeS005G037082P04AtanDown) := pow_two q11EdgeS005G037082P04AtanDown
  have hBridge8 : (q11EdgeS005G037082P04AtanDown ^ 2) = N3.frac (150007487867214868801) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G037082P04AtanDown ^ 2)) = N3.frac (-150007487867214868801) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (150007487867214868801) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G037082P04AtanH4 = N3.frac (206434057855459455583415) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_6fdc7e7b298552e9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G037082P04AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G037082P04AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-150007487867214868801 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-150007487867214868801 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G037082P04AtanDown ^ 2)) * q11EdgeS005G037082P04AtanH5) = N3.frac (-150007487867214868801) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-150007487867214868801 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (206434057855459455583415 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G037082P04AtanDown ^ 2)) * q11EdgeS005G037082P04AtanH5)) = N3.frac (206434057855459455583415) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (206434057855459455583415 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (206434057855459455583415 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G037082P04AtanDown ^ 2)) * q11EdgeS005G037082P04AtanH5)) = q11EdgeS005G037082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G037082P04AtanDown ^ 2) 4 1 q11EdgeS005G037082P04AtanH5 q11EdgeS005G037082P04AtanH4 q11EdgeS005G037082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_578a537e8112b19a : q11EdgeS005G037082P04AtanH3 = N3.frac (35107613813468577690261122116310846742517231039) (((693 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS005G037082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082P04AtanH3_exact : hsum (-q11EdgeS005G037082P04AtanDown ^ 2) 3 3 = q11EdgeS005G037082P04AtanH3 := by
  have hBridge1 : q11EdgeS005G037082P04AtanDown = N3.frac (-12247754401) (137438953472) := by simp only [q11EdgeS005G037082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-12247754401 : Int) * (-12247754401 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (150007487867214868801 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G037082P04AtanDown * q11EdgeS005G037082P04AtanDown) = N3.frac (150007487867214868801) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082P04AtanDown ^ 2) = (q11EdgeS005G037082P04AtanDown * q11EdgeS005G037082P04AtanDown) := pow_two q11EdgeS005G037082P04AtanDown
  have hBridge8 : (q11EdgeS005G037082P04AtanDown ^ 2) = N3.frac (150007487867214868801) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G037082P04AtanDown ^ 2)) = N3.frac (-150007487867214868801) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (150007487867214868801) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G037082P04AtanH3 = N3.frac (35107613813468577690261122116310846742517231039) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_578a537e8112b19a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G037082P04AtanH4 = N3.frac (206434057855459455583415) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_6fdc7e7b298552e9
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-150007487867214868801 : Int) * (206434057855459455583415 : Int) * (((99 * 2 ^ 148 : Nat) : Int) : Int) = (-30966654429132766561636518223451126136535415 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G037082P04AtanDown ^ 2)) * q11EdgeS005G037082P04AtanH4) = N3.frac (-30966654429132766561636518223451126136535415) (((99 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 148 : Nat) : Int) + (-30966654429132766561636518223451126136535415 : Int) * 7) * (((693 * 2 ^ 148 : Nat) : Int) : Int) = (35107613813468577690261122116310846742517231039 : Int) * 7 * ((99 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G037082P04AtanDown ^ 2)) * q11EdgeS005G037082P04AtanH4)) = N3.frac (35107613813468577690261122116310846742517231039) (((693 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (35107613813468577690261122116310846742517231039 : Int) * ((693 * 2 ^ 148 : Nat) : Int) = (35107613813468577690261122116310846742517231039 : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G037082P04AtanDown ^ 2)) * q11EdgeS005G037082P04AtanH4)) = q11EdgeS005G037082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G037082P04AtanDown ^ 2) 3 2 q11EdgeS005G037082P04AtanH4 q11EdgeS005G037082P04AtanH3 q11EdgeS005G037082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_ea39b58895ec2e58 : q11EdgeS005G037082P04AtanH2 = N3.frac (4644478735317994580426342047871832081896561789693633743666359526105477) (((3465 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS005G037082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082P04AtanH2_exact : hsum (-q11EdgeS005G037082P04AtanDown ^ 2) 2 4 = q11EdgeS005G037082P04AtanH2 := by
  have hBridge1 : q11EdgeS005G037082P04AtanDown = N3.frac (-12247754401) (137438953472) := by simp only [q11EdgeS005G037082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-12247754401 : Int) * (-12247754401 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (150007487867214868801 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G037082P04AtanDown * q11EdgeS005G037082P04AtanDown) = N3.frac (150007487867214868801) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082P04AtanDown ^ 2) = (q11EdgeS005G037082P04AtanDown * q11EdgeS005G037082P04AtanDown) := pow_two q11EdgeS005G037082P04AtanDown
  have hBridge8 : (q11EdgeS005G037082P04AtanDown ^ 2) = N3.frac (150007487867214868801) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G037082P04AtanDown ^ 2)) = N3.frac (-150007487867214868801) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (150007487867214868801) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G037082P04AtanH2 = N3.frac (4644478735317994580426342047871832081896561789693633743666359526105477) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_ea39b58895ec2e58
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G037082P04AtanH3 = N3.frac (35107613813468577690261122116310846742517231039) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_578a537e8112b19a
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-150007487867214868801 : Int) * (35107613813468577690261122116310846742517231039 : Int) * (((693 * 2 ^ 222 : Nat) : Int) : Int) = (-5266404953170752799943663190863786462214696302304087736968189914239 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G037082P04AtanDown ^ 2)) * q11EdgeS005G037082P04AtanH3) = N3.frac (-5266404953170752799943663190863786462214696302304087736968189914239) (((693 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 222 : Nat) : Int) + (-5266404953170752799943663190863786462214696302304087736968189914239 : Int) * 5) * (((3465 * 2 ^ 222 : Nat) : Int) : Int) = (4644478735317994580426342047871832081896561789693633743666359526105477 : Int) * 5 * ((693 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G037082P04AtanDown ^ 2)) * q11EdgeS005G037082P04AtanH3)) = N3.frac (4644478735317994580426342047871832081896561789693633743666359526105477) (((3465 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (4644478735317994580426342047871832081896561789693633743666359526105477 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) = (4644478735317994580426342047871832081896561789693633743666359526105477 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G037082P04AtanDown ^ 2)) * q11EdgeS005G037082P04AtanH3)) = q11EdgeS005G037082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G037082P04AtanDown ^ 2) 2 3 q11EdgeS005G037082P04AtanH3 q11EdgeS005G037082P04AtanH2 q11EdgeS005G037082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_93912971842cb9b7 : q11EdgeS005G037082P04AtanH1 = N3.frac (146351827954107962822516219097769439510522072719582179075308441587821238133810711706571475003) (((3465 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS005G037082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082P04AtanH1_exact : hsum (-q11EdgeS005G037082P04AtanDown ^ 2) 1 5 = q11EdgeS005G037082P04AtanH1 := by
  have hBridge1 : q11EdgeS005G037082P04AtanDown = N3.frac (-12247754401) (137438953472) := by simp only [q11EdgeS005G037082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-12247754401 : Int) * (-12247754401 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (150007487867214868801 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G037082P04AtanDown * q11EdgeS005G037082P04AtanDown) = N3.frac (150007487867214868801) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082P04AtanDown ^ 2) = (q11EdgeS005G037082P04AtanDown * q11EdgeS005G037082P04AtanDown) := pow_two q11EdgeS005G037082P04AtanDown
  have hBridge8 : (q11EdgeS005G037082P04AtanDown ^ 2) = N3.frac (150007487867214868801) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G037082P04AtanDown ^ 2)) = N3.frac (-150007487867214868801) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (150007487867214868801) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G037082P04AtanH1 = N3.frac (146351827954107962822516219097769439510522072719582179075308441587821238133810711706571475003) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_93912971842cb9b7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G037082P04AtanH2 = N3.frac (4644478735317994580426342047871832081896561789693633743666359526105477) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_ea39b58895ec2e58
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-150007487867214868801 : Int) * (4644478735317994580426342047871832081896561789693633743666359526105477 : Int) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (-696706587537751529987204034282546490380801948177594017487947099948161942855156771042523077 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G037082P04AtanDown ^ 2)) * q11EdgeS005G037082P04AtanH2) = N3.frac (-696706587537751529987204034282546490380801948177594017487947099948161942855156771042523077) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) + (-696706587537751529987204034282546490380801948177594017487947099948161942855156771042523077 : Int) * 3) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (146351827954107962822516219097769439510522072719582179075308441587821238133810711706571475003 : Int) * 3 * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G037082P04AtanDown ^ 2)) * q11EdgeS005G037082P04AtanH2)) = N3.frac (146351827954107962822516219097769439510522072719582179075308441587821238133810711706571475003) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (146351827954107962822516219097769439510522072719582179075308441587821238133810711706571475003 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) = (146351827954107962822516219097769439510522072719582179075308441587821238133810711706571475003 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G037082P04AtanDown ^ 2)) * q11EdgeS005G037082P04AtanH2)) = q11EdgeS005G037082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G037082P04AtanDown ^ 2) 1 4 q11EdgeS005G037082P04AtanH2 q11EdgeS005G037082P04AtanH1 q11EdgeS005G037082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_cadd7734e68fa652 : q11EdgeS005G037082P04AtanH0 = N3.frac (8311050980438633537760636128032338477533363171470983749123183489788916123142777413015719935323034757384534708362757) (((3465 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS005G037082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082P04AtanH0_exact : hsum (-q11EdgeS005G037082P04AtanDown ^ 2) 0 6 = q11EdgeS005G037082P04AtanH0 := by
  have hBridge1 : q11EdgeS005G037082P04AtanDown = N3.frac (-12247754401) (137438953472) := by simp only [q11EdgeS005G037082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-12247754401 : Int) * (-12247754401 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (150007487867214868801 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G037082P04AtanDown * q11EdgeS005G037082P04AtanDown) = N3.frac (150007487867214868801) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082P04AtanDown ^ 2) = (q11EdgeS005G037082P04AtanDown * q11EdgeS005G037082P04AtanDown) := pow_two q11EdgeS005G037082P04AtanDown
  have hBridge8 : (q11EdgeS005G037082P04AtanDown ^ 2) = N3.frac (150007487867214868801) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G037082P04AtanDown ^ 2)) = N3.frac (-150007487867214868801) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (150007487867214868801) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G037082P04AtanH0 = N3.frac (8311050980438633537760636128032338477533363171470983749123183489788916123142777413015719935323034757384534708362757) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_cadd7734e68fa652
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G037082P04AtanH1 = N3.frac (146351827954107962822516219097769439510522072719582179075308441587821238133810711706571475003) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_93912971842cb9b7
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-150007487867214868801 : Int) * (146351827954107962822516219097769439510522072719582179075308441587821238133810711706571475003 : Int) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (-21953870056170568107703346271715589519938621263560483325598043762806651407871681744438302785866163965255696081403 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G037082P04AtanDown ^ 2)) * q11EdgeS005G037082P04AtanH1) = N3.frac (-21953870056170568107703346271715589519938621263560483325598043762806651407871681744438302785866163965255696081403) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) + (-21953870056170568107703346271715589519938621263560483325598043762806651407871681744438302785866163965255696081403 : Int) * 1) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (8311050980438633537760636128032338477533363171470983749123183489788916123142777413015719935323034757384534708362757 : Int) * 1 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G037082P04AtanDown ^ 2)) * q11EdgeS005G037082P04AtanH1)) = N3.frac (8311050980438633537760636128032338477533363171470983749123183489788916123142777413015719935323034757384534708362757) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8311050980438633537760636128032338477533363171470983749123183489788916123142777413015719935323034757384534708362757 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) = (8311050980438633537760636128032338477533363171470983749123183489788916123142777413015719935323034757384534708362757 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G037082P04AtanDown ^ 2)) * q11EdgeS005G037082P04AtanH1)) = q11EdgeS005G037082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G037082P04AtanDown ^ 2) 0 5 q11EdgeS005G037082P04AtanH1 q11EdgeS005G037082P04AtanH0 q11EdgeS005G037082P04AtanH1_exact hBridge33
theorem q11EdgeS005G037082P04AtanP0_exact : (q11EdgeS005G037082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G037082P04AtanP0 := by
  have hBridge1 : q11EdgeS005G037082P04AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G037082P04AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G037082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_18b5c3cbd7ab5de0 : q11EdgeS005G037082P04AtanP1 = N3.frac (150007487867214868801) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS005G037082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082P04AtanP1_exact : (q11EdgeS005G037082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G037082P04AtanP1 := by
  have hBridge1 : q11EdgeS005G037082P04AtanP1 = N3.frac (150007487867214868801) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_18b5c3cbd7ab5de0
  have hBridge2 : q11EdgeS005G037082P04AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G037082P04AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G037082P04AtanDown = N3.frac (-12247754401) (137438953472) := by simp only [q11EdgeS005G037082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-12247754401 : Int) * (-12247754401 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (150007487867214868801 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G037082P04AtanDown * q11EdgeS005G037082P04AtanDown) = N3.frac (150007487867214868801) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G037082P04AtanDown ^ 2) = (q11EdgeS005G037082P04AtanDown * q11EdgeS005G037082P04AtanDown) := pow_two q11EdgeS005G037082P04AtanDown
  have hBridge10 : (q11EdgeS005G037082P04AtanDown ^ 2) = N3.frac (150007487867214868801) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (150007487867214868801 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (150007487867214868801 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G037082P04AtanP0 * (q11EdgeS005G037082P04AtanDown ^ 2)) = N3.frac (150007487867214868801) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (150007487867214868801 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (150007487867214868801 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G037082P04AtanP0 * (q11EdgeS005G037082P04AtanDown ^ 2)) = q11EdgeS005G037082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G037082P04AtanDown ^ 2) 0 q11EdgeS005G037082P04AtanP0 q11EdgeS005G037082P04AtanP1 q11EdgeS005G037082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_abd6f4b198cbae5b : q11EdgeS005G037082P04AtanP2 = N3.frac (22502246416232616067807054843535643177601) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS005G037082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082P04AtanP2_exact : (q11EdgeS005G037082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G037082P04AtanP2 := by
  have hBridge1 : q11EdgeS005G037082P04AtanP2 = N3.frac (22502246416232616067807054843535643177601) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_abd6f4b198cbae5b
  have hBridge2 : q11EdgeS005G037082P04AtanP1 = N3.frac (150007487867214868801) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_18b5c3cbd7ab5de0
  have hBridge3 : q11EdgeS005G037082P04AtanDown = N3.frac (-12247754401) (137438953472) := by simp only [q11EdgeS005G037082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-12247754401 : Int) * (-12247754401 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (150007487867214868801 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G037082P04AtanDown * q11EdgeS005G037082P04AtanDown) = N3.frac (150007487867214868801) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G037082P04AtanDown ^ 2) = (q11EdgeS005G037082P04AtanDown * q11EdgeS005G037082P04AtanDown) := pow_two q11EdgeS005G037082P04AtanDown
  have hBridge10 : (q11EdgeS005G037082P04AtanDown ^ 2) = N3.frac (150007487867214868801) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (150007487867214868801 : Int) * (150007487867214868801 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (22502246416232616067807054843535643177601 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G037082P04AtanP1 * (q11EdgeS005G037082P04AtanDown ^ 2)) = N3.frac (22502246416232616067807054843535643177601) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (22502246416232616067807054843535643177601 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (22502246416232616067807054843535643177601 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G037082P04AtanP1 * (q11EdgeS005G037082P04AtanDown ^ 2)) = q11EdgeS005G037082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G037082P04AtanDown ^ 2) 1 q11EdgeS005G037082P04AtanP1 q11EdgeS005G037082P04AtanP2 q11EdgeS005G037082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_600b3efa774d6a3b : q11EdgeS005G037082P04AtanP3 = N3.frac (3375505456268093417348498477890259613919595079917401956926401) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS005G037082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082P04AtanP3_exact : (q11EdgeS005G037082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G037082P04AtanP3 := by
  have hBridge1 : q11EdgeS005G037082P04AtanP3 = N3.frac (3375505456268093417348498477890259613919595079917401956926401) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_600b3efa774d6a3b
  have hBridge2 : q11EdgeS005G037082P04AtanP2 = N3.frac (22502246416232616067807054843535643177601) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_abd6f4b198cbae5b
  have hBridge3 : q11EdgeS005G037082P04AtanDown = N3.frac (-12247754401) (137438953472) := by simp only [q11EdgeS005G037082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-12247754401 : Int) * (-12247754401 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (150007487867214868801 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G037082P04AtanDown * q11EdgeS005G037082P04AtanDown) = N3.frac (150007487867214868801) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G037082P04AtanDown ^ 2) = (q11EdgeS005G037082P04AtanDown * q11EdgeS005G037082P04AtanDown) := pow_two q11EdgeS005G037082P04AtanDown
  have hBridge10 : (q11EdgeS005G037082P04AtanDown ^ 2) = N3.frac (150007487867214868801) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (22502246416232616067807054843535643177601 : Int) * (150007487867214868801 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (3375505456268093417348498477890259613919595079917401956926401 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G037082P04AtanP2 * (q11EdgeS005G037082P04AtanDown ^ 2)) = N3.frac (3375505456268093417348498477890259613919595079917401956926401) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3375505456268093417348498477890259613919595079917401956926401 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (3375505456268093417348498477890259613919595079917401956926401 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G037082P04AtanP2 * (q11EdgeS005G037082P04AtanDown ^ 2)) = q11EdgeS005G037082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G037082P04AtanDown ^ 2) 2 q11EdgeS005G037082P04AtanP2 q11EdgeS005G037082P04AtanP3 q11EdgeS005G037082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_6af390c5276dcea5 : q11EdgeS005G037082P04AtanP4 = N3.frac (506351093776853613212284735899932751259618368357084195721026505956996496428115201) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS005G037082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082P04AtanP4_exact : (q11EdgeS005G037082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G037082P04AtanP4 := by
  have hBridge1 : q11EdgeS005G037082P04AtanP4 = N3.frac (506351093776853613212284735899932751259618368357084195721026505956996496428115201) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_6af390c5276dcea5
  have hBridge2 : q11EdgeS005G037082P04AtanP3 = N3.frac (3375505456268093417348498477890259613919595079917401956926401) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_600b3efa774d6a3b
  have hBridge3 : q11EdgeS005G037082P04AtanDown = N3.frac (-12247754401) (137438953472) := by simp only [q11EdgeS005G037082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-12247754401 : Int) * (-12247754401 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (150007487867214868801 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G037082P04AtanDown * q11EdgeS005G037082P04AtanDown) = N3.frac (150007487867214868801) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G037082P04AtanDown ^ 2) = (q11EdgeS005G037082P04AtanDown * q11EdgeS005G037082P04AtanDown) := pow_two q11EdgeS005G037082P04AtanDown
  have hBridge10 : (q11EdgeS005G037082P04AtanDown ^ 2) = N3.frac (150007487867214868801) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3375505456268093417348498477890259613919595079917401956926401 : Int) * (150007487867214868801 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (506351093776853613212284735899932751259618368357084195721026505956996496428115201 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G037082P04AtanP3 * (q11EdgeS005G037082P04AtanDown ^ 2)) = N3.frac (506351093776853613212284735899932751259618368357084195721026505956996496428115201) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (506351093776853613212284735899932751259618368357084195721026505956996496428115201 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (506351093776853613212284735899932751259618368357084195721026505956996496428115201 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G037082P04AtanP3 * (q11EdgeS005G037082P04AtanDown ^ 2)) = q11EdgeS005G037082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G037082P04AtanDown ^ 2) 3 q11EdgeS005G037082P04AtanP3 q11EdgeS005G037082P04AtanP4 q11EdgeS005G037082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_3928814210c4dce5 : q11EdgeS005G037082P04AtanP5 = N3.frac (75956455556282346641781784513281902890366551564619429651645799930120181457526199046434476162928744001) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS005G037082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082P04AtanP5_exact : (q11EdgeS005G037082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G037082P04AtanP5 := by
  have hBridge1 : q11EdgeS005G037082P04AtanP5 = N3.frac (75956455556282346641781784513281902890366551564619429651645799930120181457526199046434476162928744001) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_3928814210c4dce5
  have hBridge2 : q11EdgeS005G037082P04AtanP4 = N3.frac (506351093776853613212284735899932751259618368357084195721026505956996496428115201) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_6af390c5276dcea5
  have hBridge3 : q11EdgeS005G037082P04AtanDown = N3.frac (-12247754401) (137438953472) := by simp only [q11EdgeS005G037082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-12247754401 : Int) * (-12247754401 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (150007487867214868801 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G037082P04AtanDown * q11EdgeS005G037082P04AtanDown) = N3.frac (150007487867214868801) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G037082P04AtanDown ^ 2) = (q11EdgeS005G037082P04AtanDown * q11EdgeS005G037082P04AtanDown) := pow_two q11EdgeS005G037082P04AtanDown
  have hBridge10 : (q11EdgeS005G037082P04AtanDown ^ 2) = N3.frac (150007487867214868801) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (506351093776853613212284735899932751259618368357084195721026505956996496428115201 : Int) * (150007487867214868801 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (75956455556282346641781784513281902890366551564619429651645799930120181457526199046434476162928744001 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G037082P04AtanP4 * (q11EdgeS005G037082P04AtanDown ^ 2)) = N3.frac (75956455556282346641781784513281902890366551564619429651645799930120181457526199046434476162928744001) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (75956455556282346641781784513281902890366551564619429651645799930120181457526199046434476162928744001 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (75956455556282346641781784513281902890366551564619429651645799930120181457526199046434476162928744001 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G037082P04AtanP4 * (q11EdgeS005G037082P04AtanDown ^ 2)) = q11EdgeS005G037082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G037082P04AtanDown ^ 2) 4 q11EdgeS005G037082P04AtanP4 q11EdgeS005G037082P04AtanP5 q11EdgeS005G037082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_54a7d51c4872d401 : q11EdgeS005G037082P04AtanP6 = N3.frac (11394037085295669522026957411478129576719341966061330455326911820469565548549370486468327739436229000133748115738930812801) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS005G037082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082P04AtanP6_exact : (q11EdgeS005G037082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G037082P04AtanP6 := by
  have hBridge1 : q11EdgeS005G037082P04AtanP6 = N3.frac (11394037085295669522026957411478129576719341966061330455326911820469565548549370486468327739436229000133748115738930812801) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_54a7d51c4872d401
  have hBridge2 : q11EdgeS005G037082P04AtanP5 = N3.frac (75956455556282346641781784513281902890366551564619429651645799930120181457526199046434476162928744001) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_3928814210c4dce5
  have hBridge3 : q11EdgeS005G037082P04AtanDown = N3.frac (-12247754401) (137438953472) := by simp only [q11EdgeS005G037082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-12247754401 : Int) * (-12247754401 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (150007487867214868801 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G037082P04AtanDown * q11EdgeS005G037082P04AtanDown) = N3.frac (150007487867214868801) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G037082P04AtanDown ^ 2) = (q11EdgeS005G037082P04AtanDown * q11EdgeS005G037082P04AtanDown) := pow_two q11EdgeS005G037082P04AtanDown
  have hBridge10 : (q11EdgeS005G037082P04AtanDown ^ 2) = N3.frac (150007487867214868801) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (75956455556282346641781784513281902890366551564619429651645799930120181457526199046434476162928744001 : Int) * (150007487867214868801 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (11394037085295669522026957411478129576719341966061330455326911820469565548549370486468327739436229000133748115738930812801 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G037082P04AtanP5 * (q11EdgeS005G037082P04AtanDown ^ 2)) = N3.frac (11394037085295669522026957411478129576719341966061330455326911820469565548549370486468327739436229000133748115738930812801) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11394037085295669522026957411478129576719341966061330455326911820469565548549370486468327739436229000133748115738930812801 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (11394037085295669522026957411478129576719341966061330455326911820469565548549370486468327739436229000133748115738930812801 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G037082P04AtanP5 * (q11EdgeS005G037082P04AtanDown ^ 2)) = q11EdgeS005G037082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G037082P04AtanDown ^ 2) 5 q11EdgeS005G037082P04AtanP5 q11EdgeS005G037082P04AtanP6 q11EdgeS005G037082P04AtanP5_exact hBridge19
def q11EdgeS005G037082P04AtanSeries : QI := ⟨((-24996283796201843621114942304294155638397547580706573673087698018930919325820941556796523060126958927644308579341537449956887459053098855791708298409 : Rat) / (45045 * 2 ^ 481)), ((-24996283795945091761886511682903941935203556259155754037947389032154289607832618350919125977776593468070401230467447463015185255975860279720895095639 : Rat) / (45045 * 2 ^ 481))⟩
def q11EdgeS005G037082P04AtanShifted : QI := ⟨((4186735682229832957700662995972915595062537045726963141758908119916824830754517478213613685253260936168555953501803161729586995040623915488905835095459244565069223 : Rat) / (4295825958251953125 * 2 ^ 481)), ((4186735682254318723137875680145178662636497112561885201782224636804680762985478906556690063336576864533041131736291646141330141891848206468683649867864312318526041 : Rat) / (4295825958251953125 * 2 ^ 481))⟩
def q11EdgeS005G037082P04AtanPositive : QI := ⟨((37943556337138657876005434165722952819583104370253032193458006646933089871966518097195287741340371700872208161949652010478288445718267322422178996314885399385210279 : Rat) / (4295825958251953125 * 2 ^ 481)), ((37943556337163143641576751734471044315485181852722141166249158402598434155533434883324852528442334195969404358186168956194595500299941062300582617957248906785981017 : Rat) / (4295825958251953125 * 2 ^ 481))⟩
def q11EdgeS005G037082P04AtanValue : QI := ⟨((-1555475832363 : Rat) / 1099511627776), ((-1555475832361 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_415deb664c6243fe : q11EdgeS005G037082P04AtanSeries.lo = N3.frac (-24996283796201843621114942304294155638397547580706573673087698018930919325820941556796523060126958927644308579341537449956887459053098855791708298409) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G037082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3bf197dc7fdf45c0 : q11EdgeS005G037082P04AtanSeries.hi = N3.frac (-24996283795945091761886511682903941935203556259155754037947389032154289607832618350919125977776593468070401230467447463015185255975860279720895095639) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G037082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082P04AtanSeries_exact : atser q11EdgeS005G037082P04AtanRatio = q11EdgeS005G037082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G037082P04AtanRatio q11EdgeS005G037082P04AtanDown q11EdgeS005G037082P04AtanUp q11EdgeS005G037082P04AtanH0 q11EdgeS005G037082P04AtanP6 q11EdgeS005G037082P04AtanSeries
    q11EdgeS005G037082P04AtanDown_exact q11EdgeS005G037082P04AtanUp_exact q11EdgeS005G037082P04AtanH0_exact q11EdgeS005G037082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G037082P04AtanDown = N3.frac (-12247754401) (137438953472) := by simp only [q11EdgeS005G037082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G037082P04AtanUp = N3.frac (-97982035207) (1099511627776) := by simp only [q11EdgeS005G037082P04AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G037082P04AtanH0 = N3.frac (8311050980438633537760636128032338477533363171470983749123183489788916123142777413015719935323034757384534708362757) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_cadd7734e68fa652
  have hBridge7 : q11EdgeS005G037082P04AtanP6 = N3.frac (11394037085295669522026957411478129576719341966061330455326911820469565548549370486468327739436229000133748115738930812801) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_54a7d51c4872d401
  have hInt8 : 0 < (137438953472 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-12247754401 : Int) * 1 < (0 : Int) * 137438953472 := by decide +kernel
  have hBridge11 : q11EdgeS005G037082P04AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-12247754401 : Int) * (8311050980438633537760636128032338477533363171470983749123183489788916123142777413015719935323034757384534708362757 : Int) * (((3465 * 2 ^ 407 : Nat) : Int) : Int) = (-101791711222602638822534030821667673058530888407715058857122950478192736008241810011626678520036134306432402223687208551243557 : Int) * 137438953472 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G037082P04AtanDown * q11EdgeS005G037082P04AtanH0) = N3.frac (-101791711222602638822534030821667673058530888407715058857122950478192736008241810011626678520036134306432402223687208551243557) (((3465 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G037082P04AtanDown) = N3.frac (12247754401) (137438953472) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-12247754401) (137438953472))
  have hInt18 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (12247754401 : Int) * (11394037085295669522026957411478129576719341966061330455326911820469565548549370486468327739436229000133748115738930812801 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (139551367856587248774647234077070829438512587706651652720145518142895043333803531541421972017790454995231943073166947229517954887201 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G037082P04AtanDown) * q11EdgeS005G037082P04AtanP6) = N3.frac (139551367856587248774647234077070829438512587706651652720145518142895043333803531541421972017790454995231943073166947229517954887201) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (139551367856587248774647234077070829438512587706651652720145518142895043333803531541421972017790454995231943073166947229517954887201 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (139551367856587248774647234077070829438512587706651652720145518142895043333803531541421972017790454995231943073166947229517954887201 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G037082P04AtanDown) * q11EdgeS005G037082P04AtanP6) / (13 : Rat)) = N3.frac (139551367856587248774647234077070829438512587706651652720145518142895043333803531541421972017790454995231943073166947229517954887201) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-101791711222602638822534030821667673058530888407715058857122950478192736008241810011626678520036134306432402223687208551243557 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (139551367856587248774647234077070829438512587706651652720145518142895043333803531541421972017790454995231943073166947229517954887201 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (-24996283796201843621114942304294155638397547580706573673087698018930919325820941556796523060126958927644308579341537449956887459053098855791708298409 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G037082P04AtanDown * q11EdgeS005G037082P04AtanH0) - (((-q11EdgeS005G037082P04AtanDown) * q11EdgeS005G037082P04AtanP6) / (13 : Rat))) = N3.frac (-24996283796201843621114942304294155638397547580706573673087698018930919325820941556796523060126958927644308579341537449956887459053098855791708298409) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-101791711222602638822534030821667673058530888407715058857122950478192736008241810011626678520036134306432402223687208551243557 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (139551367856587248774647234077070829438512587706651652720145518142895043333803531541421972017790454995231943073166947229517954887201 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (-24996283796200876530135696154660147333065393479858564780854890922977568717380211294146219801653376873378225291488420492591390412108798296364339995479 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G037082P04AtanDown * q11EdgeS005G037082P04AtanH0) + (((-q11EdgeS005G037082P04AtanDown) * q11EdgeS005G037082P04AtanP6) / (13 : Rat))) = N3.frac (-24996283796200876530135696154660147333065393479858564780854890922977568717380211294146219801653376873378225291488420492591390412108798296364339995479) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-97982035207 : Int) * 137438953472 - (-12247754401 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := by decide +kernel
  have hBridge44 : (q11EdgeS005G037082P04AtanUp - q11EdgeS005G037082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-24996283796200876530135696154660147333065393479858564780854890922977568717380211294146219801653376873378225291488420492591390412108798296364339995479 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 481 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (-24996283795945091761886511682903941935203556259155754037947389032154289607832618350919125977776593468070401230467447463015185255975860279720895095639 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G037082P04AtanDown * q11EdgeS005G037082P04AtanH0) + (((-q11EdgeS005G037082P04AtanDown) * q11EdgeS005G037082P04AtanP6) / (13 : Rat))) + (q11EdgeS005G037082P04AtanUp - q11EdgeS005G037082P04AtanDown)) = N3.frac (-24996283795945091761886511682903941935203556259155754037947389032154289607832618350919125977776593468070401230467447463015185255975860279720895095639) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G037082P04AtanSeries.lo = N3.frac (-24996283796201843621114942304294155638397547580706573673087698018930919325820941556796523060126958927644308579341537449956887459053098855791708298409) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_415deb664c6243fe
  have hBridge53 : q11EdgeS005G037082P04AtanSeries.hi = N3.frac (-24996283795945091761886511682903941935203556259155754037947389032154289607832618350919125977776593468070401230467447463015185255975860279720895095639) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_3bf197dc7fdf45c0
  have hInt54 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-24996283796201843621114942304294155638397547580706573673087698018930919325820941556796523060126958927644308579341537449956887459053098855791708298409 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (-24996283796201843621114942304294155638397547580706573673087698018930919325820941556796523060126958927644308579341537449956887459053098855791708298409 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G037082P04AtanDown * q11EdgeS005G037082P04AtanH0) - (((-q11EdgeS005G037082P04AtanDown) * q11EdgeS005G037082P04AtanP6) / (13 : Rat))) = q11EdgeS005G037082P04AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-24996283795945091761886511682903941935203556259155754037947389032154289607832618350919125977776593468070401230467447463015185255975860279720895095639 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (-24996283795945091761886511682903941935203556259155754037947389032154289607832618350919125977776593468070401230467447463015185255975860279720895095639 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G037082P04AtanDown * q11EdgeS005G037082P04AtanH0) + (((-q11EdgeS005G037082P04AtanDown) * q11EdgeS005G037082P04AtanP6) / (13 : Rat))) + (q11EdgeS005G037082P04AtanUp - q11EdgeS005G037082P04AtanDown)) = q11EdgeS005G037082P04AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_a8ed6666cce191b8 : q11EdgeS005G037082P04AtanShifted.lo = N3.frac (4186735682229832957700662995972915595062537045726963141758908119916824830754517478213613685253260936168555953501803161729586995040623915488905835095459244565069223) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G037082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a2a09393c8a93646 : q11EdgeS005G037082P04AtanShifted.hi = N3.frac (4186735682254318723137875680145178662636497112561885201782224636804680762985478906556690063336576864533041131736291646141330141891848206468683649867864312318526041) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G037082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082P04AtanShifted_exact : atanS q11EdgeS005G037082P04AtanReduced = q11EdgeS005G037082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G037082P04AtanReduced q11EdgeS005G037082P04AtanRatio q11EdgeS005G037082P04AtanIndex q11EdgeS005G037082P04AtanSeries q11EdgeS005G037082P04AtanShifted
    q11EdgeS005G037082P04AtanIndex_exact q11EdgeS005G037082P04AtanRatio_exact q11EdgeS005G037082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G037082P04AtanSeries.lo = N3.frac (-24996283796201843621114942304294155638397547580706573673087698018930919325820941556796523060126958927644308579341537449956887459053098855791708298409) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_415deb664c6243fe
  have hBridge9 : q11EdgeS005G037082P04AtanSeries.hi = N3.frac (-24996283795945091761886511682903941935203556259155754037947389032154289607832618350919125977776593468070401230467447463015185255975860279720895095639) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_3bf197dc7fdf45c0
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (-24996283796201843621114942304294155638397547580706573673087698018930919325820941556796523060126958927644308579341537449956887459053098855791708298409 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) = (4186735682229832957700662995972915595062537045726963141758908119916824830754517478213613685253260936168555953501803161729586995040623915488905835095459244565069223 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G037082P04AtanSeries.lo) = N3.frac (4186735682229832957700662995972915595062537045726963141758908119916824830754517478213613685253260936168555953501803161729586995040623915488905835095459244565069223) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (-24996283795945091761886511682903941935203556259155754037947389032154289607832618350919125977776593468070401230467447463015185255975860279720895095639 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) = (4186735682254318723137875680145178662636497112561885201782224636804680762985478906556690063336576864533041131736291646141330141891848206468683649867864312318526041 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G037082P04AtanSeries.hi) = N3.frac (4186735682254318723137875680145178662636497112561885201782224636804680762985478906556690063336576864533041131736291646141330141891848206468683649867864312318526041) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G037082P04AtanShifted.lo = N3.frac (4186735682229832957700662995972915595062537045726963141758908119916824830754517478213613685253260936168555953501803161729586995040623915488905835095459244565069223) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_a8ed6666cce191b8
  have hBridge21 : q11EdgeS005G037082P04AtanShifted.hi = N3.frac (4186735682254318723137875680145178662636497112561885201782224636804680762985478906556690063336576864533041131736291646141330141891848206468683649867864312318526041) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_a2a09393c8a93646
  have hInt22 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (4186735682229832957700662995972915595062537045726963141758908119916824830754517478213613685253260936168555953501803161729586995040623915488905835095459244565069223 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (4186735682229832957700662995972915595062537045726963141758908119916824830754517478213613685253260936168555953501803161729586995040623915488905835095459244565069223 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G037082P04AtanSeries.lo) = q11EdgeS005G037082P04AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (4186735682254318723137875680145178662636497112561885201782224636804680762985478906556690063336576864533041131736291646141330141891848206468683649867864312318526041 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (4186735682254318723137875680145178662636497112561885201782224636804680762985478906556690063336576864533041131736291646141330141891848206468683649867864312318526041 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G037082P04AtanSeries.hi) = q11EdgeS005G037082P04AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G037082P04AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_421e49a84eeed386 : q11EdgeS005G037082P04AtanPositive.lo = N3.frac (37943556337138657876005434165722952819583104370253032193458006646933089871966518097195287741340371700872208161949652010478288445718267322422178996314885399385210279) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G037082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0d2ab10751b679cb : q11EdgeS005G037082P04AtanPositive.hi = N3.frac (37943556337163143641576751734471044315485181852722141166249158402598434155533434883324852528442334195969404358186168956194595500299941062300582617957248906785981017) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G037082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082P04AtanPositive_exact : atanP q11EdgeS005G037082P04AtanMagnitude = q11EdgeS005G037082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G037082P04AtanMagnitude q11EdgeS005G037082P04AtanReduced q11EdgeS005G037082P04AtanShifted q11EdgeS005G037082P04AtanPositive
    q11EdgeS005G037082P04AtanReduced_exact q11EdgeS005G037082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G037082P04AtanMagnitude = N3.frac (740135867232934394101) (116482338213750000000) := by simp only [q11EdgeS005G037082P04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (116482338213750000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 116482338213750000000 < (740135867232934394101 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G037082P04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G037082P04AtanShifted.lo = N3.frac (4186735682229832957700662995972915595062537045726963141758908119916824830754517478213613685253260936168555953501803161729586995040623915488905835095459244565069223) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_a8ed6666cce191b8
  have hBridge24 : q11EdgeS005G037082P04AtanShifted.hi = N3.frac (4186735682254318723137875680145178662636497112561885201782224636804680762985478906556690063336576864533041131736291646141330141891848206468683649867864312318526041) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_a2a09393c8a93646
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) - (4186735682254318723137875680145178662636497112561885201782224636804680762985478906556690063336576864533041131736291646141330141891848206468683649867864312318526041 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) = (37943556337138657876005434165722952819583104370253032193458006646933089871966518097195287741340371700872208161949652010478288445718267322422178996314885399385210279 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G037082P04AtanShifted.hi) = N3.frac (37943556337138657876005434165722952819583104370253032193458006646933089871966518097195287741340371700872208161949652010478288445718267322422178996314885399385210279) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) - (4186735682229832957700662995972915595062537045726963141758908119916824830754517478213613685253260936168555953501803161729586995040623915488905835095459244565069223 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) = (37943556337163143641576751734471044315485181852722141166249158402598434155533434883324852528442334195969404358186168956194595500299941062300582617957248906785981017 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G037082P04AtanShifted.lo) = N3.frac (37943556337163143641576751734471044315485181852722141166249158402598434155533434883324852528442334195969404358186168956194595500299941062300582617957248906785981017) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G037082P04AtanPositive.lo = N3.frac (37943556337138657876005434165722952819583104370253032193458006646933089871966518097195287741340371700872208161949652010478288445718267322422178996314885399385210279) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_421e49a84eeed386
  have hBridge46 : q11EdgeS005G037082P04AtanPositive.hi = N3.frac (37943556337163143641576751734471044315485181852722141166249158402598434155533434883324852528442334195969404358186168956194595500299941062300582617957248906785981017) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_0d2ab10751b679cb
  have hInt47 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (37943556337138657876005434165722952819583104370253032193458006646933089871966518097195287741340371700872208161949652010478288445718267322422178996314885399385210279 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (37943556337138657876005434165722952819583104370253032193458006646933089871966518097195287741340371700872208161949652010478288445718267322422178996314885399385210279 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G037082P04AtanShifted.hi) = q11EdgeS005G037082P04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (37943556337163143641576751734471044315485181852722141166249158402598434155533434883324852528442334195969404358186168956194595500299941062300582617957248906785981017 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (37943556337163143641576751734471044315485181852722141166249158402598434155533434883324852528442334195969404358186168956194595500299941062300582617957248906785981017 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G037082P04AtanShifted.lo) = q11EdgeS005G037082P04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G037082P04AtanValue_exact : atanI q11EdgeS005G037082P04AtanArgument = q11EdgeS005G037082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G037082P04AtanArgument q11EdgeS005G037082P04AtanMagnitude q11EdgeS005G037082P04AtanPositive q11EdgeS005G037082P04AtanValue
    q11EdgeS005G037082P04AtanMagnitude_exact q11EdgeS005G037082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G037082P04AtanArgument = N3.frac (-740135867232934394101) (116482338213750000000) := by simp only [q11EdgeS005G037082P04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (116482338213750000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-740135867232934394101 : Int) * 1 < (0 : Int) * 116482338213750000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G037082P04AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G037082P04AtanPositive.lo = N3.frac (37943556337138657876005434165722952819583104370253032193458006646933089871966518097195287741340371700872208161949652010478288445718267322422178996314885399385210279) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_421e49a84eeed386
  have hBridge10 : q11EdgeS005G037082P04AtanPositive.hi = N3.frac (37943556337163143641576751734471044315485181852722141166249158402598434155533434883324852528442334195969404358186168956194595500299941062300582617957248906785981017) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_0d2ab10751b679cb
  have hBridge11 : (-q11EdgeS005G037082P04AtanPositive.hi) = N3.frac (-37943556337163143641576751734471044315485181852722141166249158402598434155533434883324852528442334195969404358186168956194595500299941062300582617957248906785981017) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (37943556337163143641576751734471044315485181852722141166249158402598434155533434883324852528442334195969404358186168956194595500299941062300582617957248906785981017) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)))
  have hInt12 : 0 < ((4295825958251953125 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : (-1555475832363 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) ≤ (-37943556337163143641576751734471044315485181852722141166249158402598434155533434883324852528442334195969404358186168956194595500299941062300582617957248906785981017 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 21544601367946501269774265596214060117412637827677452918433964206849929098169970706479404467228281387334173262043572435544228277487752167932318520949519541294071808 rfl
  have hInt14 : (-37943556337163143641576751734471044315485181852722141166249158402598434155533434883324852528442334195969404358186168956194595500299941062300582617957248906785981017 : Int) * 1099511627776 < ((-1555475832363 : Int)+1) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 5276375547219184395849217530623322436154409927820217348757107350447752705559342640062799133177410873578608284046317344180933096503935761530465479050480458705928191 rfl
  have hBridge15 : (rdn (-q11EdgeS005G037082P04AtanPositive.hi)) = N3.frac (-1555475832363) 1099511627776 := root129_rdn_cert (-1555475832363 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G037082P04AtanPositive.lo) = N3.frac (-37943556337138657876005434165722952819583104370253032193458006646933089871966518097195287741340371700872208161949652010478288445718267322422178996314885399385210279) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (37943556337138657876005434165722952819583104370253032193458006646933089871966518097195287741340371700872208161949652010478288445718267322422178996314885399385210279) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)))
  have hInt17 : 0 < ((4295825958251953125 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((-1555475832361 : Int)-1) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) < (-37943556337138657876005434165722952819583104370253032193458006646933089871966518097195287741340371700872208161949652010478288445718267322422178996314885399385210279 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 21646008413441734235391649622052723813531700382106343612685815785669450233296895264866873535243198184069663793098282546347239375753234578798257063071576476662890495 rfl
  have hInt19 : (-37943556337138657876005434165722952819583104370253032193458006646933089871966518097195287741340371700872208161949652010478288445718267322422178996314885399385210279 : Int) * 1099511627776 ≤ (-1555475832361 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 5174968501723951430231833504784658740035347373391326654505255771628231570432418081675330065162494076843117752991607233377921998238453350664526936928423523337109504 rfl
  have hBridge20 : (rup (-q11EdgeS005G037082P04AtanPositive.lo)) = N3.frac (-1555475832361) 1099511627776 := root129_rup_cert (-1555475832361 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G037082P04AtanValue.lo = N3.frac (-1555475832363) (1099511627776) := by simp only [q11EdgeS005G037082P04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G037082P04AtanValue.hi = N3.frac (-1555475832361) (1099511627776) := by simp only [q11EdgeS005G037082P04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-1555475832363 : Int) * 1099511627776 = (-1555475832363 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G037082P04AtanPositive.hi)) = q11EdgeS005G037082P04AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-1555475832361 : Int) * 1099511627776 = (-1555475832361 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G037082P04AtanPositive.lo)) = q11EdgeS005G037082P04AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G037082P04 : EV := ⟨⟨((862681438785 : Rat) / 1099511627776), ((215670359697 : Rat) / 274877906944)⟩, ⟨((-227910389611 : Rat) / 2199023255552), ((-28488798701 : Rat) / 274877906944)⟩, ⟨((-1555475832363 : Rat) / 1099511627776), ((-1555475832361 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G037082P04AtU_exact : edge q11EdgeS005G037082P04U q11EdgeS005G037082Y = q11EdgeS005G037082P04 := by
  refine q11Edge082_exact q11EdgeS005G037082P04U q11EdgeS005G037082Y q11EdgeS005G037082P04LogArgument q11EdgeS005G037082P04AtanArgument q11EdgeS005G037082P04LogValue q11EdgeS005G037082P04AtanValue q11EdgeS005G037082P04
    q11EdgeS005G037082P04LogArgument_exact q11EdgeS005G037082P04AtanArgument_exact q11EdgeS005G037082P04LogValue_exact q11EdgeS005G037082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G037082P04U = N3.frac (-740135867232934394101) (831065587905948005000) := by simp only [q11EdgeS005G037082P04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (831065587905948005000 : Int) := by decide +kernel
  have hInt17 : 0 < (1 : Int) := by decide +kernel
  have hInt18 : (-740135867232934394101 : Int) * 1 < (0 : Int) * 831065587905948005000 := by decide +kernel
  have hBridge19 : q11EdgeS005G037082P04U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (166213117581189601 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 166213117581189601 ≤ (23296467642750000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G037082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G037082P04LogValue.lo = N3.frac (-227910389611) (1099511627776) := by simp only [q11EdgeS005G037082P04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G037082P04LogValue.hi = N3.frac (-28488798701) (137438953472) := by simp only [q11EdgeS005G037082P04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (-227910389611 : Int) * (2199023255552 : Int) = (-227910389611 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082P04LogValue.lo) = N3.frac (-227910389611) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (-28488798701 : Int) * (274877906944 : Int) = (-28488798701 : Int) * 2 * 137438953472 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082P04LogValue.hi) = N3.frac (-28488798701) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G037082P04AtanValue.lo = N3.frac (-1555475832363) (1099511627776) := by simp only [q11EdgeS005G037082P04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G037082P04AtanValue.hi = N3.frac (-1555475832361) (1099511627776) := by simp only [q11EdgeS005G037082P04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((-28488798701 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-303366705645 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082P04LogValue.hi) - (1 : Rat)) = N3.frac (-303366705645) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (831065587905948005000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (45688313867354365508498489344000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-740135867232934394101 : Int) * (-303366705645 : Int) * (45688313867354365508498489344000 : Int) = (44906515954432081796966898280029 : Int) * 831065587905948005000 * 274877906944 := by decide +kernel
  have hBridge47 : (q11EdgeS005G037082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082P04LogValue.hi) - (1 : Rat))) = N3.frac (44906515954432081796966898280029) (45688313867354365508498489344000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (166213117581189601 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (11422078466838591377124622336 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (23296467642750000 : Int) * (-1555475832363 : Int) * (11422078466838591377124622336 : Int) = (-2264818274857765798269890625 : Int) * 166213117581189601 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G037082Y * q11EdgeS005G037082P04AtanValue.lo) = N3.frac (-2264818274857765798269890625) (11422078466838591377124622336) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (45688313867354365508498489344000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (11422078466838591377124622336 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (45688313867354365508498489344000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((44906515954432081796966898280029 : Int) * 11422078466838591377124622336 + (-2264818274857765798269890625 : Int) * 45688313867354365508498489344000) * (45688313867354365508498489344000 : Int) = (35847242855001018603887335780029 : Int) * 45688313867354365508498489344000 * 11422078466838591377124622336 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G037082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G037082Y * q11EdgeS005G037082P04AtanValue.lo)) = N3.frac (35847242855001018603887335780029) (45688313867354365508498489344000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((-227910389611 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-2426933645163 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082P04LogValue.lo) - (1 : Rat)) = N3.frac (-2426933645163) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (831065587905948005000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (1827532554694174620339939573760000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-740135867232934394101 : Int) * (-2426933645163 : Int) * (1827532554694174620339939573760000 : Int) = (1796260638179503679480374734383463 : Int) * 831065587905948005000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G037082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082P04LogValue.lo) - (1 : Rat))) = N3.frac (1796260638179503679480374734383463) (1827532554694174620339939573760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (166213117581189601 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (11422078466838591377124622336 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (23296467642750000 : Int) * (-1555475832361 : Int) * (11422078466838591377124622336 : Int) = (-2264818274854853739814546875 : Int) * 166213117581189601 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G037082Y * q11EdgeS005G037082P04AtanValue.hi) = N3.frac (-2264818274854853739814546875) (11422078466838591377124622336) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1827532554694174620339939573760000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (11422078466838591377124622336 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1827532554694174620339939573760000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((1796260638179503679480374734383463 : Int) * 11422078466838591377124622336 + (-2264818274854853739814546875 : Int) * 1827532554694174620339939573760000) * (1827532554694174620339939573760000 : Int) = (1433889714202727081110047234383463 : Int) * 1827532554694174620339939573760000 * 11422078466838591377124622336 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G037082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G037082Y * q11EdgeS005G037082P04AtanValue.hi)) = N3.frac (1433889714202727081110047234383463) (1827532554694174620339939573760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (45688313867354365508498489344000 : Nat) := by decide +kernel
  have hInt79 : (862681438785 : Int) * 45688313867354365508498489344000 ≤ (35847242855001018603887335780029 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (35847242855001018603887335780029 : Int) * 1099511627776 < ((862681438785 : Int)+1) * 45688313867354365508498489344000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G037082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G037082Y * q11EdgeS005G037082P04AtanValue.lo))) = N3.frac (862681438785) 1099511627776 := root129_rdn_cert (862681438785 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1827532554694174620339939573760000 : Nat) := by decide +kernel
  have hInt83 : ((862681438788 : Int)-1) * 1827532554694174620339939573760000 < (1433889714202727081110047234383463 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (1433889714202727081110047234383463 : Int) * 1099511627776 ≤ (862681438788 : Int) * 1827532554694174620339939573760000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G037082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G037082Y * q11EdgeS005G037082P04AtanValue.hi))) = N3.frac (862681438788) 1099511627776 := root129_rup_cert (862681438788 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G037082P04.g.lo = N3.frac (862681438785) (1099511627776) := by simp only [q11EdgeS005G037082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (862681438785 : Int) * 1099511627776 = (862681438785 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G037082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G037082Y * q11EdgeS005G037082P04AtanValue.lo))) = q11EdgeS005G037082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G037082P04.g.hi = N3.frac (215670359697) (274877906944) := by simp only [q11EdgeS005G037082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (862681438788 : Int) * 274877906944 = (215670359697 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G037082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G037082Y * q11EdgeS005G037082P04AtanValue.hi))) = q11EdgeS005G037082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G037082P04.l.lo = N3.frac (-227910389611) (2199023255552) := by simp only [q11EdgeS005G037082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (-227910389611 : Int) * 2199023255552 = (-227910389611 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082P04LogValue.lo) = q11EdgeS005G037082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G037082P04.l.hi = N3.frac (-28488798701) (274877906944) := by simp only [q11EdgeS005G037082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (-28488798701 : Int) * 274877906944 = (-28488798701 : Int) * 274877906944 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082P04LogValue.hi) = q11EdgeS005G037082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G037082P04.a.lo = N3.frac (-1555475832363) (1099511627776) := by simp only [q11EdgeS005G037082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-1555475832363 : Int) * 1099511627776 = (-1555475832363 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G037082P04AtanValue.lo = q11EdgeS005G037082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G037082P04.a.hi = N3.frac (-1555475832361) (1099511627776) := by simp only [q11EdgeS005G037082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-1555475832361 : Int) * 1099511627776 = (-1555475832361 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G037082P04AtanValue.hi = q11EdgeS005G037082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G037082P04_exact : edge (q11EdgeS005G037082X - pinnedEdge 4) q11EdgeS005G037082Y = q11EdgeS005G037082P04 := by
  rw [q11EdgeS005G037082P04U_exact]
  exact q11EdgeS005G037082P04AtU_exact

end Li2Lean.P0.Q11Data
end
