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

def q11EdgeS005G037082P02U : Rat := ((-532369470256447392851 : Rat) / 831065587905948005000)
def q11EdgeS005G037082P02LogArgument : Rat := ((296985387976872868836391645740075125908201 : Rat) / 690670011401458990954349657763480025000000)
def q11EdgeS005G037082P02AtanArgument : Rat := ((-532369470256447392851 : Rat) / 116482338213750000000)
theorem q11EdgeS005G037082P02U_exact : q11EdgeS005G037082X - pinnedEdge 2 = q11EdgeS005G037082P02U := by
  have hBridge1 : q11EdgeS005G037082X = N3.frac (-116836676303473390351) (831065587905948005000) := by simp only [q11EdgeS005G037082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (831065587905948005000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (831065587905948005000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((-116836676303473390351 : Int) * 32 - (16 : Int) * 831065587905948005000) * (831065587905948005000 : Int) = (-532369470256447392851 : Int) * 831065587905948005000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G037082X - pinnedEdge 2) = N3.frac (-532369470256447392851) (831065587905948005000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G037082P02U = N3.frac (-532369470256447392851) (831065587905948005000) := by simp only [q11EdgeS005G037082P02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (831065587905948005000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (831065587905948005000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-532369470256447392851 : Int) * 831065587905948005000 = (-532369470256447392851 : Int) * 831065587905948005000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G037082X - pinnedEdge 2) = q11EdgeS005G037082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G037082P02LogArgument_exact : q11EdgeS005G037082P02U ^ 2 + q11EdgeS005G037082Y ^ 2 = q11EdgeS005G037082P02LogArgument := by
  have hBridge1 : q11EdgeS005G037082P02U = N3.frac (-532369470256447392851) (831065587905948005000) := by simp only [q11EdgeS005G037082P02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (831065587905948005000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (831065587905948005000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (690670011401458990954349657763480025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-532369470256447392851 : Int) * (-532369470256447392851 : Int) * (690670011401458990954349657763480025000000 : Int) = (283417252861130425295702583240075125908201 : Int) * 831065587905948005000 * 831065587905948005000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G037082P02U * q11EdgeS005G037082P02U) = N3.frac (283417252861130425295702583240075125908201) (690670011401458990954349657763480025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082P02U ^ 2) = (q11EdgeS005G037082P02U * q11EdgeS005G037082P02U) := pow_two q11EdgeS005G037082P02U
  have hBridge8 : (q11EdgeS005G037082P02U ^ 2) = N3.frac (283417252861130425295702583240075125908201) (690670011401458990954349657763480025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((283417252861130425295702583240075125908201 : Int) * 27626800456058359638173986310539201 + (542725404629697741627562500000000 : Int) * 690670011401458990954349657763480025000000) * (690670011401458990954349657763480025000000 : Int) = (296985387976872868836391645740075125908201 : Int) * 690670011401458990954349657763480025000000 * 27626800456058359638173986310539201 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G037082P02U ^ 2) + (q11EdgeS005G037082Y ^ 2)) = N3.frac (296985387976872868836391645740075125908201) (690670011401458990954349657763480025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G037082P02LogArgument = N3.frac (296985387976872868836391645740075125908201) (690670011401458990954349657763480025000000) := by simp only [q11EdgeS005G037082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (690670011401458990954349657763480025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (690670011401458990954349657763480025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (296985387976872868836391645740075125908201 : Int) * 690670011401458990954349657763480025000000 = (296985387976872868836391645740075125908201 : Int) * 690670011401458990954349657763480025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G037082P02U ^ 2) + (q11EdgeS005G037082Y ^ 2)) = q11EdgeS005G037082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G037082P02AtanArgument_exact : q11EdgeS005G037082P02U / q11EdgeS005G037082Y = q11EdgeS005G037082P02AtanArgument := by
  have hBridge1 : q11EdgeS005G037082P02U = N3.frac (-532369470256447392851) (831065587905948005000) := by simp only [q11EdgeS005G037082P02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G037082Y = N3.frac (23296467642750000) (166213117581189601) := by simp only [q11EdgeS005G037082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (831065587905948005000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (166213117581189601 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (116482338213750000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (23296467642750000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-532369470256447392851 : Int) * 166213117581189601 * (116482338213750000000 : Int) = (-532369470256447392851 : Int) * 831065587905948005000 * (23296467642750000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G037082P02U / q11EdgeS005G037082Y) = N3.frac (-532369470256447392851) (116482338213750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G037082P02AtanArgument = N3.frac (-532369470256447392851) (116482338213750000000) := by simp only [q11EdgeS005G037082P02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (116482338213750000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (116482338213750000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-532369470256447392851 : Int) * 116482338213750000000 = (-532369470256447392851 : Int) * 116482338213750000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G037082P02U / q11EdgeS005G037082Y) = q11EdgeS005G037082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G037082P02LogK : Int := -1
def q11EdgeS005G037082P02LogDown : Rat := ((945571349471 : Rat) / 1099511627776)
def q11EdgeS005G037082P02LogUp : Rat := ((29549104671 : Rat) / 34359738368)
def q11EdgeS005G037082P02LogY : Rat := ((-153940278305 : Rat) / 2045082977247)
theorem q11EdgeS005G037082P02LogK_exact : logRed q11EdgeS005G037082P02LogArgument = q11EdgeS005G037082P02LogK := by
  have hBridge1 : q11EdgeS005G037082P02LogArgument = N3.frac (296985387976872868836391645740075125908201) (690670011401458990954349657763480025000000) := by simp only [q11EdgeS005G037082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (690670011401458990954349657763480025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-194971929421112183634449538387161741668199 : Int) * 296985387976872868836391645740075125908201 + (83837162679517719974474972722012795905387 : Int) * 690670011401458990954349657763480025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G037082P02LogArgument.num = (296985387976872868836391645740075125908201 : Int) ∧ q11EdgeS005G037082P02LogArgument.den = (690670011401458990954349657763480025000000 : Nat) := N3.canonical hInt2 (-194971929421112183634449538387161741668199) (83837162679517719974474972722012795905387) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 296985387976872868836391645740075125908201 := by decide +kernel
  have hInt6 : (296985387976872868836391645740075125908201 : Nat) < 2 ^ (137 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 296985387976872868836391645740075125908201 = 137 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 138 ≤ 690670011401458990954349657763480025000000 := by decide +kernel
  have hInt9 : (690670011401458990954349657763480025000000 : Nat) < 2 ^ (138 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 690670011401458990954349657763480025000000 = 138 := N3.log2 hInt8 hInt9
  have hInt11 : (-1 : Int) < 0 := by decide +kernel
  have hInt12 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge13 : ((2 : Rat) ^ 1) = 2 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 2) = N3.frac (1) (2) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-1 : Int) = ((1 : Rat) / 2) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 1 = ((1 : Rat) / 2); rw [hBridge13]
  have hBridge16 : pow2z (-1 : Int) = ((1 : Rat) / 2) := hBridge15
  have hBridge17 : pow2z (-1 : Int) = N3.frac (1) (2) := hBridge16.trans hBridge14
  have hInt18 : (690670011401458990954349657763480025000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (345335005700729495477174828881740012500000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (296985387976872868836391645740075125908201 : Int) * 2 * (345335005700729495477174828881740012500000 : Int) = (296985387976872868836391645740075125908201 : Int) * 690670011401458990954349657763480025000000 * (1 : Int) := by decide +kernel
  have hBridge23 : (q11EdgeS005G037082P02LogArgument / pow2z (-1 : Int)) = N3.frac (296985387976872868836391645740075125908201) (345335005700729495477174828881740012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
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
  have hInt40 : 0 < (345335005700729495477174828881740012500000 : Int) := by decide +kernel
  have hInt41 : 0 < (3 : Int) := by decide +kernel
  have hInt42 : (296985387976872868836391645740075125908201 : Int) * 3 ≤ (4 : Int) * 345335005700729495477174828881740012500000 := by decide +kernel
  have hBridge43 : (q11EdgeS005G037082P02LogArgument / pow2z (-1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge23, hBridge31] using N3.le hInt40 hInt41 hInt42
  have hInt44 : 0 < (3 : Int) := by decide +kernel
  have hInt45 : 0 < (345335005700729495477174828881740012500000 : Int) := by decide +kernel
  have hInt46 : (2 : Int) * 345335005700729495477174828881740012500000 ≤ (296985387976872868836391645740075125908201 : Int) * 3 := by decide +kernel
  have hBridge47 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G037082P02LogArgument / pow2z (-1 : Int)) := by simpa only [hBridge39, hBridge23] using N3.le hInt44 hInt45 hInt46
  have hInt48 : (137 : Int) - 138 = -1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G037082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G037082P02LogArgument.den : Int) = -1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 296985387976872868836391645740075125908201 : Int) - (Nat.log2 690670011401458990954349657763480025000000 : Int)) = -1
    rw [hBridge7, hBridge10]
    exact hInt48
  exact root129_logRed_middle q11EdgeS005G037082P02LogArgument (-1) he hBridge43 hBridge47
theorem q11EdgeS005G037082P02LogDown_exact : rdn (q11EdgeS005G037082P02LogArgument / pow2z q11EdgeS005G037082P02LogK) = q11EdgeS005G037082P02LogDown := by
  have hInt1 : (-1 : Int) < 0 := by decide +kernel
  have hInt2 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge3 : ((2 : Rat) ^ 1) = 2 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 2) = N3.frac (1) (2) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-1 : Int) = ((1 : Rat) / 2) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 1 = ((1 : Rat) / 2); rw [hBridge3]
  have hBridge6 : pow2z (-1 : Int) = ((1 : Rat) / 2) := hBridge5
  have hBridge7 : pow2z (-1 : Int) = N3.frac (1) (2) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS005G037082P02LogK = pow2z (-1 : Int) := by simp only [q11EdgeS005G037082P02LogK]
  have hBridge9 : pow2z q11EdgeS005G037082P02LogK = N3.frac (1) (2) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS005G037082P02LogArgument = N3.frac (296985387976872868836391645740075125908201) (690670011401458990954349657763480025000000) := by simp only [q11EdgeS005G037082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (690670011401458990954349657763480025000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (345335005700729495477174828881740012500000 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (296985387976872868836391645740075125908201 : Int) * 2 * (345335005700729495477174828881740012500000 : Int) = (296985387976872868836391645740075125908201 : Int) * 690670011401458990954349657763480025000000 * (1 : Int) := by decide +kernel
  have hBridge16 : (q11EdgeS005G037082P02LogArgument / pow2z q11EdgeS005G037082P02LogK) = N3.frac (296985387976872868836391645740075125908201) (345335005700729495477174828881740012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (345335005700729495477174828881740012500000 : Nat) := by decide +kernel
  have hInt18 : (945571349471 : Int) * 345335005700729495477174828881740012500000 ≤ (296985387976872868836391645740075125908201 : Int) * 1099511627776 := by decide +kernel
  have hInt19 : (296985387976872868836391645740075125908201 : Int) * 1099511627776 < ((945571349471 : Int)+1) * 345335005700729495477174828881740012500000 := by decide +kernel
  have hBridge20 : (rdn (q11EdgeS005G037082P02LogArgument / pow2z q11EdgeS005G037082P02LogK)) = N3.frac (945571349471) 1099511627776 := root129_rdn_cert (945571349471 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G037082P02LogDown = N3.frac (945571349471) (1099511627776) := by simp only [q11EdgeS005G037082P02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (945571349471 : Int) * 1099511627776 = (945571349471 : Int) * 1099511627776 := by decide +kernel
  have hBridge25 : (rdn (q11EdgeS005G037082P02LogArgument / pow2z q11EdgeS005G037082P02LogK)) = q11EdgeS005G037082P02LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS005G037082P02LogUp_exact : rup (q11EdgeS005G037082P02LogArgument / pow2z q11EdgeS005G037082P02LogK) = q11EdgeS005G037082P02LogUp := by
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
  have hBridge15 : pow2z q11EdgeS005G037082P02LogK = pow2z (-1 : Int) := by simp only [q11EdgeS005G037082P02LogK]
  have hBridge16 : pow2z q11EdgeS005G037082P02LogK = N3.frac (1) (2) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS005G037082P02LogArgument = N3.frac (296985387976872868836391645740075125908201) (690670011401458990954349657763480025000000) := by simp only [q11EdgeS005G037082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt18 : (690670011401458990954349657763480025000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (345335005700729495477174828881740012500000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (296985387976872868836391645740075125908201 : Int) * 2 * (345335005700729495477174828881740012500000 : Int) = (296985387976872868836391645740075125908201 : Int) * 690670011401458990954349657763480025000000 * (1 : Int) := by decide +kernel
  have hBridge23 : (q11EdgeS005G037082P02LogArgument / pow2z q11EdgeS005G037082P02LogK) = N3.frac (296985387976872868836391645740075125908201) (345335005700729495477174828881740012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (345335005700729495477174828881740012500000 : Nat) := by decide +kernel
  have hInt25 : ((945571349472 : Int)-1) * 345335005700729495477174828881740012500000 < (296985387976872868836391645740075125908201 : Int) * 1099511627776 := by decide +kernel
  have hInt26 : (296985387976872868836391645740075125908201 : Int) * 1099511627776 ≤ (945571349472 : Int) * 345335005700729495477174828881740012500000 := by decide +kernel
  have hBridge27 : (rup (q11EdgeS005G037082P02LogArgument / pow2z q11EdgeS005G037082P02LogK)) = N3.frac (945571349472) 1099511627776 := root129_rup_cert (945571349472 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS005G037082P02LogUp = N3.frac (29549104671) (34359738368) := by simp only [q11EdgeS005G037082P02LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt29 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (945571349472 : Int) * 34359738368 = (29549104671 : Int) * 1099511627776 := by decide +kernel
  have hBridge32 : (rup (q11EdgeS005G037082P02LogArgument / pow2z q11EdgeS005G037082P02LogK)) = q11EdgeS005G037082P02LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS005G037082P02LogY_exact : logCoordinate q11EdgeS005G037082P02LogDown = q11EdgeS005G037082P02LogY := by
  have hBridge1 : q11EdgeS005G037082P02LogDown = N3.frac (945571349471) (1099511627776) := by simp only [q11EdgeS005G037082P02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((945571349471 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-153940278305 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G037082P02LogDown - (1 : Rat)) = N3.frac (-153940278305) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((945571349471 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2045082977247 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G037082P02LogDown + (1 : Rat)) = N3.frac (2045082977247) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2045082977247 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2045082977247 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-153940278305 : Int) * 1099511627776 * (2045082977247 : Int) = (-153940278305 : Int) * 1099511627776 * (2045082977247 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G037082P02LogDown - (1 : Rat)) / (q11EdgeS005G037082P02LogDown + (1 : Rat))) = N3.frac (-153940278305) (2045082977247) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G037082P02LogDown = ((q11EdgeS005G037082P02LogDown - (1 : Rat)) / (q11EdgeS005G037082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G037082P02LogDown = N3.frac (-153940278305) (2045082977247) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G037082P02LogY = N3.frac (-153940278305) (2045082977247) := by simp only [q11EdgeS005G037082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2045082977247 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2045082977247 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-153940278305 : Int) * 2045082977247 = (-153940278305 : Int) * 2045082977247 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G037082P02LogDown = q11EdgeS005G037082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G037082P02LogH0 : Rat := ((2991633536493551692322986388278597658666250965883042608096725902945337035208345715963806795515683240048905086861411382691356 : Rat) / 2985974695886421577145915756530127949217935279591519517356127583201655219217735010070896488923750818005801284512498370092781)
def q11EdgeS005G037082P02LogH1 : Rat := ((238793733965500011585168490097820685236383399287808922792405526305148038747993667701118626519369583 : Rat) / 713944176512726830902451007410464826082940711394407337475607119005991560829361824988250445566011309)
def q11EdgeS005G037082P02LogH2 : Rat := ((171397414995414144175737790289728099427345420159263003040536705749250580576 : Rat) / 853517425781668242385742241628651059883887202132669968335511897822661673505)
def q11EdgeS005G037082P02LogH3 : Rat := ((5856538782001427739627401590280844065389619847127 : Rat) / 40815067624547219478775117433411544558165896358189)
def q11EdgeS005G037082P02LogH4 : Rat := ((155620493958389146127092 : Rat) / 1394121461275151173233003)
def q11EdgeS005G037082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G037082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G037082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G037082P02LogP1 : Rat := ((23697609284620853673025 : Rat) / 4182364383825453519699009)
def q11EdgeS005G037082P02LogP2 : Rat := ((561576685806548488188150940011508633612650625 : Rat) / 17492171839091665490903621757176376239213955582081)
def q11EdgeS005G037082P02LogP3 : Rat := ((13308024883595871429751892068299428401134555481798315615637311890625 : Rat) / 73158636495571563633063620711027233704333188754228854428758162670513857729)
def q11EdgeS005G037082P02LogP4 : Rat := ((315368374041466878227447386141185617025666582407029248996814070618305231776032038312890625 : Rat) / 305976075648311498958193288890199211178403162026174573203831622431139240355440782137821619528290561)
def q11EdgeS005G037082P02LogP5 : Rat := ((7473476508760847707840821416447284323850395441096053471272851761124460993147845175753724007023198168736337890625 : Rat) / 1279703441094180675919678181370054835379115119824936936009768964229280808236172147173241352395893207716771979076785015754049)
def q11EdgeS005G037082P02LogP6 : Rat := ((177103526302406907317768995083312821357899173250738133496799159021050328448576697733305240760637348349400512824478385664682011962890625 : Rat) / 5352186093891175517155452666599830542499909710180550371577528594627396050675717000508656593381631900821177270978075172720248052419901602625653037441)
theorem q11EdgeS005G037082P02LogH6_exact : hsum (q11EdgeS005G037082P02LogY ^ 2) 6 0 = q11EdgeS005G037082P02LogH6 := by
  have hBridge1 : q11EdgeS005G037082P02LogY = N3.frac (-153940278305) (2045082977247) := by simp only [q11EdgeS005G037082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2045082977247 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2045082977247 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4182364383825453519699009 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-153940278305 : Int) * (-153940278305 : Int) * (4182364383825453519699009 : Int) = (23697609284620853673025 : Int) * 2045082977247 * 2045082977247 := by decide +kernel
  have hBridge6 : (q11EdgeS005G037082P02LogY * q11EdgeS005G037082P02LogY) = N3.frac (23697609284620853673025) (4182364383825453519699009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082P02LogY ^ 2) = (q11EdgeS005G037082P02LogY * q11EdgeS005G037082P02LogY) := pow_two q11EdgeS005G037082P02LogY
  have hBridge8 : (q11EdgeS005G037082P02LogY ^ 2) = N3.frac (23697609284620853673025) (4182364383825453519699009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G037082P02LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G037082P02LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G037082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G037082P02LogH5_exact : hsum (q11EdgeS005G037082P02LogY ^ 2) 5 1 = q11EdgeS005G037082P02LogH5 := by
  have hBridge1 : q11EdgeS005G037082P02LogY = N3.frac (-153940278305) (2045082977247) := by simp only [q11EdgeS005G037082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2045082977247 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2045082977247 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4182364383825453519699009 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-153940278305 : Int) * (-153940278305 : Int) * (4182364383825453519699009 : Int) = (23697609284620853673025 : Int) * 2045082977247 * 2045082977247 := by decide +kernel
  have hBridge6 : (q11EdgeS005G037082P02LogY * q11EdgeS005G037082P02LogY) = N3.frac (23697609284620853673025) (4182364383825453519699009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082P02LogY ^ 2) = (q11EdgeS005G037082P02LogY * q11EdgeS005G037082P02LogY) := pow_two q11EdgeS005G037082P02LogY
  have hBridge8 : (q11EdgeS005G037082P02LogY ^ 2) = N3.frac (23697609284620853673025) (4182364383825453519699009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G037082P02LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G037082P02LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G037082P02LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G037082P02LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4182364383825453519699009 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (23697609284620853673025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4182364383825453519699009 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G037082P02LogY ^ 2) * q11EdgeS005G037082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G037082P02LogY ^ 2) * q11EdgeS005G037082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G037082P02LogY ^ 2) * q11EdgeS005G037082P02LogH6)) = q11EdgeS005G037082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G037082P02LogY ^ 2) 5 0 q11EdgeS005G037082P02LogH6 q11EdgeS005G037082P02LogH5 q11EdgeS005G037082P02LogH6_exact hBridge32
theorem q11EdgeS005G037082P02LogH4_exact : hsum (q11EdgeS005G037082P02LogY ^ 2) 4 2 = q11EdgeS005G037082P02LogH4 := by
  have hBridge1 : q11EdgeS005G037082P02LogY = N3.frac (-153940278305) (2045082977247) := by simp only [q11EdgeS005G037082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2045082977247 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2045082977247 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4182364383825453519699009 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-153940278305 : Int) * (-153940278305 : Int) * (4182364383825453519699009 : Int) = (23697609284620853673025 : Int) * 2045082977247 * 2045082977247 := by decide +kernel
  have hBridge6 : (q11EdgeS005G037082P02LogY * q11EdgeS005G037082P02LogY) = N3.frac (23697609284620853673025) (4182364383825453519699009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082P02LogY ^ 2) = (q11EdgeS005G037082P02LogY * q11EdgeS005G037082P02LogY) := pow_two q11EdgeS005G037082P02LogY
  have hBridge8 : (q11EdgeS005G037082P02LogY ^ 2) = N3.frac (23697609284620853673025) (4182364383825453519699009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G037082P02LogH4 = N3.frac (155620493958389146127092) (1394121461275151173233003) := by simp only [q11EdgeS005G037082P02LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G037082P02LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G037082P02LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4182364383825453519699009 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (4182364383825453519699009 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (23697609284620853673025 : Int) * (1 : Int) * (4182364383825453519699009 : Int) = (2154328116783713970275 : Int) * 4182364383825453519699009 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G037082P02LogY ^ 2) * q11EdgeS005G037082P02LogH5) = N3.frac (2154328116783713970275) (4182364383825453519699009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (4182364383825453519699009 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1394121461275151173233003 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 4182364383825453519699009 + (2154328116783713970275 : Int) * 9) * (1394121461275151173233003 : Int) = (155620493958389146127092 : Int) * 9 * 4182364383825453519699009 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G037082P02LogY ^ 2) * q11EdgeS005G037082P02LogH5)) = N3.frac (155620493958389146127092) (1394121461275151173233003) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1394121461275151173233003 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1394121461275151173233003 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (155620493958389146127092 : Int) * 1394121461275151173233003 = (155620493958389146127092 : Int) * 1394121461275151173233003 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G037082P02LogY ^ 2) * q11EdgeS005G037082P02LogH5)) = q11EdgeS005G037082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G037082P02LogY ^ 2) 4 1 q11EdgeS005G037082P02LogH5 q11EdgeS005G037082P02LogH4 q11EdgeS005G037082P02LogH5_exact hBridge32
theorem q11EdgeS005G037082P02LogH3_exact : hsum (q11EdgeS005G037082P02LogY ^ 2) 3 3 = q11EdgeS005G037082P02LogH3 := by
  have hBridge1 : q11EdgeS005G037082P02LogY = N3.frac (-153940278305) (2045082977247) := by simp only [q11EdgeS005G037082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2045082977247 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2045082977247 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4182364383825453519699009 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-153940278305 : Int) * (-153940278305 : Int) * (4182364383825453519699009 : Int) = (23697609284620853673025 : Int) * 2045082977247 * 2045082977247 := by decide +kernel
  have hBridge6 : (q11EdgeS005G037082P02LogY * q11EdgeS005G037082P02LogY) = N3.frac (23697609284620853673025) (4182364383825453519699009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082P02LogY ^ 2) = (q11EdgeS005G037082P02LogY * q11EdgeS005G037082P02LogY) := pow_two q11EdgeS005G037082P02LogY
  have hBridge8 : (q11EdgeS005G037082P02LogY ^ 2) = N3.frac (23697609284620853673025) (4182364383825453519699009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G037082P02LogH3 = N3.frac (5856538782001427739627401590280844065389619847127) (40815067624547219478775117433411544558165896358189) := by simp only [q11EdgeS005G037082P02LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G037082P02LogH4 = N3.frac (155620493958389146127092) (1394121461275151173233003) := by simp only [q11EdgeS005G037082P02LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4182364383825453519699009 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1394121461275151173233003 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (5830723946363888496967873919058792079737985194027 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (23697609284620853673025 : Int) * (155620493958389146127092 : Int) * (5830723946363888496967873919058792079737985194027 : Int) = (3687833662505606094218238746007426521662093300 : Int) * 4182364383825453519699009 * 1394121461275151173233003 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G037082P02LogY ^ 2) * q11EdgeS005G037082P02LogH4) = N3.frac (3687833662505606094218238746007426521662093300) (5830723946363888496967873919058792079737985194027) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (5830723946363888496967873919058792079737985194027 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (40815067624547219478775117433411544558165896358189 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 5830723946363888496967873919058792079737985194027 + (3687833662505606094218238746007426521662093300 : Int) * 7) * (40815067624547219478775117433411544558165896358189 : Int) = (5856538782001427739627401590280844065389619847127 : Int) * 7 * 5830723946363888496967873919058792079737985194027 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G037082P02LogY ^ 2) * q11EdgeS005G037082P02LogH4)) = N3.frac (5856538782001427739627401590280844065389619847127) (40815067624547219478775117433411544558165896358189) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (40815067624547219478775117433411544558165896358189 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (40815067624547219478775117433411544558165896358189 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (5856538782001427739627401590280844065389619847127 : Int) * 40815067624547219478775117433411544558165896358189 = (5856538782001427739627401590280844065389619847127 : Int) * 40815067624547219478775117433411544558165896358189 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G037082P02LogY ^ 2) * q11EdgeS005G037082P02LogH4)) = q11EdgeS005G037082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G037082P02LogY ^ 2) 3 2 q11EdgeS005G037082P02LogH4 q11EdgeS005G037082P02LogH3 q11EdgeS005G037082P02LogH4_exact hBridge32
theorem q11EdgeS005G037082P02LogH2_exact : hsum (q11EdgeS005G037082P02LogY ^ 2) 2 4 = q11EdgeS005G037082P02LogH2 := by
  have hBridge1 : q11EdgeS005G037082P02LogY = N3.frac (-153940278305) (2045082977247) := by simp only [q11EdgeS005G037082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2045082977247 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2045082977247 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4182364383825453519699009 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-153940278305 : Int) * (-153940278305 : Int) * (4182364383825453519699009 : Int) = (23697609284620853673025 : Int) * 2045082977247 * 2045082977247 := by decide +kernel
  have hBridge6 : (q11EdgeS005G037082P02LogY * q11EdgeS005G037082P02LogY) = N3.frac (23697609284620853673025) (4182364383825453519699009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082P02LogY ^ 2) = (q11EdgeS005G037082P02LogY * q11EdgeS005G037082P02LogY) := pow_two q11EdgeS005G037082P02LogY
  have hBridge8 : (q11EdgeS005G037082P02LogY ^ 2) = N3.frac (23697609284620853673025) (4182364383825453519699009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G037082P02LogH2 = N3.frac (171397414995414144175737790289728099427345420159263003040536705749250580576) (853517425781668242385742241628651059883887202132669968335511897822661673505) := by simp only [q11EdgeS005G037082P02LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G037082P02LogH3 = N3.frac (5856538782001427739627401590280844065389619847127) (40815067624547219478775117433411544558165896358189) := by simp only [q11EdgeS005G037082P02LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4182364383825453519699009 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (40815067624547219478775117433411544558165896358189 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (170703485156333648477148448325730211976777440426533993667102379564532334701 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (23697609284620853673025 : Int) * (5856538782001427739627401590280844065389619847127 : Int) * (170703485156333648477148448325730211976777440426533993667102379564532334701 : Int) = (138785967816099139717868392799577490113595946545801874686865236943649175 : Int) * 4182364383825453519699009 * 40815067624547219478775117433411544558165896358189 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G037082P02LogY ^ 2) * q11EdgeS005G037082P02LogH3) = N3.frac (138785967816099139717868392799577490113595946545801874686865236943649175) (170703485156333648477148448325730211976777440426533993667102379564532334701) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (170703485156333648477148448325730211976777440426533993667102379564532334701 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (853517425781668242385742241628651059883887202132669968335511897822661673505 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 170703485156333648477148448325730211976777440426533993667102379564532334701 + (138785967816099139717868392799577490113595946545801874686865236943649175 : Int) * 5) * (853517425781668242385742241628651059883887202132669968335511897822661673505 : Int) = (171397414995414144175737790289728099427345420159263003040536705749250580576 : Int) * 5 * 170703485156333648477148448325730211976777440426533993667102379564532334701 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G037082P02LogY ^ 2) * q11EdgeS005G037082P02LogH3)) = N3.frac (171397414995414144175737790289728099427345420159263003040536705749250580576) (853517425781668242385742241628651059883887202132669968335511897822661673505) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (853517425781668242385742241628651059883887202132669968335511897822661673505 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (853517425781668242385742241628651059883887202132669968335511897822661673505 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (171397414995414144175737790289728099427345420159263003040536705749250580576 : Int) * 853517425781668242385742241628651059883887202132669968335511897822661673505 = (171397414995414144175737790289728099427345420159263003040536705749250580576 : Int) * 853517425781668242385742241628651059883887202132669968335511897822661673505 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G037082P02LogY ^ 2) * q11EdgeS005G037082P02LogH3)) = q11EdgeS005G037082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G037082P02LogY ^ 2) 2 3 q11EdgeS005G037082P02LogH3 q11EdgeS005G037082P02LogH2 q11EdgeS005G037082P02LogH3_exact hBridge32
theorem q11EdgeS005G037082P02LogH1_exact : hsum (q11EdgeS005G037082P02LogY ^ 2) 1 5 = q11EdgeS005G037082P02LogH1 := by
  have hBridge1 : q11EdgeS005G037082P02LogY = N3.frac (-153940278305) (2045082977247) := by simp only [q11EdgeS005G037082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2045082977247 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2045082977247 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4182364383825453519699009 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-153940278305 : Int) * (-153940278305 : Int) * (4182364383825453519699009 : Int) = (23697609284620853673025 : Int) * 2045082977247 * 2045082977247 := by decide +kernel
  have hBridge6 : (q11EdgeS005G037082P02LogY * q11EdgeS005G037082P02LogY) = N3.frac (23697609284620853673025) (4182364383825453519699009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082P02LogY ^ 2) = (q11EdgeS005G037082P02LogY * q11EdgeS005G037082P02LogY) := pow_two q11EdgeS005G037082P02LogY
  have hBridge8 : (q11EdgeS005G037082P02LogY ^ 2) = N3.frac (23697609284620853673025) (4182364383825453519699009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G037082P02LogH1 = N3.frac (238793733965500011585168490097820685236383399287808922792405526305148038747993667701118626519369583) (713944176512726830902451007410464826082940711394407337475607119005991560829361824988250445566011309) := by simp only [q11EdgeS005G037082P02LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G037082P02LogH2 = N3.frac (171397414995414144175737790289728099427345420159263003040536705749250580576) (853517425781668242385742241628651059883887202132669968335511897822661673505) := by simp only [q11EdgeS005G037082P02LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4182364383825453519699009 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (853517425781668242385742241628651059883887202132669968335511897822661673505 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (713944176512726830902451007410464826082940711394407337475607119005991560829361824988250445566011309 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (23697609284620853673025 : Int) * (171397414995414144175737790289728099427345420159263003040536705749250580576 : Int) * (713944176512726830902451007410464826082940711394407337475607119005991560829361824988250445566011309 : Int) = (812341794591067951018154294332409875403162156339810300536486636484185138206392705035144664032480 : Int) * 4182364383825453519699009 * 853517425781668242385742241628651059883887202132669968335511897822661673505 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G037082P02LogY ^ 2) * q11EdgeS005G037082P02LogH2) = N3.frac (812341794591067951018154294332409875403162156339810300536486636484185138206392705035144664032480) (713944176512726830902451007410464826082940711394407337475607119005991560829361824988250445566011309) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (713944176512726830902451007410464826082940711394407337475607119005991560829361824988250445566011309 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (713944176512726830902451007410464826082940711394407337475607119005991560829361824988250445566011309 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 713944176512726830902451007410464826082940711394407337475607119005991560829361824988250445566011309 + (812341794591067951018154294332409875403162156339810300536486636484185138206392705035144664032480 : Int) * 3) * (713944176512726830902451007410464826082940711394407337475607119005991560829361824988250445566011309 : Int) = (238793733965500011585168490097820685236383399287808922792405526305148038747993667701118626519369583 : Int) * 3 * 713944176512726830902451007410464826082940711394407337475607119005991560829361824988250445566011309 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G037082P02LogY ^ 2) * q11EdgeS005G037082P02LogH2)) = N3.frac (238793733965500011585168490097820685236383399287808922792405526305148038747993667701118626519369583) (713944176512726830902451007410464826082940711394407337475607119005991560829361824988250445566011309) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (713944176512726830902451007410464826082940711394407337475607119005991560829361824988250445566011309 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (713944176512726830902451007410464826082940711394407337475607119005991560829361824988250445566011309 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (238793733965500011585168490097820685236383399287808922792405526305148038747993667701118626519369583 : Int) * 713944176512726830902451007410464826082940711394407337475607119005991560829361824988250445566011309 = (238793733965500011585168490097820685236383399287808922792405526305148038747993667701118626519369583 : Int) * 713944176512726830902451007410464826082940711394407337475607119005991560829361824988250445566011309 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G037082P02LogY ^ 2) * q11EdgeS005G037082P02LogH2)) = q11EdgeS005G037082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G037082P02LogY ^ 2) 1 4 q11EdgeS005G037082P02LogH2 q11EdgeS005G037082P02LogH1 q11EdgeS005G037082P02LogH2_exact hBridge32
theorem q11EdgeS005G037082P02LogH0_exact : hsum (q11EdgeS005G037082P02LogY ^ 2) 0 6 = q11EdgeS005G037082P02LogH0 := by
  have hBridge1 : q11EdgeS005G037082P02LogY = N3.frac (-153940278305) (2045082977247) := by simp only [q11EdgeS005G037082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2045082977247 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2045082977247 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4182364383825453519699009 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-153940278305 : Int) * (-153940278305 : Int) * (4182364383825453519699009 : Int) = (23697609284620853673025 : Int) * 2045082977247 * 2045082977247 := by decide +kernel
  have hBridge6 : (q11EdgeS005G037082P02LogY * q11EdgeS005G037082P02LogY) = N3.frac (23697609284620853673025) (4182364383825453519699009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082P02LogY ^ 2) = (q11EdgeS005G037082P02LogY * q11EdgeS005G037082P02LogY) := pow_two q11EdgeS005G037082P02LogY
  have hBridge8 : (q11EdgeS005G037082P02LogY ^ 2) = N3.frac (23697609284620853673025) (4182364383825453519699009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G037082P02LogH0 = N3.frac (2991633536493551692322986388278597658666250965883042608096725902945337035208345715963806795515683240048905086861411382691356) (2985974695886421577145915756530127949217935279591519517356127583201655219217735010070896488923750818005801284512498370092781) := by simp only [q11EdgeS005G037082P02LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G037082P02LogH1 = N3.frac (238793733965500011585168490097820685236383399287808922792405526305148038747993667701118626519369583) (713944176512726830902451007410464826082940711394407337475607119005991560829361824988250445566011309) := by simp only [q11EdgeS005G037082P02LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4182364383825453519699009 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (713944176512726830902451007410464826082940711394407337475607119005991560829361824988250445566011309 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2985974695886421577145915756530127949217935279591519517356127583201655219217735010070896488923750818005801284512498370092781 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (23697609284620853673025 : Int) * (238793733965500011585168490097820685236383399287808922792405526305148038747993667701118626519369583 : Int) * (2985974695886421577145915756530127949217935279591519517356127583201655219217735010070896488923750818005801284512498370092781 : Int) = (5658840607130115177070631748469709448315686291523090740598319743681815990610705892910306591932422043103802348913012598575 : Int) * 4182364383825453519699009 * 713944176512726830902451007410464826082940711394407337475607119005991560829361824988250445566011309 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G037082P02LogY ^ 2) * q11EdgeS005G037082P02LogH1) = N3.frac (5658840607130115177070631748469709448315686291523090740598319743681815990610705892910306591932422043103802348913012598575) (2985974695886421577145915756530127949217935279591519517356127583201655219217735010070896488923750818005801284512498370092781) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2985974695886421577145915756530127949217935279591519517356127583201655219217735010070896488923750818005801284512498370092781 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2985974695886421577145915756530127949217935279591519517356127583201655219217735010070896488923750818005801284512498370092781 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 2985974695886421577145915756530127949217935279591519517356127583201655219217735010070896488923750818005801284512498370092781 + (5658840607130115177070631748469709448315686291523090740598319743681815990610705892910306591932422043103802348913012598575 : Int) * 1) * (2985974695886421577145915756530127949217935279591519517356127583201655219217735010070896488923750818005801284512498370092781 : Int) = (2991633536493551692322986388278597658666250965883042608096725902945337035208345715963806795515683240048905086861411382691356 : Int) * 1 * 2985974695886421577145915756530127949217935279591519517356127583201655219217735010070896488923750818005801284512498370092781 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G037082P02LogY ^ 2) * q11EdgeS005G037082P02LogH1)) = N3.frac (2991633536493551692322986388278597658666250965883042608096725902945337035208345715963806795515683240048905086861411382691356) (2985974695886421577145915756530127949217935279591519517356127583201655219217735010070896488923750818005801284512498370092781) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2985974695886421577145915756530127949217935279591519517356127583201655219217735010070896488923750818005801284512498370092781 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2985974695886421577145915756530127949217935279591519517356127583201655219217735010070896488923750818005801284512498370092781 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2991633536493551692322986388278597658666250965883042608096725902945337035208345715963806795515683240048905086861411382691356 : Int) * 2985974695886421577145915756530127949217935279591519517356127583201655219217735010070896488923750818005801284512498370092781 = (2991633536493551692322986388278597658666250965883042608096725902945337035208345715963806795515683240048905086861411382691356 : Int) * 2985974695886421577145915756530127949217935279591519517356127583201655219217735010070896488923750818005801284512498370092781 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G037082P02LogY ^ 2) * q11EdgeS005G037082P02LogH1)) = q11EdgeS005G037082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G037082P02LogY ^ 2) 0 5 q11EdgeS005G037082P02LogH1 q11EdgeS005G037082P02LogH0 q11EdgeS005G037082P02LogH1_exact hBridge32
theorem q11EdgeS005G037082P02LogP0_exact : (q11EdgeS005G037082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G037082P02LogP0 := by
  have hBridge1 : q11EdgeS005G037082P02LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G037082P02LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G037082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G037082P02LogP1_exact : (q11EdgeS005G037082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G037082P02LogP1 := by
  have hBridge1 : q11EdgeS005G037082P02LogP1 = N3.frac (23697609284620853673025) (4182364383825453519699009) := by simp only [q11EdgeS005G037082P02LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G037082P02LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G037082P02LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G037082P02LogY = N3.frac (-153940278305) (2045082977247) := by simp only [q11EdgeS005G037082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2045082977247 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2045082977247 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4182364383825453519699009 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-153940278305 : Int) * (-153940278305 : Int) * (4182364383825453519699009 : Int) = (23697609284620853673025 : Int) * 2045082977247 * 2045082977247 := by decide +kernel
  have hBridge8 : (q11EdgeS005G037082P02LogY * q11EdgeS005G037082P02LogY) = N3.frac (23697609284620853673025) (4182364383825453519699009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G037082P02LogY ^ 2) = (q11EdgeS005G037082P02LogY * q11EdgeS005G037082P02LogY) := pow_two q11EdgeS005G037082P02LogY
  have hBridge10 : (q11EdgeS005G037082P02LogY ^ 2) = N3.frac (23697609284620853673025) (4182364383825453519699009) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4182364383825453519699009 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4182364383825453519699009 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (23697609284620853673025 : Int) * (4182364383825453519699009 : Int) = (23697609284620853673025 : Int) * 1 * 4182364383825453519699009 := by decide +kernel
  have hBridge15 : (q11EdgeS005G037082P02LogP0 * (q11EdgeS005G037082P02LogY ^ 2)) = N3.frac (23697609284620853673025) (4182364383825453519699009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4182364383825453519699009 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4182364383825453519699009 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (23697609284620853673025 : Int) * 4182364383825453519699009 = (23697609284620853673025 : Int) * 4182364383825453519699009 := by decide +kernel
  have hBridge19 : (q11EdgeS005G037082P02LogP0 * (q11EdgeS005G037082P02LogY ^ 2)) = q11EdgeS005G037082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G037082P02LogY ^ 2) 0 q11EdgeS005G037082P02LogP0 q11EdgeS005G037082P02LogP1 q11EdgeS005G037082P02LogP0_exact hBridge19
theorem q11EdgeS005G037082P02LogP2_exact : (q11EdgeS005G037082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G037082P02LogP2 := by
  have hBridge1 : q11EdgeS005G037082P02LogP2 = N3.frac (561576685806548488188150940011508633612650625) (17492171839091665490903621757176376239213955582081) := by simp only [q11EdgeS005G037082P02LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G037082P02LogP1 = N3.frac (23697609284620853673025) (4182364383825453519699009) := by simp only [q11EdgeS005G037082P02LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G037082P02LogY = N3.frac (-153940278305) (2045082977247) := by simp only [q11EdgeS005G037082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2045082977247 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2045082977247 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4182364383825453519699009 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-153940278305 : Int) * (-153940278305 : Int) * (4182364383825453519699009 : Int) = (23697609284620853673025 : Int) * 2045082977247 * 2045082977247 := by decide +kernel
  have hBridge8 : (q11EdgeS005G037082P02LogY * q11EdgeS005G037082P02LogY) = N3.frac (23697609284620853673025) (4182364383825453519699009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G037082P02LogY ^ 2) = (q11EdgeS005G037082P02LogY * q11EdgeS005G037082P02LogY) := pow_two q11EdgeS005G037082P02LogY
  have hBridge10 : (q11EdgeS005G037082P02LogY ^ 2) = N3.frac (23697609284620853673025) (4182364383825453519699009) := hBridge9.trans hBridge8
  have hInt11 : (4182364383825453519699009 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4182364383825453519699009 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (17492171839091665490903621757176376239213955582081 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (23697609284620853673025 : Int) * (23697609284620853673025 : Int) * (17492171839091665490903621757176376239213955582081 : Int) = (561576685806548488188150940011508633612650625 : Int) * 4182364383825453519699009 * 4182364383825453519699009 := by decide +kernel
  have hBridge15 : (q11EdgeS005G037082P02LogP1 * (q11EdgeS005G037082P02LogY ^ 2)) = N3.frac (561576685806548488188150940011508633612650625) (17492171839091665490903621757176376239213955582081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (17492171839091665490903621757176376239213955582081 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (17492171839091665490903621757176376239213955582081 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (561576685806548488188150940011508633612650625 : Int) * 17492171839091665490903621757176376239213955582081 = (561576685806548488188150940011508633612650625 : Int) * 17492171839091665490903621757176376239213955582081 := by decide +kernel
  have hBridge19 : (q11EdgeS005G037082P02LogP1 * (q11EdgeS005G037082P02LogY ^ 2)) = q11EdgeS005G037082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G037082P02LogY ^ 2) 1 q11EdgeS005G037082P02LogP1 q11EdgeS005G037082P02LogP2 q11EdgeS005G037082P02LogP1_exact hBridge19
theorem q11EdgeS005G037082P02LogP3_exact : (q11EdgeS005G037082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G037082P02LogP3 := by
  have hBridge1 : q11EdgeS005G037082P02LogP3 = N3.frac (13308024883595871429751892068299428401134555481798315615637311890625) (73158636495571563633063620711027233704333188754228854428758162670513857729) := by simp only [q11EdgeS005G037082P02LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G037082P02LogP2 = N3.frac (561576685806548488188150940011508633612650625) (17492171839091665490903621757176376239213955582081) := by simp only [q11EdgeS005G037082P02LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G037082P02LogY = N3.frac (-153940278305) (2045082977247) := by simp only [q11EdgeS005G037082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2045082977247 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2045082977247 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4182364383825453519699009 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-153940278305 : Int) * (-153940278305 : Int) * (4182364383825453519699009 : Int) = (23697609284620853673025 : Int) * 2045082977247 * 2045082977247 := by decide +kernel
  have hBridge8 : (q11EdgeS005G037082P02LogY * q11EdgeS005G037082P02LogY) = N3.frac (23697609284620853673025) (4182364383825453519699009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G037082P02LogY ^ 2) = (q11EdgeS005G037082P02LogY * q11EdgeS005G037082P02LogY) := pow_two q11EdgeS005G037082P02LogY
  have hBridge10 : (q11EdgeS005G037082P02LogY ^ 2) = N3.frac (23697609284620853673025) (4182364383825453519699009) := hBridge9.trans hBridge8
  have hInt11 : (17492171839091665490903621757176376239213955582081 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4182364383825453519699009 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (73158636495571563633063620711027233704333188754228854428758162670513857729 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (561576685806548488188150940011508633612650625 : Int) * (23697609284620853673025 : Int) * (73158636495571563633063620711027233704333188754228854428758162670513857729 : Int) = (13308024883595871429751892068299428401134555481798315615637311890625 : Int) * 17492171839091665490903621757176376239213955582081 * 4182364383825453519699009 := by decide +kernel
  have hBridge15 : (q11EdgeS005G037082P02LogP2 * (q11EdgeS005G037082P02LogY ^ 2)) = N3.frac (13308024883595871429751892068299428401134555481798315615637311890625) (73158636495571563633063620711027233704333188754228854428758162670513857729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (73158636495571563633063620711027233704333188754228854428758162670513857729 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (73158636495571563633063620711027233704333188754228854428758162670513857729 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (13308024883595871429751892068299428401134555481798315615637311890625 : Int) * 73158636495571563633063620711027233704333188754228854428758162670513857729 = (13308024883595871429751892068299428401134555481798315615637311890625 : Int) * 73158636495571563633063620711027233704333188754228854428758162670513857729 := by decide +kernel
  have hBridge19 : (q11EdgeS005G037082P02LogP2 * (q11EdgeS005G037082P02LogY ^ 2)) = q11EdgeS005G037082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G037082P02LogY ^ 2) 2 q11EdgeS005G037082P02LogP2 q11EdgeS005G037082P02LogP3 q11EdgeS005G037082P02LogP2_exact hBridge19
theorem q11EdgeS005G037082P02LogP4_exact : (q11EdgeS005G037082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G037082P02LogP4 := by
  have hBridge1 : q11EdgeS005G037082P02LogP4 = N3.frac (315368374041466878227447386141185617025666582407029248996814070618305231776032038312890625) (305976075648311498958193288890199211178403162026174573203831622431139240355440782137821619528290561) := by simp only [q11EdgeS005G037082P02LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G037082P02LogP3 = N3.frac (13308024883595871429751892068299428401134555481798315615637311890625) (73158636495571563633063620711027233704333188754228854428758162670513857729) := by simp only [q11EdgeS005G037082P02LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G037082P02LogY = N3.frac (-153940278305) (2045082977247) := by simp only [q11EdgeS005G037082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2045082977247 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2045082977247 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4182364383825453519699009 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-153940278305 : Int) * (-153940278305 : Int) * (4182364383825453519699009 : Int) = (23697609284620853673025 : Int) * 2045082977247 * 2045082977247 := by decide +kernel
  have hBridge8 : (q11EdgeS005G037082P02LogY * q11EdgeS005G037082P02LogY) = N3.frac (23697609284620853673025) (4182364383825453519699009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G037082P02LogY ^ 2) = (q11EdgeS005G037082P02LogY * q11EdgeS005G037082P02LogY) := pow_two q11EdgeS005G037082P02LogY
  have hBridge10 : (q11EdgeS005G037082P02LogY ^ 2) = N3.frac (23697609284620853673025) (4182364383825453519699009) := hBridge9.trans hBridge8
  have hInt11 : (73158636495571563633063620711027233704333188754228854428758162670513857729 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4182364383825453519699009 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (305976075648311498958193288890199211178403162026174573203831622431139240355440782137821619528290561 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (13308024883595871429751892068299428401134555481798315615637311890625 : Int) * (23697609284620853673025 : Int) * (305976075648311498958193288890199211178403162026174573203831622431139240355440782137821619528290561 : Int) = (315368374041466878227447386141185617025666582407029248996814070618305231776032038312890625 : Int) * 73158636495571563633063620711027233704333188754228854428758162670513857729 * 4182364383825453519699009 := by decide +kernel
  have hBridge15 : (q11EdgeS005G037082P02LogP3 * (q11EdgeS005G037082P02LogY ^ 2)) = N3.frac (315368374041466878227447386141185617025666582407029248996814070618305231776032038312890625) (305976075648311498958193288890199211178403162026174573203831622431139240355440782137821619528290561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (305976075648311498958193288890199211178403162026174573203831622431139240355440782137821619528290561 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (305976075648311498958193288890199211178403162026174573203831622431139240355440782137821619528290561 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (315368374041466878227447386141185617025666582407029248996814070618305231776032038312890625 : Int) * 305976075648311498958193288890199211178403162026174573203831622431139240355440782137821619528290561 = (315368374041466878227447386141185617025666582407029248996814070618305231776032038312890625 : Int) * 305976075648311498958193288890199211178403162026174573203831622431139240355440782137821619528290561 := by decide +kernel
  have hBridge19 : (q11EdgeS005G037082P02LogP3 * (q11EdgeS005G037082P02LogY ^ 2)) = q11EdgeS005G037082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G037082P02LogY ^ 2) 3 q11EdgeS005G037082P02LogP3 q11EdgeS005G037082P02LogP4 q11EdgeS005G037082P02LogP3_exact hBridge19
theorem q11EdgeS005G037082P02LogP5_exact : (q11EdgeS005G037082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G037082P02LogP5 := by
  have hBridge1 : q11EdgeS005G037082P02LogP5 = N3.frac (7473476508760847707840821416447284323850395441096053471272851761124460993147845175753724007023198168736337890625) (1279703441094180675919678181370054835379115119824936936009768964229280808236172147173241352395893207716771979076785015754049) := by simp only [q11EdgeS005G037082P02LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G037082P02LogP4 = N3.frac (315368374041466878227447386141185617025666582407029248996814070618305231776032038312890625) (305976075648311498958193288890199211178403162026174573203831622431139240355440782137821619528290561) := by simp only [q11EdgeS005G037082P02LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G037082P02LogY = N3.frac (-153940278305) (2045082977247) := by simp only [q11EdgeS005G037082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2045082977247 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2045082977247 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4182364383825453519699009 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-153940278305 : Int) * (-153940278305 : Int) * (4182364383825453519699009 : Int) = (23697609284620853673025 : Int) * 2045082977247 * 2045082977247 := by decide +kernel
  have hBridge8 : (q11EdgeS005G037082P02LogY * q11EdgeS005G037082P02LogY) = N3.frac (23697609284620853673025) (4182364383825453519699009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G037082P02LogY ^ 2) = (q11EdgeS005G037082P02LogY * q11EdgeS005G037082P02LogY) := pow_two q11EdgeS005G037082P02LogY
  have hBridge10 : (q11EdgeS005G037082P02LogY ^ 2) = N3.frac (23697609284620853673025) (4182364383825453519699009) := hBridge9.trans hBridge8
  have hInt11 : (305976075648311498958193288890199211178403162026174573203831622431139240355440782137821619528290561 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4182364383825453519699009 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1279703441094180675919678181370054835379115119824936936009768964229280808236172147173241352395893207716771979076785015754049 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (315368374041466878227447386141185617025666582407029248996814070618305231776032038312890625 : Int) * (23697609284620853673025 : Int) * (1279703441094180675919678181370054835379115119824936936009768964229280808236172147173241352395893207716771979076785015754049 : Int) = (7473476508760847707840821416447284323850395441096053471272851761124460993147845175753724007023198168736337890625 : Int) * 305976075648311498958193288890199211178403162026174573203831622431139240355440782137821619528290561 * 4182364383825453519699009 := by decide +kernel
  have hBridge15 : (q11EdgeS005G037082P02LogP4 * (q11EdgeS005G037082P02LogY ^ 2)) = N3.frac (7473476508760847707840821416447284323850395441096053471272851761124460993147845175753724007023198168736337890625) (1279703441094180675919678181370054835379115119824936936009768964229280808236172147173241352395893207716771979076785015754049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1279703441094180675919678181370054835379115119824936936009768964229280808236172147173241352395893207716771979076785015754049 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1279703441094180675919678181370054835379115119824936936009768964229280808236172147173241352395893207716771979076785015754049 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (7473476508760847707840821416447284323850395441096053471272851761124460993147845175753724007023198168736337890625 : Int) * 1279703441094180675919678181370054835379115119824936936009768964229280808236172147173241352395893207716771979076785015754049 = (7473476508760847707840821416447284323850395441096053471272851761124460993147845175753724007023198168736337890625 : Int) * 1279703441094180675919678181370054835379115119824936936009768964229280808236172147173241352395893207716771979076785015754049 := by decide +kernel
  have hBridge19 : (q11EdgeS005G037082P02LogP4 * (q11EdgeS005G037082P02LogY ^ 2)) = q11EdgeS005G037082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G037082P02LogY ^ 2) 4 q11EdgeS005G037082P02LogP4 q11EdgeS005G037082P02LogP5 q11EdgeS005G037082P02LogP4_exact hBridge19
theorem q11EdgeS005G037082P02LogP6_exact : (q11EdgeS005G037082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G037082P02LogP6 := by
  have hBridge1 : q11EdgeS005G037082P02LogP6 = N3.frac (177103526302406907317768995083312821357899173250738133496799159021050328448576697733305240760637348349400512824478385664682011962890625) (5352186093891175517155452666599830542499909710180550371577528594627396050675717000508656593381631900821177270978075172720248052419901602625653037441) := by simp only [q11EdgeS005G037082P02LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G037082P02LogP5 = N3.frac (7473476508760847707840821416447284323850395441096053471272851761124460993147845175753724007023198168736337890625) (1279703441094180675919678181370054835379115119824936936009768964229280808236172147173241352395893207716771979076785015754049) := by simp only [q11EdgeS005G037082P02LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G037082P02LogY = N3.frac (-153940278305) (2045082977247) := by simp only [q11EdgeS005G037082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2045082977247 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2045082977247 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4182364383825453519699009 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-153940278305 : Int) * (-153940278305 : Int) * (4182364383825453519699009 : Int) = (23697609284620853673025 : Int) * 2045082977247 * 2045082977247 := by decide +kernel
  have hBridge8 : (q11EdgeS005G037082P02LogY * q11EdgeS005G037082P02LogY) = N3.frac (23697609284620853673025) (4182364383825453519699009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G037082P02LogY ^ 2) = (q11EdgeS005G037082P02LogY * q11EdgeS005G037082P02LogY) := pow_two q11EdgeS005G037082P02LogY
  have hBridge10 : (q11EdgeS005G037082P02LogY ^ 2) = N3.frac (23697609284620853673025) (4182364383825453519699009) := hBridge9.trans hBridge8
  have hInt11 : (1279703441094180675919678181370054835379115119824936936009768964229280808236172147173241352395893207716771979076785015754049 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4182364383825453519699009 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (5352186093891175517155452666599830542499909710180550371577528594627396050675717000508656593381631900821177270978075172720248052419901602625653037441 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7473476508760847707840821416447284323850395441096053471272851761124460993147845175753724007023198168736337890625 : Int) * (23697609284620853673025 : Int) * (5352186093891175517155452666599830542499909710180550371577528594627396050675717000508656593381631900821177270978075172720248052419901602625653037441 : Int) = (177103526302406907317768995083312821357899173250738133496799159021050328448576697733305240760637348349400512824478385664682011962890625 : Int) * 1279703441094180675919678181370054835379115119824936936009768964229280808236172147173241352395893207716771979076785015754049 * 4182364383825453519699009 := by decide +kernel
  have hBridge15 : (q11EdgeS005G037082P02LogP5 * (q11EdgeS005G037082P02LogY ^ 2)) = N3.frac (177103526302406907317768995083312821357899173250738133496799159021050328448576697733305240760637348349400512824478385664682011962890625) (5352186093891175517155452666599830542499909710180550371577528594627396050675717000508656593381631900821177270978075172720248052419901602625653037441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5352186093891175517155452666599830542499909710180550371577528594627396050675717000508656593381631900821177270978075172720248052419901602625653037441 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (5352186093891175517155452666599830542499909710180550371577528594627396050675717000508656593381631900821177270978075172720248052419901602625653037441 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (177103526302406907317768995083312821357899173250738133496799159021050328448576697733305240760637348349400512824478385664682011962890625 : Int) * 5352186093891175517155452666599830542499909710180550371577528594627396050675717000508656593381631900821177270978075172720248052419901602625653037441 = (177103526302406907317768995083312821357899173250738133496799159021050328448576697733305240760637348349400512824478385664682011962890625 : Int) * 5352186093891175517155452666599830542499909710180550371577528594627396050675717000508656593381631900821177270978075172720248052419901602625653037441 := by decide +kernel
  have hBridge19 : (q11EdgeS005G037082P02LogP5 * (q11EdgeS005G037082P02LogY ^ 2)) = q11EdgeS005G037082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G037082P02LogY ^ 2) 5 q11EdgeS005G037082P02LogP5 q11EdgeS005G037082P02LogP6 q11EdgeS005G037082P02LogP5_exact hBridge19
def q11EdgeS005G037082P02LogPositive : QI := ⟨((-463982482227 : Rat) / 549755813888), ((-231991241113 : Rat) / 274877906944)⟩
theorem q11EdgeS005G037082P02LogPositive_exact : logPos q11EdgeS005G037082P02LogArgument q11EdgeS005G037082P02LogK = q11EdgeS005G037082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G037082P02LogArgument q11EdgeS005G037082P02LogK q11EdgeS005G037082P02LogDown q11EdgeS005G037082P02LogUp q11EdgeS005G037082P02LogY q11EdgeS005G037082P02LogH0 q11EdgeS005G037082P02LogP6 q11EdgeS005G037082P02LogPositive
    q11EdgeS005G037082P02LogDown_exact q11EdgeS005G037082P02LogUp_exact q11EdgeS005G037082P02LogY_exact q11EdgeS005G037082P02LogH0_exact q11EdgeS005G037082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G037082P02LogDown = N3.frac (945571349471) (1099511627776) := by simp only [q11EdgeS005G037082P02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G037082P02LogUp = N3.frac (29549104671) (34359738368) := by simp only [q11EdgeS005G037082P02LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G037082P02LogY = N3.frac (-153940278305) (2045082977247) := by simp only [q11EdgeS005G037082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G037082P02LogH0 = N3.frac (2991633536493551692322986388278597658666250965883042608096725902945337035208345715963806795515683240048905086861411382691356) (2985974695886421577145915756530127949217935279591519517356127583201655219217735010070896488923750818005801284512498370092781) := by simp only [q11EdgeS005G037082P02LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G037082P02LogP6 = N3.frac (177103526302406907317768995083312821357899173250738133496799159021050328448576697733305240760637348349400512824478385664682011962890625) (5352186093891175517155452666599830542499909710180550371577528594627396050675717000508656593381631900821177270978075172720248052419901602625653037441) := by simp only [q11EdgeS005G037082P02LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (945571349471 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G037082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2045082977247 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-153940278305 : Int) * 1 < (0 : Int) * 2045082977247 := by decide +kernel
  have hBridge16 : q11EdgeS005G037082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G037082P02LogY) = N3.frac (153940278305) (2045082977247) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-153940278305) (2045082977247))
  have hInt18 : (2045082977247 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2985974695886421577145915756530127949217935279591519517356127583201655219217735010070896488923750818005801284512498370092781 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (6106566021047608442750550688310882448440461506837182092567377887832819760096201964739694520114543281657655746248677077691579431101953907 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-153940278305 : Int) * (2991633536493551692322986388278597658666250965883042608096725902945337035208345715963806795515683240048905086861411382691356 : Int) * (6106566021047608442750550688310882448440461506837182092567377887832819760096201964739694520114543281657655746248677077691579431101953907 : Int) = (-460532899194388721354104256560334113450204068799010639170583031858707602401996323174122899408934503965352570881975867216602202557831580 : Int) * 2045082977247 * 2985974695886421577145915756530127949217935279591519517356127583201655219217735010070896488923750818005801284512498370092781 := by decide +kernel
  have hBridge22 : (q11EdgeS005G037082P02LogY * q11EdgeS005G037082P02LogH0) = N3.frac (-460532899194388721354104256560334113450204068799010639170583031858707602401996323174122899408934503965352570881975867216602202557831580) (6106566021047608442750550688310882448440461506837182092567377887832819760096201964739694520114543281657655746248677077691579431101953907) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (6106566021047608442750550688310882448440461506837182092567377887832819760096201964739694520114543281657655746248677077691579431101953907 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (6106566021047608442750550688310882448440461506837182092567377887832819760096201964739694520114543281657655746248677077691579431101953907 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-460532899194388721354104256560334113450204068799010639170583031858707602401996323174122899408934503965352570881975867216602202557831580 : Int) * (6106566021047608442750550688310882448440461506837182092567377887832819760096201964739694520114543281657655746248677077691579431101953907 : Int) = (-921065798388777442708208513120668226900408137598021278341166063717415204803992646348245798817869007930705141763951734433204405115663160 : Int) * 1 * 6106566021047608442750550688310882448440461506837182092567377887832819760096201964739694520114543281657655746248677077691579431101953907 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G037082P02LogY * q11EdgeS005G037082P02LogH0)) = N3.frac (-921065798388777442708208513120668226900408137598021278341166063717415204803992646348245798817869007930705141763951734433204405115663160) (6106566021047608442750550688310882448440461506837182092567377887832819760096201964739694520114543281657655746248677077691579431101953907) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2045082977247 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (5352186093891175517155452666599830542499909710180550371577528594627396050675717000508656593381631900821177270978075172720248052419901602625653037441 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (10945664671674956705844908063929966722201398516324724859818824306382870883946905009526656039389224443414805037479408461888098642883245692492457226227469042104927 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (153940278305 : Int) * (177103526302406907317768995083312821357899173250738133496799159021050328448576697733305240760637348349400512824478385664682011962890625 : Int) * (10945664671674956705844908063929966722201398516324724859818824306382870883946905009526656039389224443414805037479408461888098642883245692492457226227469042104927 : Int) = (27263366127789406903851700174825352381209746740348039817173505366390438914785555730202871430207543294083947324109924305678271330894722144775390625 : Int) * 2045082977247 * 5352186093891175517155452666599830542499909710180550371577528594627396050675717000508656593381631900821177270978075172720248052419901602625653037441 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G037082P02LogY) * q11EdgeS005G037082P02LogP6) = N3.frac (27263366127789406903851700174825352381209746740348039817173505366390438914785555730202871430207543294083947324109924305678271330894722144775390625) (10945664671674956705844908063929966722201398516324724859818824306382870883946905009526656039389224443414805037479408461888098642883245692492457226227469042104927) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2045082977247 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (2045082977247 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (4182364383825453519699009 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-153940278305 : Int) * (-153940278305 : Int) * (4182364383825453519699009 : Int) = (23697609284620853673025 : Int) * 2045082977247 * 2045082977247 := by decide +kernel
  have hBridge37 : (q11EdgeS005G037082P02LogY * q11EdgeS005G037082P02LogY) = N3.frac (23697609284620853673025) (4182364383825453519699009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G037082P02LogY ^ 2) = (q11EdgeS005G037082P02LogY * q11EdgeS005G037082P02LogY) := pow_two q11EdgeS005G037082P02LogY
  have hBridge39 : (q11EdgeS005G037082P02LogY ^ 2) = N3.frac (23697609284620853673025) (4182364383825453519699009) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (4182364383825453519699009 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (4182364383825453519699009 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 4182364383825453519699009 - (23697609284620853673025 : Int) * 1) * (4182364383825453519699009 : Int) = (4158666774540832666025984 : Int) * 1 * 4182364383825453519699009 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G037082P02LogY ^ 2)) = N3.frac (4158666774540832666025984) (4182364383825453519699009) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (10945664671674956705844908063929966722201398516324724859818824306382870883946905009526656039389224443414805037479408461888098642883245692492457226227469042104927 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (4182364383825453519699009 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (10883645664973158979052339792652465763051223694084640844871923206832990361532315617661819060037645363488093665195644422986802306935886960363181600258433956708352 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (4158666774540832666025984 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (27263366127789406903851700174825352381209746740348039817173505366390438914785555730202871430207543294083947324109924305678271330894722144775390625 : Int) * 4182364383825453519699009 * (10883645664973158979052339792652465763051223694084640844871923206832990361532315617661819060037645363488093665195644422986802306935886960363181600258433956708352 : Int) = (27263366127789406903851700174825352381209746740348039817173505366390438914785555730202871430207543294083947324109924305678271330894722144775390625 : Int) * 10945664671674956705844908063929966722201398516324724859818824306382870883946905009526656039389224443414805037479408461888098642883245692492457226227469042104927 * (4158666774540832666025984 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G037082P02LogY) * q11EdgeS005G037082P02LogP6) / ((1 : Rat) - (q11EdgeS005G037082P02LogY ^ 2))) = N3.frac (27263366127789406903851700174825352381209746740348039817173505366390438914785555730202871430207543294083947324109924305678271330894722144775390625) (10883645664973158979052339792652465763051223694084640844871923206832990361532315617661819060037645363488093665195644422986802306935886960363181600258433956708352) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (10883645664973158979052339792652465763051223694084640844871923206832990361532315617661819060037645363488093665195644422986802306935886960363181600258433956708352 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (5441822832486579489526169896326232881525611847042320422435961603416495180766157808830909530018822681744046832597822211493401153467943480181590800129216978354176 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (27263366127789406903851700174825352381209746740348039817173505366390438914785555730202871430207543294083947324109924305678271330894722144775390625 : Int) * (5441822832486579489526169896326232881525611847042320422435961603416495180766157808830909530018822681744046832597822211493401153467943480181590800129216978354176 : Int) = (27263366127789406903851700174825352381209746740348039817173505366390438914785555730202871430207543294083947324109924305678271330894722144775390625 : Int) * 1 * 10883645664973158979052339792652465763051223694084640844871923206832990361532315617661819060037645363488093665195644422986802306935886960363181600258433956708352 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G037082P02LogY) * q11EdgeS005G037082P02LogP6) / ((1 : Rat) - (q11EdgeS005G037082P02LogY ^ 2)))) = N3.frac (27263366127789406903851700174825352381209746740348039817173505366390438914785555730202871430207543294083947324109924305678271330894722144775390625) (5441822832486579489526169896326232881525611847042320422435961603416495180766157808830909530018822681744046832597822211493401153467943480181590800129216978354176) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (-1 : Rat) = N3.frac (-1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-1 : Int)
  have hBridge61 : (q11EdgeS005G037082P02LogK : Rat) = (-1 : Rat) := by simp only [q11EdgeS005G037082P02LogK, Int.cast_ofNat, Int.cast_neg, Int.cast_one]
  have hBridge62 : (q11EdgeS005G037082P02LogK : Rat) = N3.frac (-1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (-1 : Int) * 1 < (0 : Int) * 1 := by decide +kernel
  have hBridge66 : (q11EdgeS005G037082P02LogK : Rat) < (0 : Rat) := by simpa only [hBridge62, hBridge1] using N3.lt hInt63 hInt64 hInt65
  have hInt67 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((29549104671 : Int) * 1099511627776 - (945571349471 : Int) * 34359738368) * (1099511627776 : Int) = (1 : Int) * 34359738368 * 1099511627776 := by decide +kernel
  have hBridge71 : (q11EdgeS005G037082P02LogUp - q11EdgeS005G037082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (945571349471 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (945571349471 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 1099511627776 * (945571349471 : Int) = (1 : Int) * 1099511627776 * (945571349471 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G037082P02LogUp - q11EdgeS005G037082P02LogDown) / q11EdgeS005G037082P02LogDown) = N3.frac (1) (945571349471) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (6106566021047608442750550688310882448440461506837182092567377887832819760096201964739694520114543281657655746248677077691579431101953907 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (5441822832486579489526169896326232881525611847042320422435961603416495180766157808830909530018822681744046832597822211493401153467943480181590800129216978354176 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (5441822832486579489526169896326232881525611847042320422435961603416495180766157808830909530018822681744046832597822211493401153467943480181590800129216978354176 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-921065798388777442708208513120668226900408137598021278341166063717415204803992646348245798817869007930705141763951734433204405115663160 : Int) * 5441822832486579489526169896326232881525611847042320422435961603416495180766157808830909530018822681744046832597822211493401153467943480181590800129216978354176 - (27263366127789406903851700174825352381209746740348039817173505366390438914785555730202871430207543294083947324109924305678271330894722144775390625 : Int) * 6106566021047608442750550688310882448440461506837182092567377887832819760096201964739694520114543281657655746248677077691579431101953907) * (5441822832486579489526169896326232881525611847042320422435961603416495180766157808830909530018822681744046832597822211493401153467943480181590800129216978354176 : Int) = (-820801228484027396965971211500777281241852838722898213561474498383097763948123918099949407794195389761383035460250028727870456396599778916403687959996907865505 : Int) * 6106566021047608442750550688310882448440461506837182092567377887832819760096201964739694520114543281657655746248677077691579431101953907 * 5441822832486579489526169896326232881525611847042320422435961603416495180766157808830909530018822681744046832597822211493401153467943480181590800129216978354176 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G037082P02LogY * q11EdgeS005G037082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G037082P02LogY) * q11EdgeS005G037082P02LogP6) / ((1 : Rat) - (q11EdgeS005G037082P02LogY ^ 2))))) = N3.frac (-820801228484027396965971211500777281241852838722898213561474498383097763948123918099949407794195389761383035460250028727870456396599778916403687959996907865505) (5441822832486579489526169896326232881525611847042320422435961603416495180766157808830909530018822681744046832597822211493401153467943480181590800129216978354176) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (-1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G037082P02LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (5441822832486579489526169896326232881525611847042320422435961603416495180766157808830909530018822681744046832597822211493401153467943480181590800129216978354176 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (2594863334887780899775586078799358788264089511414680682390194703777549353011206535735564007768069592353843132304106813189220978483173122492595100464447488000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-820801228484027396965971211500777281241852838722898213561474498383097763948123918099949407794195389761383035460250028727870456396599778916403687959996907865505 : Int) * 500000000000000000000 + (-346573590279972654709 : Int) * 5441822832486579489526169896326232881525611847042320422435961603416495180766157808830909530018822681744046832597822211493401153467943480181590800129216978354176) * (2594863334887780899775586078799358788264089511414680682390194703777549353011206535735564007768069592353843132304106813189220978483173122492595100464447488000000000000000000000 : Int) = (-2190010729755800021987681553809824779463498230262307365709900193911135079047772046396868477788309196548967936113648134386232119321478637384159543389284087860889306521543545109 : Int) * 5441822832486579489526169896326232881525611847042320422435961603416495180766157808830909530018822681744046832597822211493401153467943480181590800129216978354176 * 500000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G037082P02LogY * q11EdgeS005G037082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G037082P02LogY) * q11EdgeS005G037082P02LogP6) / ((1 : Rat) - (q11EdgeS005G037082P02LogY ^ 2))))) + ((q11EdgeS005G037082P02LogK : Rat) * L2.hi)) = N3.frac (-2190010729755800021987681553809824779463498230262307365709900193911135079047772046396868477788309196548967936113648134386232119321478637384159543389284087860889306521543545109) (2594863334887780899775586078799358788264089511414680682390194703777549353011206535735564007768069592353843132304106813189220978483173122492595100464447488000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (6106566021047608442750550688310882448440461506837182092567377887832819760096201964739694520114543281657655746248677077691579431101953907 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (5441822832486579489526169896326232881525611847042320422435961603416495180766157808830909530018822681744046832597822211493401153467943480181590800129216978354176 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (5441822832486579489526169896326232881525611847042320422435961603416495180766157808830909530018822681744046832597822211493401153467943480181590800129216978354176 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-921065798388777442708208513120668226900408137598021278341166063717415204803992646348245798817869007930705141763951734433204405115663160 : Int) * 5441822832486579489526169896326232881525611847042320422435961603416495180766157808830909530018822681744046832597822211493401153467943480181590800129216978354176 + (27263366127789406903851700174825352381209746740348039817173505366390438914785555730202871430207543294083947324109924305678271330894722144775390625 : Int) * 6106566021047608442750550688310882448440461506837182092567377887832819760096201964739694520114543281657655746248677077691579431101953907) * (5441822832486579489526169896326232881525611847042320422435961603416495180766157808830909530018822681744046832597822211493401153467943480181590800129216978354176 : Int) = (-820801228483972870233715632686969577841503188018135794067993802303463416937391137222119836682734984018522620373661860833222236547988422373741898515707357084255 : Int) * 6106566021047608442750550688310882448440461506837182092567377887832819760096201964739694520114543281657655746248677077691579431101953907 * 5441822832486579489526169896326232881525611847042320422435961603416495180766157808830909530018822681744046832597822211493401153467943480181590800129216978354176 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G037082P02LogY * q11EdgeS005G037082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G037082P02LogY) * q11EdgeS005G037082P02LogP6) / ((1 : Rat) - (q11EdgeS005G037082P02LogY ^ 2))))) = N3.frac (-820801228483972870233715632686969577841503188018135794067993802303463416937391137222119836682734984018522620373661860833222236547988422373741898515707357084255) (5441822832486579489526169896326232881525611847042320422435961603416495180766157808830909530018822681744046832597822211493401153467943480181590800129216978354176) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (5441822832486579489526169896326232881525611847042320422435961603416495180766157808830909530018822681744046832597822211493401153467943480181590800129216978354176 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (945571349471 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (5441822832486579489526169896326232881525611847042320422435961603416495180766157808830909530018822681744046832597822211493401153467943480181590800129216978354176 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-820801228483972870233715632686969577841503188018135794067993802303463416937391137222119836682734984018522620373661860833222236547988422373741898515707357084255 : Int) * 945571349471 + (1 : Int) * 5441822832486579489526169896326232881525611847042320422435961603416495180766157808830909530018822681744046832597822211493401153467943480181590800129216978354176) * (5441822832486579489526169896326232881525611847042320422435961603416495180766157808830909530018822681744046832597822211493401153467943480181590800129216978354176 : Int) = (-820801228478217807080066774884957687703767391809433142447419613872606552161042132308366071397643963266009367238587963193396416885663353245073919045679048866399 : Int) * 5441822832486579489526169896326232881525611847042320422435961603416495180766157808830909530018822681744046832597822211493401153467943480181590800129216978354176 * 945571349471 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G037082P02LogY * q11EdgeS005G037082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G037082P02LogY) * q11EdgeS005G037082P02LogP6) / ((1 : Rat) - (q11EdgeS005G037082P02LogY ^ 2))))) + ((q11EdgeS005G037082P02LogUp - q11EdgeS005G037082P02LogDown) / q11EdgeS005G037082P02LogDown)) = N3.frac (-820801228478217807080066774884957687703767391809433142447419613872606552161042132308366071397643963266009367238587963193396416885663353245073919045679048866399) (5441822832486579489526169896326232881525611847042320422435961603416495180766157808830909530018822681744046832597822211493401153467943480181590800129216978354176) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (-1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G037082P02LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (5441822832486579489526169896326232881525611847042320422435961603416495180766157808830909530018822681744046832597822211493401153467943480181590800129216978354176 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (2594863334887780899775586078799358788264089511414680682390194703777549353011206535735564007768069592353843132304106813189220978483173122492595100464447488000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-820801228478217807080066774884957687703767391809433142447419613872606552161042132308366071397643963266009367238587963193396416885663353245073919045679048866399 : Int) * 1000000000000000000000 + (-693147180559945309417 : Int) * 5441822832486579489526169896326232881525611847042320422435961603416495180766157808830909530018822681744046832597822211493401153467943480181590800129216978354176) * (2594863334887780899775586078799358788264089511414680682390194703777549353011206535735564007768069592353843132304106813189220978483173122492595100464447488000000000000000000000 : Int) = (-2190010729753029793653566401713884107052718459978707844075044686843677149336660144448416562248893081596782983496155035070484817102309856159516231856411982033897466731137691371 : Int) * 5441822832486579489526169896326232881525611847042320422435961603416495180766157808830909530018822681744046832597822211493401153467943480181590800129216978354176 * 1000000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G037082P02LogY * q11EdgeS005G037082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G037082P02LogY) * q11EdgeS005G037082P02LogP6) / ((1 : Rat) - (q11EdgeS005G037082P02LogY ^ 2))))) + ((q11EdgeS005G037082P02LogUp - q11EdgeS005G037082P02LogDown) / q11EdgeS005G037082P02LogDown)) + ((q11EdgeS005G037082P02LogK : Rat) * L2.lo)) = N3.frac (-2190010729753029793653566401713884107052718459978707844075044686843677149336660144448416562248893081596782983496155035070484817102309856159516231856411982033897466731137691371) (2594863334887780899775586078799358788264089511414680682390194703777549353011206535735564007768069592353843132304106813189220978483173122492595100464447488000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (2594863334887780899775586078799358788264089511414680682390194703777549353011206535735564007768069592353843132304106813189220978483173122492595100464447488000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (-927964964454 : Int) * 2594863334887780899775586078799358788264089511414680682390194703777549353011206535735564007768069592353843132304106813189220978483173122492595100464447488000000000000000000000 ≤ (-2190010729755800021987681553809824779463498230262307365709900193911135079047772046396868477788309196548967936113648134386232119321478637384159543389284087860889306521543545109 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (-2190010729755800021987681553809824779463498230262307365709900193911135079047772046396868477788309196548967936113648134386232119321478637384159543389284087860889306521543545109 : Int) * 1099511627776 < ((-927964964454 : Int)+1) * 2594863334887780899775586078799358788264089511414680682390194703777549353011206535735564007768069592353843132304106813189220978483173122492595100464447488000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G037082P02LogY * q11EdgeS005G037082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G037082P02LogY) * q11EdgeS005G037082P02LogP6) / ((1 : Rat) - (q11EdgeS005G037082P02LogY ^ 2))))) + ((q11EdgeS005G037082P02LogK : Rat) * L2.hi))) = N3.frac (-927964964454) 1099511627776 := root129_rdn_cert (-927964964454 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (2594863334887780899775586078799358788264089511414680682390194703777549353011206535735564007768069592353843132304106813189220978483173122492595100464447488000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((-927964964452 : Int)-1) * 2594863334887780899775586078799358788264089511414680682390194703777549353011206535735564007768069592353843132304106813189220978483173122492595100464447488000000000000000000000 < (-2190010729753029793653566401713884107052718459978707844075044686843677149336660144448416562248893081596782983496155035070484817102309856159516231856411982033897466731137691371 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (-2190010729753029793653566401713884107052718459978707844075044686843677149336660144448416562248893081596782983496155035070484817102309856159516231856411982033897466731137691371 : Int) * 1099511627776 ≤ (-927964964452 : Int) * 2594863334887780899775586078799358788264089511414680682390194703777549353011206535735564007768069592353843132304106813189220978483173122492595100464447488000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G037082P02LogY * q11EdgeS005G037082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G037082P02LogY) * q11EdgeS005G037082P02LogP6) / ((1 : Rat) - (q11EdgeS005G037082P02LogY ^ 2))))) + ((q11EdgeS005G037082P02LogUp - q11EdgeS005G037082P02LogDown) / q11EdgeS005G037082P02LogDown)) + ((q11EdgeS005G037082P02LogK : Rat) * L2.lo))) = N3.frac (-927964964452) 1099511627776 := root129_rup_cert (-927964964452 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G037082P02LogPositive.lo = N3.frac (-463982482227) (549755813888) := by simp only [q11EdgeS005G037082P02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G037082P02LogPositive.hi = N3.frac (-231991241113) (274877906944) := by simp only [q11EdgeS005G037082P02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (-927964964454 : Int) * 549755813888 = (-463982482227 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G037082P02LogY * q11EdgeS005G037082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G037082P02LogY) * q11EdgeS005G037082P02LogP6) / ((1 : Rat) - (q11EdgeS005G037082P02LogY ^ 2))))) + ((q11EdgeS005G037082P02LogK : Rat) * L2.hi))) = q11EdgeS005G037082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (-927964964452 : Int) * 274877906944 = (-231991241113 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G037082P02LogY * q11EdgeS005G037082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G037082P02LogY) * q11EdgeS005G037082P02LogP6) / ((1 : Rat) - (q11EdgeS005G037082P02LogY ^ 2))))) + ((q11EdgeS005G037082P02LogUp - q11EdgeS005G037082P02LogDown) / q11EdgeS005G037082P02LogDown)) + ((q11EdgeS005G037082P02LogK : Rat) * L2.lo))) = q11EdgeS005G037082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge66), abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G037082P02LogValue : QI := ⟨((-463982482227 : Rat) / 549755813888), ((-231991241113 : Rat) / 274877906944)⟩
theorem q11EdgeS005G037082P02LogValue_exact : logI q11EdgeS005G037082P02LogArgument = q11EdgeS005G037082P02LogValue := by
  refine q11LogI082_exact q11EdgeS005G037082P02LogArgument q11EdgeS005G037082P02LogK q11EdgeS005G037082P02LogPositive q11EdgeS005G037082P02LogValue q11EdgeS005G037082P02LogK_exact q11EdgeS005G037082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G037082P02LogArgument = N3.frac (296985387976872868836391645740075125908201) (690670011401458990954349657763480025000000) := by simp only [q11EdgeS005G037082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (690670011401458990954349657763480025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 690670011401458990954349657763480025000000 < (296985387976872868836391645740075125908201 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G037082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G037082P02LogPositive.lo = N3.frac (-463982482227) (549755813888) := by simp only [q11EdgeS005G037082P02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G037082P02LogPositive.hi = N3.frac (-231991241113) (274877906944) := by simp only [q11EdgeS005G037082P02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G037082P02LogValue.lo = N3.frac (-463982482227) (549755813888) := by simp only [q11EdgeS005G037082P02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G037082P02LogValue.hi = N3.frac (-231991241113) (274877906944) := by simp only [q11EdgeS005G037082P02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (-463982482227 : Int) * 549755813888 = (-463982482227 : Int) * 549755813888 := by decide +kernel
  have hBridge16 : q11EdgeS005G037082P02LogPositive.lo = q11EdgeS005G037082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (-231991241113 : Int) * 274877906944 = (-231991241113 : Int) * 274877906944 := by decide +kernel
  have hBridge20 : q11EdgeS005G037082P02LogPositive.hi = q11EdgeS005G037082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G037082P02AtanMagnitude : Rat := ((532369470256447392851 : Rat) / 116482338213750000000)
def q11EdgeS005G037082P02AtanReduced : Rat := ((116482338213750000000 : Rat) / 532369470256447392851)
def q11EdgeS005G037082P02AtanRatio : Rat := ((-66440117401447392851 : Rat) / 2245960219239539571404)
def q11EdgeS005G037082P02AtanDown : Rat := ((-16262906397 : Rat) / 549755813888)
def q11EdgeS005G037082P02AtanUp : Rat := ((-32525812793 : Rat) / 1099511627776)
def q11EdgeS005G037082P02AtanIndex : Nat := 1
theorem q11EdgeS005G037082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G037082P02AtanArgument = q11EdgeS005G037082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS005G037082P02AtanArgument = N3.frac (-532369470256447392851) (116482338213750000000) := by simp only [q11EdgeS005G037082P02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (116482338213750000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-532369470256447392851 : Int) * 1 < (0 : Int) * 116482338213750000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G037082P02AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G037082P02AtanArgument) = N3.frac (532369470256447392851) (116482338213750000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-532369470256447392851) (116482338213750000000))
  have hBridge8 : q11EdgeS005G037082P02AtanMagnitude = N3.frac (532369470256447392851) (116482338213750000000) := by simp only [q11EdgeS005G037082P02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (116482338213750000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (116482338213750000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (532369470256447392851 : Int) * 116482338213750000000 = (532369470256447392851 : Int) * 116482338213750000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G037082P02AtanArgument) = q11EdgeS005G037082P02AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G037082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS005G037082P02AtanMagnitude = q11EdgeS005G037082P02AtanReduced := by
  have hBridge1 : q11EdgeS005G037082P02AtanMagnitude = N3.frac (532369470256447392851) (116482338213750000000) := by simp only [q11EdgeS005G037082P02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (116482338213750000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 116482338213750000000 < (532369470256447392851 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G037082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (116482338213750000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (532369470256447392851 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (532369470256447392851 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 116482338213750000000 * (532369470256447392851 : Int) = (116482338213750000000 : Int) * 1 * (532369470256447392851 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G037082P02AtanMagnitude) = N3.frac (116482338213750000000) (532369470256447392851) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G037082P02AtanReduced = N3.frac (116482338213750000000) (532369470256447392851) := by simp only [q11EdgeS005G037082P02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (532369470256447392851 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (532369470256447392851 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (116482338213750000000 : Int) * 532369470256447392851 = (116482338213750000000 : Int) * 532369470256447392851 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G037082P02AtanMagnitude) = q11EdgeS005G037082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G037082P02AtanIndex_exact : atIdx q11EdgeS005G037082P02AtanReduced = q11EdgeS005G037082P02AtanIndex := by
  have hBridge1 : q11EdgeS005G037082P02AtanReduced = N3.frac (116482338213750000000) (532369470256447392851) := by simp only [q11EdgeS005G037082P02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (532369470256447392851 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 532369470256447392851 ≤ (116482338213750000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G037082P02AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (532369470256447392851 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (116482338213750000000 : Int) * 8 < (3 : Int) * 532369470256447392851 := by decide +kernel
  have hBridge25 : q11EdgeS005G037082P02AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G037082P02AtanIndex]
theorem q11EdgeS005G037082P02AtanRatio_exact : (q11EdgeS005G037082P02AtanReduced - (q11EdgeS005G037082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS005G037082P02AtanReduced * ((q11EdgeS005G037082P02AtanIndex : Rat) / 4)) = q11EdgeS005G037082P02AtanRatio := by
  have hBridge1 : q11EdgeS005G037082P02AtanReduced = N3.frac (116482338213750000000) (532369470256447392851) := by simp only [q11EdgeS005G037082P02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G037082P02AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G037082P02AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G037082P02AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G037082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (532369470256447392851 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2129477881025789571404 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((116482338213750000000 : Int) * 4 - (1 : Int) * 532369470256447392851) * (2129477881025789571404 : Int) = (-66440117401447392851 : Int) * 532369470256447392851 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G037082P02AtanReduced - ((q11EdgeS005G037082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (-66440117401447392851) (2129477881025789571404) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (532369470256447392851 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (532369470256447392851 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (116482338213750000000 : Int) * (1 : Int) * (532369470256447392851 : Int) = (29120584553437500000 : Int) * 532369470256447392851 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G037082P02AtanReduced * ((q11EdgeS005G037082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (29120584553437500000) (532369470256447392851) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (532369470256447392851 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (532369470256447392851 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 532369470256447392851 + (29120584553437500000 : Int) * 1) * (532369470256447392851 : Int) = (561490054809884892851 : Int) * 1 * 532369470256447392851 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G037082P02AtanReduced * ((q11EdgeS005G037082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (561490054809884892851) (532369470256447392851) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2129477881025789571404 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (532369470256447392851 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2245960219239539571404 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (561490054809884892851 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-66440117401447392851 : Int) * 532369470256447392851 * (2245960219239539571404 : Int) = (-66440117401447392851 : Int) * 2129477881025789571404 * (561490054809884892851 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G037082P02AtanReduced - ((q11EdgeS005G037082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G037082P02AtanReduced * ((q11EdgeS005G037082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-66440117401447392851) (2245960219239539571404) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G037082P02AtanRatio = N3.frac (-66440117401447392851) (2245960219239539571404) := by simp only [q11EdgeS005G037082P02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (2245960219239539571404 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (2245960219239539571404 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-66440117401447392851 : Int) * 2245960219239539571404 = (-66440117401447392851 : Int) * 2245960219239539571404 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G037082P02AtanReduced - ((q11EdgeS005G037082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G037082P02AtanReduced * ((q11EdgeS005G037082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G037082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G037082P02AtanDown_exact : rdn q11EdgeS005G037082P02AtanRatio = q11EdgeS005G037082P02AtanDown := by
  have hBridge1 : q11EdgeS005G037082P02AtanRatio = N3.frac (-66440117401447392851) (2245960219239539571404) := by simp only [q11EdgeS005G037082P02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (2245960219239539571404 : Nat) := by decide +kernel
  have hInt3 : (-32525812794 : Int) * 2245960219239539571404 ≤ (-66440117401447392851 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-66440117401447392851 : Int) * 1099511627776 < ((-32525812794 : Int)+1) * 2245960219239539571404 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G037082P02AtanRatio) = N3.frac (-32525812794) 1099511627776 := root129_rdn_cert (-32525812794 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G037082P02AtanDown = N3.frac (-16262906397) (549755813888) := by simp only [q11EdgeS005G037082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-32525812794 : Int) * 549755813888 = (-16262906397 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G037082P02AtanRatio) = q11EdgeS005G037082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G037082P02AtanUp_exact : rup q11EdgeS005G037082P02AtanRatio = q11EdgeS005G037082P02AtanUp := by
  have hBridge1 : q11EdgeS005G037082P02AtanRatio = N3.frac (-66440117401447392851) (2245960219239539571404) := by simp only [q11EdgeS005G037082P02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (2245960219239539571404 : Nat) := by decide +kernel
  have hInt3 : ((-32525812793 : Int)-1) * 2245960219239539571404 < (-66440117401447392851 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-66440117401447392851 : Int) * 1099511627776 ≤ (-32525812793 : Int) * 2245960219239539571404 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G037082P02AtanRatio) = N3.frac (-32525812793) 1099511627776 := root129_rup_cert (-32525812793 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G037082P02AtanUp = N3.frac (-32525812793) (1099511627776) := by simp only [q11EdgeS005G037082P02AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-32525812793 : Int) * 1099511627776 = (-32525812793 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G037082P02AtanRatio) = q11EdgeS005G037082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G037082P02AtanH0 : Rat := ((970582380502327028316822014394521633150977677830205631300249457122698951343163784822432589646552334508283851173586131493 : Rat) / (385 * 2 ^ 390))
def q11EdgeS005G037082P02AtanH1 : Rat := ((3210638647795607952590462212900837717028725139034853691198818021107903686085827071852808000880649 : Rat) / (1155 * 2 ^ 312))
def q11EdgeS005G037082P02AtanH2 : Rat := ((2124410043656329581721424717447983874715733481342055282462867111129366293 : Rat) / (385 * 2 ^ 234))
def q11EdgeS005G037082P02AtanH3 : Rat := ((1004098978550519487947929423379242678058532840375 : Rat) / (77 * 2 ^ 156))
def q11EdgeS005G037082P02AtanH4 : Rat := ((3322165664819931978747503 : Rat) / (99 * 2 ^ 78))
def q11EdgeS005G037082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G037082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G037082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G037082P02AtanP1 : Rat := ((264482124477583521609 : Rat) / (1 * 2 ^ 78))
def q11EdgeS005G037082P02AtanP2 : Rat := ((69950794168175984593182455144454169948881 : Rat) / (1 * 2 ^ 156))
def q11EdgeS005G037082P02AtanP3 : Rat := ((18500734650493344229179958174212969829298119593535567488869529 : Rat) / (1 * 2 ^ 234))
def q11EdgeS005G037082P02AtanP4 : Rat := ((4893113604758523336332921242334250291844640162342967099203919381330194570153152161 : Rat) / (1 * 2 ^ 312))
def q11EdgeS005G037082P02AtanP5 : Rat := ((1294141081496701186090381496321765702091124858008172016302723002790806883798375578495382375522408547049 : Rat) / (1 * 2 ^ 390))
def q11EdgeS005G037082P02AtanP6 : Rat := ((342277182607965083850577775086890421895051688196871529340769683608271143789700247445254909961779546566297407069302384681841 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS005G037082P02AtanH6_exact : hsum (-q11EdgeS005G037082P02AtanDown ^ 2) 6 0 = q11EdgeS005G037082P02AtanH6 := by
  have hBridge1 : q11EdgeS005G037082P02AtanDown = N3.frac (-16262906397) (549755813888) := by simp only [q11EdgeS005G037082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-16262906397 : Int) * (-16262906397 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (264482124477583521609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G037082P02AtanDown * q11EdgeS005G037082P02AtanDown) = N3.frac (264482124477583521609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082P02AtanDown ^ 2) = (q11EdgeS005G037082P02AtanDown * q11EdgeS005G037082P02AtanDown) := pow_two q11EdgeS005G037082P02AtanDown
  have hBridge8 : (q11EdgeS005G037082P02AtanDown ^ 2) = N3.frac (264482124477583521609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G037082P02AtanDown ^ 2)) = N3.frac (-264482124477583521609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (264482124477583521609) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G037082P02AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G037082P02AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G037082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G037082P02AtanH5_exact : hsum (-q11EdgeS005G037082P02AtanDown ^ 2) 5 1 = q11EdgeS005G037082P02AtanH5 := by
  have hBridge1 : q11EdgeS005G037082P02AtanDown = N3.frac (-16262906397) (549755813888) := by simp only [q11EdgeS005G037082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-16262906397 : Int) * (-16262906397 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (264482124477583521609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G037082P02AtanDown * q11EdgeS005G037082P02AtanDown) = N3.frac (264482124477583521609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082P02AtanDown ^ 2) = (q11EdgeS005G037082P02AtanDown * q11EdgeS005G037082P02AtanDown) := pow_two q11EdgeS005G037082P02AtanDown
  have hBridge8 : (q11EdgeS005G037082P02AtanDown ^ 2) = N3.frac (264482124477583521609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G037082P02AtanDown ^ 2)) = N3.frac (-264482124477583521609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (264482124477583521609) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G037082P02AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G037082P02AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G037082P02AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G037082P02AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-264482124477583521609 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G037082P02AtanDown ^ 2)) * q11EdgeS005G037082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G037082P02AtanDown ^ 2)) * q11EdgeS005G037082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G037082P02AtanDown ^ 2)) * q11EdgeS005G037082P02AtanH6)) = q11EdgeS005G037082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G037082P02AtanDown ^ 2) 5 0 q11EdgeS005G037082P02AtanH6 q11EdgeS005G037082P02AtanH5 q11EdgeS005G037082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_2f17994503793585 : q11EdgeS005G037082P02AtanH4 = N3.frac (3322165664819931978747503) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G037082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082P02AtanH4_exact : hsum (-q11EdgeS005G037082P02AtanDown ^ 2) 4 2 = q11EdgeS005G037082P02AtanH4 := by
  have hBridge1 : q11EdgeS005G037082P02AtanDown = N3.frac (-16262906397) (549755813888) := by simp only [q11EdgeS005G037082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-16262906397 : Int) * (-16262906397 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (264482124477583521609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G037082P02AtanDown * q11EdgeS005G037082P02AtanDown) = N3.frac (264482124477583521609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082P02AtanDown ^ 2) = (q11EdgeS005G037082P02AtanDown * q11EdgeS005G037082P02AtanDown) := pow_two q11EdgeS005G037082P02AtanDown
  have hBridge8 : (q11EdgeS005G037082P02AtanDown ^ 2) = N3.frac (264482124477583521609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G037082P02AtanDown ^ 2)) = N3.frac (-264482124477583521609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (264482124477583521609) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G037082P02AtanH4 = N3.frac (3322165664819931978747503) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_2f17994503793585
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G037082P02AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G037082P02AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-264482124477583521609 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-264482124477583521609 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G037082P02AtanDown ^ 2)) * q11EdgeS005G037082P02AtanH5) = N3.frac (-264482124477583521609) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-264482124477583521609 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3322165664819931978747503 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G037082P02AtanDown ^ 2)) * q11EdgeS005G037082P02AtanH5)) = N3.frac (3322165664819931978747503) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3322165664819931978747503 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3322165664819931978747503 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G037082P02AtanDown ^ 2)) * q11EdgeS005G037082P02AtanH5)) = q11EdgeS005G037082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G037082P02AtanDown ^ 2) 4 1 q11EdgeS005G037082P02AtanH5 q11EdgeS005G037082P02AtanH4 q11EdgeS005G037082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_e3fadcd98137fc36 : q11EdgeS005G037082P02AtanH3 = N3.frac (1004098978550519487947929423379242678058532840375) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G037082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082P02AtanH3_exact : hsum (-q11EdgeS005G037082P02AtanDown ^ 2) 3 3 = q11EdgeS005G037082P02AtanH3 := by
  have hBridge1 : q11EdgeS005G037082P02AtanDown = N3.frac (-16262906397) (549755813888) := by simp only [q11EdgeS005G037082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-16262906397 : Int) * (-16262906397 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (264482124477583521609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G037082P02AtanDown * q11EdgeS005G037082P02AtanDown) = N3.frac (264482124477583521609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082P02AtanDown ^ 2) = (q11EdgeS005G037082P02AtanDown * q11EdgeS005G037082P02AtanDown) := pow_two q11EdgeS005G037082P02AtanDown
  have hBridge8 : (q11EdgeS005G037082P02AtanDown ^ 2) = N3.frac (264482124477583521609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G037082P02AtanDown ^ 2)) = N3.frac (-264482124477583521609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (264482124477583521609) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G037082P02AtanH3 = N3.frac (1004098978550519487947929423379242678058532840375) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_e3fadcd98137fc36
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G037082P02AtanH4 = N3.frac (3322165664819931978747503) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_2f17994503793585
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-264482124477583521609 : Int) * (3322165664819931978747503 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-97628159210895473871985587600271136417254703 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G037082P02AtanDown ^ 2)) * q11EdgeS005G037082P02AtanH4) = N3.frac (-97628159210895473871985587600271136417254703) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-97628159210895473871985587600271136417254703 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (1004098978550519487947929423379242678058532840375 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G037082P02AtanDown ^ 2)) * q11EdgeS005G037082P02AtanH4)) = N3.frac (1004098978550519487947929423379242678058532840375) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (1004098978550519487947929423379242678058532840375 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (1004098978550519487947929423379242678058532840375 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G037082P02AtanDown ^ 2)) * q11EdgeS005G037082P02AtanH4)) = q11EdgeS005G037082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G037082P02AtanDown ^ 2) 3 2 q11EdgeS005G037082P02AtanH4 q11EdgeS005G037082P02AtanH3 q11EdgeS005G037082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_b601abc0625dbba4 : q11EdgeS005G037082P02AtanH2 = N3.frac (2124410043656329581721424717447983874715733481342055282462867111129366293) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G037082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082P02AtanH2_exact : hsum (-q11EdgeS005G037082P02AtanDown ^ 2) 2 4 = q11EdgeS005G037082P02AtanH2 := by
  have hBridge1 : q11EdgeS005G037082P02AtanDown = N3.frac (-16262906397) (549755813888) := by simp only [q11EdgeS005G037082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-16262906397 : Int) * (-16262906397 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (264482124477583521609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G037082P02AtanDown * q11EdgeS005G037082P02AtanDown) = N3.frac (264482124477583521609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082P02AtanDown ^ 2) = (q11EdgeS005G037082P02AtanDown * q11EdgeS005G037082P02AtanDown) := pow_two q11EdgeS005G037082P02AtanDown
  have hBridge8 : (q11EdgeS005G037082P02AtanDown ^ 2) = N3.frac (264482124477583521609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G037082P02AtanDown ^ 2)) = N3.frac (-264482124477583521609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (264482124477583521609) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G037082P02AtanH2 = N3.frac (2124410043656329581721424717447983874715733481342055282462867111129366293) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_b601abc0625dbba4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G037082P02AtanH3 = N3.frac (1004098978550519487947929423379242678058532840375) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_e3fadcd98137fc36
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-264482124477583521609 : Int) * (1004098978550519487947929423379242678058532840375 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-265566231032812961696017626667992927841616417284755305438069960163375 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G037082P02AtanDown ^ 2)) * q11EdgeS005G037082P02AtanH3) = N3.frac (-265566231032812961696017626667992927841616417284755305438069960163375) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-265566231032812961696017626667992927841616417284755305438069960163375 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2124410043656329581721424717447983874715733481342055282462867111129366293 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G037082P02AtanDown ^ 2)) * q11EdgeS005G037082P02AtanH3)) = N3.frac (2124410043656329581721424717447983874715733481342055282462867111129366293) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2124410043656329581721424717447983874715733481342055282462867111129366293 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2124410043656329581721424717447983874715733481342055282462867111129366293 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G037082P02AtanDown ^ 2)) * q11EdgeS005G037082P02AtanH3)) = q11EdgeS005G037082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G037082P02AtanDown ^ 2) 2 3 q11EdgeS005G037082P02AtanH3 q11EdgeS005G037082P02AtanH2 q11EdgeS005G037082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_4093bb640683e43f : q11EdgeS005G037082P02AtanH1 = N3.frac (3210638647795607952590462212900837717028725139034853691198818021107903686085827071852808000880649) (((1155 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G037082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082P02AtanH1_exact : hsum (-q11EdgeS005G037082P02AtanDown ^ 2) 1 5 = q11EdgeS005G037082P02AtanH1 := by
  have hBridge1 : q11EdgeS005G037082P02AtanDown = N3.frac (-16262906397) (549755813888) := by simp only [q11EdgeS005G037082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-16262906397 : Int) * (-16262906397 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (264482124477583521609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G037082P02AtanDown * q11EdgeS005G037082P02AtanDown) = N3.frac (264482124477583521609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082P02AtanDown ^ 2) = (q11EdgeS005G037082P02AtanDown * q11EdgeS005G037082P02AtanDown) := pow_two q11EdgeS005G037082P02AtanDown
  have hBridge8 : (q11EdgeS005G037082P02AtanDown ^ 2) = N3.frac (264482124477583521609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G037082P02AtanDown ^ 2)) = N3.frac (-264482124477583521609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (264482124477583521609) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G037082P02AtanH1 = N3.frac (3210638647795607952590462212900837717028725139034853691198818021107903686085827071852808000880649) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_4093bb640683e43f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G037082P02AtanH2 = N3.frac (2124410043656329581721424717447983874715733481342055282462867111129366293) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_b601abc0625dbba4
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-264482124477583521609 : Int) * (2124410043656329581721424717447983874715733481342055282462867111129366293 : Int) * (((385 * 2 ^ 312 : Nat) : Int) : Int) = (-561868481607742003808633297738422607666153013527046201450007301993816129654793443387441725437 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G037082P02AtanDown ^ 2)) * q11EdgeS005G037082P02AtanH2) = N3.frac (-561868481607742003808633297738422607666153013527046201450007301993816129654793443387441725437) (((385 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 312 : Nat) : Int) + (-561868481607742003808633297738422607666153013527046201450007301993816129654793443387441725437 : Int) * 3) * (((1155 * 2 ^ 312 : Nat) : Int) : Int) = (3210638647795607952590462212900837717028725139034853691198818021107903686085827071852808000880649 : Int) * 3 * ((385 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G037082P02AtanDown ^ 2)) * q11EdgeS005G037082P02AtanH2)) = N3.frac (3210638647795607952590462212900837717028725139034853691198818021107903686085827071852808000880649) (((1155 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (3210638647795607952590462212900837717028725139034853691198818021107903686085827071852808000880649 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) = (3210638647795607952590462212900837717028725139034853691198818021107903686085827071852808000880649 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G037082P02AtanDown ^ 2)) * q11EdgeS005G037082P02AtanH2)) = q11EdgeS005G037082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G037082P02AtanDown ^ 2) 1 4 q11EdgeS005G037082P02AtanH2 q11EdgeS005G037082P02AtanH1 q11EdgeS005G037082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_237e4f4e4c877825 : q11EdgeS005G037082P02AtanH0 = N3.frac (970582380502327028316822014394521633150977677830205631300249457122698951343163784822432589646552334508283851173586131493) (((385 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G037082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082P02AtanH0_exact : hsum (-q11EdgeS005G037082P02AtanDown ^ 2) 0 6 = q11EdgeS005G037082P02AtanH0 := by
  have hBridge1 : q11EdgeS005G037082P02AtanDown = N3.frac (-16262906397) (549755813888) := by simp only [q11EdgeS005G037082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-16262906397 : Int) * (-16262906397 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (264482124477583521609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G037082P02AtanDown * q11EdgeS005G037082P02AtanDown) = N3.frac (264482124477583521609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082P02AtanDown ^ 2) = (q11EdgeS005G037082P02AtanDown * q11EdgeS005G037082P02AtanDown) := pow_two q11EdgeS005G037082P02AtanDown
  have hBridge8 : (q11EdgeS005G037082P02AtanDown ^ 2) = N3.frac (264482124477583521609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G037082P02AtanDown ^ 2)) = N3.frac (-264482124477583521609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (264482124477583521609) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G037082P02AtanH0 = N3.frac (970582380502327028316822014394521633150977677830205631300249457122698951343163784822432589646552334508283851173586131493) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_237e4f4e4c877825
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G037082P02AtanH1 = N3.frac (3210638647795607952590462212900837717028725139034853691198818021107903686085827071852808000880649) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_4093bb640683e43f
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-264482124477583521609 : Int) * (3210638647795607952590462212900837717028725139034853691198818021107903686085827071852808000880649 : Int) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (-283052176832939473733533673017011006187097794062974597996492357915633106527484642814930873811986881191462507573814747 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G037082P02AtanDown ^ 2)) * q11EdgeS005G037082P02AtanH1) = N3.frac (-283052176832939473733533673017011006187097794062974597996492357915633106527484642814930873811986881191462507573814747) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 390 : Nat) : Int) + (-283052176832939473733533673017011006187097794062974597996492357915633106527484642814930873811986881191462507573814747 : Int) * 1) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (970582380502327028316822014394521633150977677830205631300249457122698951343163784822432589646552334508283851173586131493 : Int) * 1 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G037082P02AtanDown ^ 2)) * q11EdgeS005G037082P02AtanH1)) = N3.frac (970582380502327028316822014394521633150977677830205631300249457122698951343163784822432589646552334508283851173586131493) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (970582380502327028316822014394521633150977677830205631300249457122698951343163784822432589646552334508283851173586131493 : Int) * ((385 * 2 ^ 390 : Nat) : Int) = (970582380502327028316822014394521633150977677830205631300249457122698951343163784822432589646552334508283851173586131493 : Int) * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G037082P02AtanDown ^ 2)) * q11EdgeS005G037082P02AtanH1)) = q11EdgeS005G037082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G037082P02AtanDown ^ 2) 0 5 q11EdgeS005G037082P02AtanH1 q11EdgeS005G037082P02AtanH0 q11EdgeS005G037082P02AtanH1_exact hBridge33
theorem q11EdgeS005G037082P02AtanP0_exact : (q11EdgeS005G037082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G037082P02AtanP0 := by
  have hBridge1 : q11EdgeS005G037082P02AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G037082P02AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G037082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_d536047aebb39655 : q11EdgeS005G037082P02AtanP1 = N3.frac (264482124477583521609) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G037082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082P02AtanP1_exact : (q11EdgeS005G037082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G037082P02AtanP1 := by
  have hBridge1 : q11EdgeS005G037082P02AtanP1 = N3.frac (264482124477583521609) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_d536047aebb39655
  have hBridge2 : q11EdgeS005G037082P02AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G037082P02AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G037082P02AtanDown = N3.frac (-16262906397) (549755813888) := by simp only [q11EdgeS005G037082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-16262906397 : Int) * (-16262906397 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (264482124477583521609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G037082P02AtanDown * q11EdgeS005G037082P02AtanDown) = N3.frac (264482124477583521609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G037082P02AtanDown ^ 2) = (q11EdgeS005G037082P02AtanDown * q11EdgeS005G037082P02AtanDown) := pow_two q11EdgeS005G037082P02AtanDown
  have hBridge10 : (q11EdgeS005G037082P02AtanDown ^ 2) = N3.frac (264482124477583521609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (264482124477583521609 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (264482124477583521609 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G037082P02AtanP0 * (q11EdgeS005G037082P02AtanDown ^ 2)) = N3.frac (264482124477583521609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (264482124477583521609 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (264482124477583521609 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G037082P02AtanP0 * (q11EdgeS005G037082P02AtanDown ^ 2)) = q11EdgeS005G037082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G037082P02AtanDown ^ 2) 0 q11EdgeS005G037082P02AtanP0 q11EdgeS005G037082P02AtanP1 q11EdgeS005G037082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_8801253e6cad0231 : q11EdgeS005G037082P02AtanP2 = N3.frac (69950794168175984593182455144454169948881) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G037082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082P02AtanP2_exact : (q11EdgeS005G037082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G037082P02AtanP2 := by
  have hBridge1 : q11EdgeS005G037082P02AtanP2 = N3.frac (69950794168175984593182455144454169948881) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_8801253e6cad0231
  have hBridge2 : q11EdgeS005G037082P02AtanP1 = N3.frac (264482124477583521609) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_d536047aebb39655
  have hBridge3 : q11EdgeS005G037082P02AtanDown = N3.frac (-16262906397) (549755813888) := by simp only [q11EdgeS005G037082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-16262906397 : Int) * (-16262906397 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (264482124477583521609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G037082P02AtanDown * q11EdgeS005G037082P02AtanDown) = N3.frac (264482124477583521609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G037082P02AtanDown ^ 2) = (q11EdgeS005G037082P02AtanDown * q11EdgeS005G037082P02AtanDown) := pow_two q11EdgeS005G037082P02AtanDown
  have hBridge10 : (q11EdgeS005G037082P02AtanDown ^ 2) = N3.frac (264482124477583521609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (264482124477583521609 : Int) * (264482124477583521609 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (69950794168175984593182455144454169948881 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G037082P02AtanP1 * (q11EdgeS005G037082P02AtanDown ^ 2)) = N3.frac (69950794168175984593182455144454169948881) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (69950794168175984593182455144454169948881 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (69950794168175984593182455144454169948881 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G037082P02AtanP1 * (q11EdgeS005G037082P02AtanDown ^ 2)) = q11EdgeS005G037082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G037082P02AtanDown ^ 2) 1 q11EdgeS005G037082P02AtanP1 q11EdgeS005G037082P02AtanP2 q11EdgeS005G037082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_d208ec216a9d1c5f : q11EdgeS005G037082P02AtanP3 = N3.frac (18500734650493344229179958174212969829298119593535567488869529) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G037082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082P02AtanP3_exact : (q11EdgeS005G037082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G037082P02AtanP3 := by
  have hBridge1 : q11EdgeS005G037082P02AtanP3 = N3.frac (18500734650493344229179958174212969829298119593535567488869529) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_d208ec216a9d1c5f
  have hBridge2 : q11EdgeS005G037082P02AtanP2 = N3.frac (69950794168175984593182455144454169948881) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_8801253e6cad0231
  have hBridge3 : q11EdgeS005G037082P02AtanDown = N3.frac (-16262906397) (549755813888) := by simp only [q11EdgeS005G037082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-16262906397 : Int) * (-16262906397 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (264482124477583521609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G037082P02AtanDown * q11EdgeS005G037082P02AtanDown) = N3.frac (264482124477583521609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G037082P02AtanDown ^ 2) = (q11EdgeS005G037082P02AtanDown * q11EdgeS005G037082P02AtanDown) := pow_two q11EdgeS005G037082P02AtanDown
  have hBridge10 : (q11EdgeS005G037082P02AtanDown ^ 2) = N3.frac (264482124477583521609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (69950794168175984593182455144454169948881 : Int) * (264482124477583521609 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (18500734650493344229179958174212969829298119593535567488869529 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G037082P02AtanP2 * (q11EdgeS005G037082P02AtanDown ^ 2)) = N3.frac (18500734650493344229179958174212969829298119593535567488869529) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (18500734650493344229179958174212969829298119593535567488869529 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (18500734650493344229179958174212969829298119593535567488869529 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G037082P02AtanP2 * (q11EdgeS005G037082P02AtanDown ^ 2)) = q11EdgeS005G037082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G037082P02AtanDown ^ 2) 2 q11EdgeS005G037082P02AtanP2 q11EdgeS005G037082P02AtanP3 q11EdgeS005G037082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_af44a2e84cc8601d : q11EdgeS005G037082P02AtanP4 = N3.frac (4893113604758523336332921242334250291844640162342967099203919381330194570153152161) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G037082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082P02AtanP4_exact : (q11EdgeS005G037082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G037082P02AtanP4 := by
  have hBridge1 : q11EdgeS005G037082P02AtanP4 = N3.frac (4893113604758523336332921242334250291844640162342967099203919381330194570153152161) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_af44a2e84cc8601d
  have hBridge2 : q11EdgeS005G037082P02AtanP3 = N3.frac (18500734650493344229179958174212969829298119593535567488869529) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_d208ec216a9d1c5f
  have hBridge3 : q11EdgeS005G037082P02AtanDown = N3.frac (-16262906397) (549755813888) := by simp only [q11EdgeS005G037082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-16262906397 : Int) * (-16262906397 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (264482124477583521609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G037082P02AtanDown * q11EdgeS005G037082P02AtanDown) = N3.frac (264482124477583521609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G037082P02AtanDown ^ 2) = (q11EdgeS005G037082P02AtanDown * q11EdgeS005G037082P02AtanDown) := pow_two q11EdgeS005G037082P02AtanDown
  have hBridge10 : (q11EdgeS005G037082P02AtanDown ^ 2) = N3.frac (264482124477583521609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (18500734650493344229179958174212969829298119593535567488869529 : Int) * (264482124477583521609 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (4893113604758523336332921242334250291844640162342967099203919381330194570153152161 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G037082P02AtanP3 * (q11EdgeS005G037082P02AtanDown ^ 2)) = N3.frac (4893113604758523336332921242334250291844640162342967099203919381330194570153152161) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4893113604758523336332921242334250291844640162342967099203919381330194570153152161 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (4893113604758523336332921242334250291844640162342967099203919381330194570153152161 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G037082P02AtanP3 * (q11EdgeS005G037082P02AtanDown ^ 2)) = q11EdgeS005G037082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G037082P02AtanDown ^ 2) 3 q11EdgeS005G037082P02AtanP3 q11EdgeS005G037082P02AtanP4 q11EdgeS005G037082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_01c532a77f052017 : q11EdgeS005G037082P02AtanP5 = N3.frac (1294141081496701186090381496321765702091124858008172016302723002790806883798375578495382375522408547049) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G037082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082P02AtanP5_exact : (q11EdgeS005G037082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G037082P02AtanP5 := by
  have hBridge1 : q11EdgeS005G037082P02AtanP5 = N3.frac (1294141081496701186090381496321765702091124858008172016302723002790806883798375578495382375522408547049) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_01c532a77f052017
  have hBridge2 : q11EdgeS005G037082P02AtanP4 = N3.frac (4893113604758523336332921242334250291844640162342967099203919381330194570153152161) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_af44a2e84cc8601d
  have hBridge3 : q11EdgeS005G037082P02AtanDown = N3.frac (-16262906397) (549755813888) := by simp only [q11EdgeS005G037082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-16262906397 : Int) * (-16262906397 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (264482124477583521609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G037082P02AtanDown * q11EdgeS005G037082P02AtanDown) = N3.frac (264482124477583521609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G037082P02AtanDown ^ 2) = (q11EdgeS005G037082P02AtanDown * q11EdgeS005G037082P02AtanDown) := pow_two q11EdgeS005G037082P02AtanDown
  have hBridge10 : (q11EdgeS005G037082P02AtanDown ^ 2) = N3.frac (264482124477583521609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4893113604758523336332921242334250291844640162342967099203919381330194570153152161 : Int) * (264482124477583521609 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (1294141081496701186090381496321765702091124858008172016302723002790806883798375578495382375522408547049 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G037082P02AtanP4 * (q11EdgeS005G037082P02AtanDown ^ 2)) = N3.frac (1294141081496701186090381496321765702091124858008172016302723002790806883798375578495382375522408547049) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1294141081496701186090381496321765702091124858008172016302723002790806883798375578495382375522408547049 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (1294141081496701186090381496321765702091124858008172016302723002790806883798375578495382375522408547049 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G037082P02AtanP4 * (q11EdgeS005G037082P02AtanDown ^ 2)) = q11EdgeS005G037082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G037082P02AtanDown ^ 2) 4 q11EdgeS005G037082P02AtanP4 q11EdgeS005G037082P02AtanP5 q11EdgeS005G037082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_98d7bcc5d53d0ed1 : q11EdgeS005G037082P02AtanP6 = N3.frac (342277182607965083850577775086890421895051688196871529340769683608271143789700247445254909961779546566297407069302384681841) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G037082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082P02AtanP6_exact : (q11EdgeS005G037082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G037082P02AtanP6 := by
  have hBridge1 : q11EdgeS005G037082P02AtanP6 = N3.frac (342277182607965083850577775086890421895051688196871529340769683608271143789700247445254909961779546566297407069302384681841) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_98d7bcc5d53d0ed1
  have hBridge2 : q11EdgeS005G037082P02AtanP5 = N3.frac (1294141081496701186090381496321765702091124858008172016302723002790806883798375578495382375522408547049) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_01c532a77f052017
  have hBridge3 : q11EdgeS005G037082P02AtanDown = N3.frac (-16262906397) (549755813888) := by simp only [q11EdgeS005G037082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-16262906397 : Int) * (-16262906397 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (264482124477583521609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G037082P02AtanDown * q11EdgeS005G037082P02AtanDown) = N3.frac (264482124477583521609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G037082P02AtanDown ^ 2) = (q11EdgeS005G037082P02AtanDown * q11EdgeS005G037082P02AtanDown) := pow_two q11EdgeS005G037082P02AtanDown
  have hBridge10 : (q11EdgeS005G037082P02AtanDown ^ 2) = N3.frac (264482124477583521609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1294141081496701186090381496321765702091124858008172016302723002790806883798375578495382375522408547049 : Int) * (264482124477583521609 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (342277182607965083850577775086890421895051688196871529340769683608271143789700247445254909961779546566297407069302384681841 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G037082P02AtanP5 * (q11EdgeS005G037082P02AtanDown ^ 2)) = N3.frac (342277182607965083850577775086890421895051688196871529340769683608271143789700247445254909961779546566297407069302384681841) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (342277182607965083850577775086890421895051688196871529340769683608271143789700247445254909961779546566297407069302384681841 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (342277182607965083850577775086890421895051688196871529340769683608271143789700247445254909961779546566297407069302384681841 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G037082P02AtanP5 * (q11EdgeS005G037082P02AtanDown ^ 2)) = q11EdgeS005G037082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G037082P02AtanDown ^ 2) 5 q11EdgeS005G037082P02AtanP5 q11EdgeS005G037082P02AtanP6 q11EdgeS005G037082P02AtanP5_exact hBridge19
def q11EdgeS005G037082P02AtanSeries : QI := ⟨((-62017403498976958644335779601086038543553673717413586023746205183563536253994089517370647826366704220576967604635191856911070642198337769756843214141364557 : Rat) / (5005 * 2 ^ 507)), ((-62017403497069689170526741625608953892115017108503944951309681943343917706360808476931633492025392050120658538435208564682166638062230242606790852062504627 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS005G037082P02AtanShifted : QI := ⟨((43079258599993465640051803916985892713663580486457821013541135661310224155814380535780269104596149963977422644660672834806511610092562759465200046029877669645141889993283 : Rat) / (477313995361328125 * 2 ^ 507)), ((43079258600175357031615521558202385681903284266027533396257186988154790176885092873708395310517198470155052627618066268444435050527501924097305134125158504454575710320061 : Rat) / (477313995361328125 * 2 ^ 507))⟩
def q11EdgeS005G037082P02AtanPositive : QI := ⟨((271066967778683379540283466992489325159696010627797425342455138406167816623580153065535934492269902108820056231944828349749863119227978970638802884247982556519340844206659 : Rat) / (477313995361328125 * 2 ^ 507)), ((271066967778865270932847143129343036759491867632014484756228580690070826203694070560771259773569697938434622665835519531589702322239727104716777867912853014878085533709757 : Rat) / (477313995361328125 * 2 ^ 507))⟩
def q11EdgeS005G037082P02AtanValue : QI := ⟨((-745134133765 : Rat) / 549755813888), ((-186283533441 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_df9de76ce74f33b2 : q11EdgeS005G037082P02AtanSeries.lo = N3.frac (-62017403498976958644335779601086038543553673717413586023746205183563536253994089517370647826366704220576967604635191856911070642198337769756843214141364557) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G037082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_21331375b0da06b7 : q11EdgeS005G037082P02AtanSeries.hi = N3.frac (-62017403497069689170526741625608953892115017108503944951309681943343917706360808476931633492025392050120658538435208564682166638062230242606790852062504627) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G037082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082P02AtanSeries_exact : atser q11EdgeS005G037082P02AtanRatio = q11EdgeS005G037082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G037082P02AtanRatio q11EdgeS005G037082P02AtanDown q11EdgeS005G037082P02AtanUp q11EdgeS005G037082P02AtanH0 q11EdgeS005G037082P02AtanP6 q11EdgeS005G037082P02AtanSeries
    q11EdgeS005G037082P02AtanDown_exact q11EdgeS005G037082P02AtanUp_exact q11EdgeS005G037082P02AtanH0_exact q11EdgeS005G037082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G037082P02AtanDown = N3.frac (-16262906397) (549755813888) := by simp only [q11EdgeS005G037082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G037082P02AtanUp = N3.frac (-32525812793) (1099511627776) := by simp only [q11EdgeS005G037082P02AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G037082P02AtanH0 = N3.frac (970582380502327028316822014394521633150977677830205631300249457122698951343163784822432589646552334508283851173586131493) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_237e4f4e4c877825
  have hBridge7 : q11EdgeS005G037082P02AtanP6 = N3.frac (342277182607965083850577775086890421895051688196871529340769683608271143789700247445254909961779546566297407069302384681841) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_98d7bcc5d53d0ed1
  have hInt8 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-16262906397 : Int) * 1 < (0 : Int) * 549755813888 := by decide +kernel
  have hBridge11 : q11EdgeS005G037082P02AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (-16262906397 : Int) * (970582380502327028316822014394521633150977677830205631300249457122698951343163784822432589646552334508283851173586131493 : Int) * (((385 * 2 ^ 429 : Nat) : Int) : Int) = (-15784490404686782302199644880607091949525922143589056241098250323936517989703930058407470471264191929870053292742709855287992860721 : Int) * 549755813888 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G037082P02AtanDown * q11EdgeS005G037082P02AtanH0) = N3.frac (-15784490404686782302199644880607091949525922143589056241098250323936517989703930058407470471264191929870053292742709855287992860721) (((385 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G037082P02AtanDown) = N3.frac (16262906397) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-16262906397) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (16262906397 : Int) * (342277182607965083850577775086890421895051688196871529340769683608271143789700247445254909961779546566297407069302384681841 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (5566421782582212505306202690606617473075064962622551389903176480456618826448022976889918982513083613356797486031870774169666808636877 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G037082P02AtanDown) * q11EdgeS005G037082P02AtanP6) = N3.frac (5566421782582212505306202690606617473075064962622551389903176480456618826448022976889918982513083613356797486031870774169666808636877) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (5566421782582212505306202690606617473075064962622551389903176480456618826448022976889918982513083613356797486031870774169666808636877 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (5566421782582212505306202690606617473075064962622551389903176480456618826448022976889918982513083613356797486031870774169666808636877 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G037082P02AtanDown) * q11EdgeS005G037082P02AtanP6) / (13 : Rat)) = N3.frac (5566421782582212505306202690606617473075064962622551389903176480456618826448022976889918982513083613356797486031870774169666808636877) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt33 : ((-15784490404686782302199644880607091949525922143589056241098250323936517989703930058407470471264191929870053292742709855287992860721 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (5566421782582212505306202690606617473075064962622551389903176480456618826448022976889918982513083613356797486031870774169666808636877 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (-62017403498976958644335779601086038543553673717413586023746205183563536253994089517370647826366704220576967604635191856911070642198337769756843214141364557 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G037082P02AtanDown * q11EdgeS005G037082P02AtanH0) - (((-q11EdgeS005G037082P02AtanDown) * q11EdgeS005G037082P02AtanP6) / (13 : Rat))) = N3.frac (-62017403498976958644335779601086038543553673717413586023746205183563536253994089517370647826366704220576967604635191856911070642198337769756843214141364557) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt36 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt38 : ((-15784490404686782302199644880607091949525922143589056241098250323936517989703930058407470471264191929870053292742709855287992860721 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (5566421782582212505306202690606617473075064962622551389903176480456618826448022976889918982513083613356797486031870774169666808636877 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (-62017403498976958640049634828497734914467897645646490569478405162344171683768643627419051330001726528371729988100117474626336577953797273646199771490969267 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G037082P02AtanDown * q11EdgeS005G037082P02AtanH0) + (((-q11EdgeS005G037082P02AtanDown) * q11EdgeS005G037082P02AtanP6) / (13 : Rat))) = N3.frac (-62017403498976958640049634828497734914467897645646490569478405162344171683768643627419051330001726528371729988100117474626336577953797273646199771490969267) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-32525812793 : Int) * 549755813888 - (-16262906397 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge44 : (q11EdgeS005G037082P02AtanUp - q11EdgeS005G037082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt48 : ((-62017403498976958640049634828497734914467897645646490569478405162344171683768643627419051330001726528371729988100117474626336577953797273646199771490969267 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 507 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (-62017403497069689170526741625608953892115017108503944951309681943343917706360808476931633492025392050120658538435208564682166638062230242606790852062504627 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G037082P02AtanDown * q11EdgeS005G037082P02AtanH0) + (((-q11EdgeS005G037082P02AtanDown) * q11EdgeS005G037082P02AtanP6) / (13 : Rat))) + (q11EdgeS005G037082P02AtanUp - q11EdgeS005G037082P02AtanDown)) = N3.frac (-62017403497069689170526741625608953892115017108503944951309681943343917706360808476931633492025392050120658538435208564682166638062230242606790852062504627) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G037082P02AtanSeries.lo = N3.frac (-62017403498976958644335779601086038543553673717413586023746205183563536253994089517370647826366704220576967604635191856911070642198337769756843214141364557) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_df9de76ce74f33b2
  have hBridge53 : q11EdgeS005G037082P02AtanSeries.hi = N3.frac (-62017403497069689170526741625608953892115017108503944951309681943343917706360808476931633492025392050120658538435208564682166638062230242606790852062504627) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_21331375b0da06b7
  have hInt54 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt56 : (-62017403498976958644335779601086038543553673717413586023746205183563536253994089517370647826366704220576967604635191856911070642198337769756843214141364557 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (-62017403498976958644335779601086038543553673717413586023746205183563536253994089517370647826366704220576967604635191856911070642198337769756843214141364557 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G037082P02AtanDown * q11EdgeS005G037082P02AtanH0) - (((-q11EdgeS005G037082P02AtanDown) * q11EdgeS005G037082P02AtanP6) / (13 : Rat))) = q11EdgeS005G037082P02AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt60 : (-62017403497069689170526741625608953892115017108503944951309681943343917706360808476931633492025392050120658538435208564682166638062230242606790852062504627 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (-62017403497069689170526741625608953892115017108503944951309681943343917706360808476931633492025392050120658538435208564682166638062230242606790852062504627 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G037082P02AtanDown * q11EdgeS005G037082P02AtanH0) + (((-q11EdgeS005G037082P02AtanDown) * q11EdgeS005G037082P02AtanP6) / (13 : Rat))) + (q11EdgeS005G037082P02AtanUp - q11EdgeS005G037082P02AtanDown)) = q11EdgeS005G037082P02AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_24bc7b09ffcd0ac4 : q11EdgeS005G037082P02AtanShifted.lo = N3.frac (43079258599993465640051803916985892713663580486457821013541135661310224155814380535780269104596149963977422644660672834806511610092562759465200046029877669645141889993283) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G037082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_303e5157e97c38f7 : q11EdgeS005G037082P02AtanShifted.hi = N3.frac (43079258600175357031615521558202385681903284266027533396257186988154790176885092873708395310517198470155052627618066268444435050527501924097305134125158504454575710320061) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G037082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082P02AtanShifted_exact : atanS q11EdgeS005G037082P02AtanReduced = q11EdgeS005G037082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G037082P02AtanReduced q11EdgeS005G037082P02AtanRatio q11EdgeS005G037082P02AtanIndex q11EdgeS005G037082P02AtanSeries q11EdgeS005G037082P02AtanShifted
    q11EdgeS005G037082P02AtanIndex_exact q11EdgeS005G037082P02AtanRatio_exact q11EdgeS005G037082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G037082P02AtanSeries.lo = N3.frac (-62017403498976958644335779601086038543553673717413586023746205183563536253994089517370647826366704220576967604635191856911070642198337769756843214141364557) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_df9de76ce74f33b2
  have hBridge9 : q11EdgeS005G037082P02AtanSeries.hi = N3.frac (-62017403497069689170526741625608953892115017108503944951309681943343917706360808476931633492025392050120658538435208564682166638062230242606790852062504627) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_21331375b0da06b7
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (-62017403498976958644335779601086038543553673717413586023746205183563536253994089517370647826366704220576967604635191856911070642198337769756843214141364557 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (43079258599993465640051803916985892713663580486457821013541135661310224155814380535780269104596149963977422644660672834806511610092562759465200046029877669645141889993283 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G037082P02AtanSeries.lo) = N3.frac (43079258599993465640051803916985892713663580486457821013541135661310224155814380535780269104596149963977422644660672834806511610092562759465200046029877669645141889993283) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (-62017403497069689170526741625608953892115017108503944951309681943343917706360808476931633492025392050120658538435208564682166638062230242606790852062504627 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (43079258600175357031615521558202385681903284266027533396257186988154790176885092873708395310517198470155052627618066268444435050527501924097305134125158504454575710320061 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G037082P02AtanSeries.hi) = N3.frac (43079258600175357031615521558202385681903284266027533396257186988154790176885092873708395310517198470155052627618066268444435050527501924097305134125158504454575710320061) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G037082P02AtanShifted.lo = N3.frac (43079258599993465640051803916985892713663580486457821013541135661310224155814380535780269104596149963977422644660672834806511610092562759465200046029877669645141889993283) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_24bc7b09ffcd0ac4
  have hBridge21 : q11EdgeS005G037082P02AtanShifted.hi = N3.frac (43079258600175357031615521558202385681903284266027533396257186988154790176885092873708395310517198470155052627618066268444435050527501924097305134125158504454575710320061) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_303e5157e97c38f7
  have hInt22 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (43079258599993465640051803916985892713663580486457821013541135661310224155814380535780269104596149963977422644660672834806511610092562759465200046029877669645141889993283 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (43079258599993465640051803916985892713663580486457821013541135661310224155814380535780269104596149963977422644660672834806511610092562759465200046029877669645141889993283 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G037082P02AtanSeries.lo) = q11EdgeS005G037082P02AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (43079258600175357031615521558202385681903284266027533396257186988154790176885092873708395310517198470155052627618066268444435050527501924097305134125158504454575710320061 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (43079258600175357031615521558202385681903284266027533396257186988154790176885092873708395310517198470155052627618066268444435050527501924097305134125158504454575710320061 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G037082P02AtanSeries.hi) = q11EdgeS005G037082P02AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G037082P02AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_3b37defcabd63d93 : q11EdgeS005G037082P02AtanPositive.lo = N3.frac (271066967778683379540283466992489325159696010627797425342455138406167816623580153065535934492269902108820056231944828349749863119227978970638802884247982556519340844206659) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G037082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_de3a46c43f480a0d : q11EdgeS005G037082P02AtanPositive.hi = N3.frac (271066967778865270932847143129343036759491867632014484756228580690070826203694070560771259773569697938434622665835519531589702322239727104716777867912853014878085533709757) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G037082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082P02AtanPositive_exact : atanP q11EdgeS005G037082P02AtanMagnitude = q11EdgeS005G037082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G037082P02AtanMagnitude q11EdgeS005G037082P02AtanReduced q11EdgeS005G037082P02AtanShifted q11EdgeS005G037082P02AtanPositive
    q11EdgeS005G037082P02AtanReduced_exact q11EdgeS005G037082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G037082P02AtanMagnitude = N3.frac (532369470256447392851) (116482338213750000000) := by simp only [q11EdgeS005G037082P02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (116482338213750000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 116482338213750000000 < (532369470256447392851 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G037082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G037082P02AtanShifted.lo = N3.frac (43079258599993465640051803916985892713663580486457821013541135661310224155814380535780269104596149963977422644660672834806511610092562759465200046029877669645141889993283) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_24bc7b09ffcd0ac4
  have hBridge24 : q11EdgeS005G037082P02AtanShifted.hi = N3.frac (43079258600175357031615521558202385681903284266027533396257186988154790176885092873708395310517198470155052627618066268444435050527501924097305134125158504454575710320061) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_303e5157e97c38f7
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) - (43079258600175357031615521558202385681903284266027533396257186988154790176885092873708395310517198470155052627618066268444435050527501924097305134125158504454575710320061 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (271066967778683379540283466992489325159696010627797425342455138406167816623580153065535934492269902108820056231944828349749863119227978970638802884247982556519340844206659 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G037082P02AtanShifted.hi) = N3.frac (271066967778683379540283466992489325159696010627797425342455138406167816623580153065535934492269902108820056231944828349749863119227978970638802884247982556519340844206659) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) - (43079258599993465640051803916985892713663580486457821013541135661310224155814380535780269104596149963977422644660672834806511610092562759465200046029877669645141889993283 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (271066967778865270932847143129343036759491867632014484756228580690070826203694070560771259773569697938434622665835519531589702322239727104716777867912853014878085533709757 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G037082P02AtanShifted.lo) = N3.frac (271066967778865270932847143129343036759491867632014484756228580690070826203694070560771259773569697938434622665835519531589702322239727104716777867912853014878085533709757) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G037082P02AtanPositive.lo = N3.frac (271066967778683379540283466992489325159696010627797425342455138406167816623580153065535934492269902108820056231944828349749863119227978970638802884247982556519340844206659) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3b37defcabd63d93
  have hBridge46 : q11EdgeS005G037082P02AtanPositive.hi = N3.frac (271066967778865270932847143129343036759491867632014484756228580690070826203694070560771259773569697938434622665835519531589702322239727104716777867912853014878085533709757) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_de3a46c43f480a0d
  have hInt47 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (271066967778683379540283466992489325159696010627797425342455138406167816623580153065535934492269902108820056231944828349749863119227978970638802884247982556519340844206659 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (271066967778683379540283466992489325159696010627797425342455138406167816623580153065535934492269902108820056231944828349749863119227978970638802884247982556519340844206659 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G037082P02AtanShifted.hi) = q11EdgeS005G037082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (271066967778865270932847143129343036759491867632014484756228580690070826203694070560771259773569697938434622665835519531589702322239727104716777867912853014878085533709757 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (271066967778865270932847143129343036759491867632014484756228580690070826203694070560771259773569697938434622665835519531589702322239727104716777867912853014878085533709757 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G037082P02AtanShifted.lo) = q11EdgeS005G037082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G037082P02AtanValue_exact : atanI q11EdgeS005G037082P02AtanArgument = q11EdgeS005G037082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G037082P02AtanArgument q11EdgeS005G037082P02AtanMagnitude q11EdgeS005G037082P02AtanPositive q11EdgeS005G037082P02AtanValue
    q11EdgeS005G037082P02AtanMagnitude_exact q11EdgeS005G037082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G037082P02AtanArgument = N3.frac (-532369470256447392851) (116482338213750000000) := by simp only [q11EdgeS005G037082P02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (116482338213750000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-532369470256447392851 : Int) * 1 < (0 : Int) * 116482338213750000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G037082P02AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G037082P02AtanPositive.lo = N3.frac (271066967778683379540283466992489325159696010627797425342455138406167816623580153065535934492269902108820056231944828349749863119227978970638802884247982556519340844206659) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3b37defcabd63d93
  have hBridge10 : q11EdgeS005G037082P02AtanPositive.hi = N3.frac (271066967778865270932847143129343036759491867632014484756228580690070826203694070560771259773569697938434622665835519531589702322239727104716777867912853014878085533709757) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_de3a46c43f480a0d
  have hBridge11 : (-q11EdgeS005G037082P02AtanPositive.hi) = N3.frac (-271066967778865270932847143129343036759491867632014484756228580690070826203694070560771259773569697938434622665835519531589702322239727104716777867912853014878085533709757) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (271066967778865270932847143129343036759491867632014484756228580690070826203694070560771259773569697938434622665835519531589702322239727104716777867912853014878085533709757) (((477313995361328125 * 2 ^ 507 : Nat) : Int)))
  have hInt12 : 0 < ((477313995361328125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : (-1490268267530 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) ≤ (-271066967778865270932847143129343036759491867632014484756228580690070826203694070560771259773569697938434622665835519531589702322239727104716777867912853014878085533709757 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 191877433835150472949734179997517516764488834390097530438201732347868389404561024978729598026951823798825707115412023569780532978107665551905162077087028640227360996589568 rfl
  have hInt14 : (-271066967778865270932847143129343036759491867632014484756228580690070826203694070560771259773569697938434622665835519531589702322239727104716777867912853014878085533709757 : Int) * 1099511627776 < ((-1490268267530 : Int)+1) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 8114265292293253361496464931951889446989357021591181370439299113571425671188439708657692159707725841557445399949770319393446135810259157957011758176971359772639003410431 rfl
  have hBridge15 : (rdn (-q11EdgeS005G037082P02AtanPositive.hi)) = N3.frac (-1490268267530) 1099511627776 := root129_rdn_cert (-1490268267530 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G037082P02AtanPositive.lo) = N3.frac (-271066967778683379540283466992489325159696010627797425342455138406167816623580153065535934492269902108820056231944828349749863119227978970638802884247982556519340844206659) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (271066967778683379540283466992489325159696010627797425342455138406167816623580153065535934492269902108820056231944828349749863119227978970638802884247982556519340844206659) (((477313995361328125 * 2 ^ 507 : Nat) : Int)))
  have hInt17 : 0 < ((477313995361328125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((-1490268267528 : Int)-1) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) < (-271066967778683379540283466992489325159696010627797425342455138406167816623580153065535934492269902108820056231944828349749863119227978970638802884247982556519340844206659 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 191877435823837717601015319346843914560640535444550658682545886822804279027168784510125913516260560566087908798501042310152266415594712041211715980021627559774343571439615 rfl
  have hInt19 : (-271066967778683379540283466992489325159696010627797425342455138406167816623580153065535934492269902108820056231944828349749863119227978970638802884247982556519340844206659 : Int) * 1099511627776 ≤ (-1490268267528 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 8114263303606008710215325582625491650837655967138053126095144638635536048580680177261376670398989074295243716860751579021712698323212668650457855242372440225656428560384 rfl
  have hBridge20 : (rup (-q11EdgeS005G037082P02AtanPositive.lo)) = N3.frac (-1490268267528) 1099511627776 := root129_rup_cert (-1490268267528 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G037082P02AtanValue.lo = N3.frac (-745134133765) (549755813888) := by simp only [q11EdgeS005G037082P02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G037082P02AtanValue.hi = N3.frac (-186283533441) (137438953472) := by simp only [q11EdgeS005G037082P02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-1490268267530 : Int) * 549755813888 = (-745134133765 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G037082P02AtanPositive.hi)) = q11EdgeS005G037082P02AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-1490268267528 : Int) * 137438953472 = (-186283533441 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G037082P02AtanPositive.lo)) = q11EdgeS005G037082P02AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G037082P02 : EV := ⟨⟨((792677026109 : Rat) / 1099511627776), ((792677026111 : Rat) / 1099511627776)⟩, ⟨((-463982482227 : Rat) / 1099511627776), ((-231991241113 : Rat) / 549755813888)⟩, ⟨((-745134133765 : Rat) / 549755813888), ((-186283533441 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS005G037082P02AtU_exact : edge q11EdgeS005G037082P02U q11EdgeS005G037082Y = q11EdgeS005G037082P02 := by
  refine q11Edge082_exact q11EdgeS005G037082P02U q11EdgeS005G037082Y q11EdgeS005G037082P02LogArgument q11EdgeS005G037082P02AtanArgument q11EdgeS005G037082P02LogValue q11EdgeS005G037082P02AtanValue q11EdgeS005G037082P02
    q11EdgeS005G037082P02LogArgument_exact q11EdgeS005G037082P02AtanArgument_exact q11EdgeS005G037082P02LogValue_exact q11EdgeS005G037082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G037082P02U = N3.frac (-532369470256447392851) (831065587905948005000) := by simp only [q11EdgeS005G037082P02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (-532369470256447392851 : Int) * 1 < (0 : Int) * 831065587905948005000 := by decide +kernel
  have hBridge19 : q11EdgeS005G037082P02U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (166213117581189601 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 166213117581189601 ≤ (23296467642750000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G037082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G037082P02LogValue.lo = N3.frac (-463982482227) (549755813888) := by simp only [q11EdgeS005G037082P02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G037082P02LogValue.hi = N3.frac (-231991241113) (274877906944) := by simp only [q11EdgeS005G037082P02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (-463982482227 : Int) * (1099511627776 : Int) = (-463982482227 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082P02LogValue.lo) = N3.frac (-463982482227) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (-231991241113 : Int) * (549755813888 : Int) = (-231991241113 : Int) * 2 * 274877906944 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082P02LogValue.hi) = N3.frac (-231991241113) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G037082P02AtanValue.lo = N3.frac (-745134133765) (549755813888) := by simp only [q11EdgeS005G037082P02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G037082P02AtanValue.hi = N3.frac (-186283533441) (137438953472) := by simp only [q11EdgeS005G037082P02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((-231991241113 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-781747055001 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082P02LogValue.hi) - (1 : Rat)) = N3.frac (-781747055001) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (831065587905948005000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (456883138673543655084984893440000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-532369470256447392851 : Int) * (-781747055001 : Int) * (456883138673543655084984893440000 : Int) = (416178265545420213593953751197851 : Int) * 831065587905948005000 * 549755813888 := by decide +kernel
  have hBridge47 : (q11EdgeS005G037082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082P02LogValue.hi) - (1 : Rat))) = N3.frac (416178265545420213593953751197851) (456883138673543655084984893440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (166213117581189601 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (5711039233419295688562311168 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (23296467642750000 : Int) * (-745134133765 : Int) * (5711039233419295688562311168 : Int) = (-1084937077297804545778359375 : Int) * 166213117581189601 * 549755813888 := by decide +kernel
  have hBridge52 : (q11EdgeS005G037082Y * q11EdgeS005G037082P02AtanValue.lo) = N3.frac (-1084937077297804545778359375) (5711039233419295688562311168) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (456883138673543655084984893440000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (5711039233419295688562311168 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (456883138673543655084984893440000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((416178265545420213593953751197851 : Int) * 5711039233419295688562311168 + (-1084937077297804545778359375 : Int) * 456883138673543655084984893440000) * (456883138673543655084984893440000 : Int) = (329383299361595849931685001197851 : Int) * 456883138673543655084984893440000 * 5711039233419295688562311168 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G037082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G037082Y * q11EdgeS005G037082P02AtanValue.lo)) = N3.frac (329383299361595849931685001197851) (456883138673543655084984893440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((-463982482227 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-1563494110003 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082P02LogValue.lo) - (1 : Rat)) = N3.frac (-1563494110003) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (831065587905948005000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (913766277347087310169969786880000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-532369470256447392851 : Int) * (-1563494110003 : Int) * (913766277347087310169969786880000 : Int) = (832356531091372796658163949788553 : Int) * 831065587905948005000 * 1099511627776 := by decide +kernel
  have hBridge67 : (q11EdgeS005G037082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082P02LogValue.lo) - (1 : Rat))) = N3.frac (832356531091372796658163949788553) (913766277347087310169969786880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (166213117581189601 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (1427759808354823922140577792 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (23296467642750000 : Int) * (-186283533441 : Int) * (1427759808354823922140577792 : Int) = (-271234269324087129137671875 : Int) * 166213117581189601 * 137438953472 := by decide +kernel
  have hBridge72 : (q11EdgeS005G037082Y * q11EdgeS005G037082P02AtanValue.hi) = N3.frac (-271234269324087129137671875) (1427759808354823922140577792) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (913766277347087310169969786880000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1427759808354823922140577792 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (913766277347087310169969786880000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((832356531091372796658163949788553 : Int) * 1427759808354823922140577792 + (-271234269324087129137671875 : Int) * 913766277347087310169969786880000) * (913766277347087310169969786880000 : Int) = (658766598723957034010053949788553 : Int) * 913766277347087310169969786880000 * 1427759808354823922140577792 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G037082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G037082Y * q11EdgeS005G037082P02AtanValue.hi)) = N3.frac (658766598723957034010053949788553) (913766277347087310169969786880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (456883138673543655084984893440000 : Nat) := by decide +kernel
  have hInt79 : (792677026109 : Int) * 456883138673543655084984893440000 ≤ (329383299361595849931685001197851 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (329383299361595849931685001197851 : Int) * 1099511627776 < ((792677026109 : Int)+1) * 456883138673543655084984893440000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G037082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G037082Y * q11EdgeS005G037082P02AtanValue.lo))) = N3.frac (792677026109) 1099511627776 := root129_rdn_cert (792677026109 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (913766277347087310169969786880000 : Nat) := by decide +kernel
  have hInt83 : ((792677026111 : Int)-1) * 913766277347087310169969786880000 < (658766598723957034010053949788553 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (658766598723957034010053949788553 : Int) * 1099511627776 ≤ (792677026111 : Int) * 913766277347087310169969786880000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G037082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G037082Y * q11EdgeS005G037082P02AtanValue.hi))) = N3.frac (792677026111) 1099511627776 := root129_rup_cert (792677026111 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G037082P02.g.lo = N3.frac (792677026109) (1099511627776) := by simp only [q11EdgeS005G037082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (792677026109 : Int) * 1099511627776 = (792677026109 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G037082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G037082Y * q11EdgeS005G037082P02AtanValue.lo))) = q11EdgeS005G037082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G037082P02.g.hi = N3.frac (792677026111) (1099511627776) := by simp only [q11EdgeS005G037082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (792677026111 : Int) * 1099511627776 = (792677026111 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G037082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G037082Y * q11EdgeS005G037082P02AtanValue.hi))) = q11EdgeS005G037082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G037082P02.l.lo = N3.frac (-463982482227) (1099511627776) := by simp only [q11EdgeS005G037082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (-463982482227 : Int) * 1099511627776 = (-463982482227 : Int) * 1099511627776 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082P02LogValue.lo) = q11EdgeS005G037082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G037082P02.l.hi = N3.frac (-231991241113) (549755813888) := by simp only [q11EdgeS005G037082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (-231991241113 : Int) * 549755813888 = (-231991241113 : Int) * 549755813888 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082P02LogValue.hi) = q11EdgeS005G037082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G037082P02.a.lo = N3.frac (-745134133765) (549755813888) := by simp only [q11EdgeS005G037082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-745134133765 : Int) * 549755813888 = (-745134133765 : Int) * 549755813888 := by decide +kernel
  have hBridge110 : q11EdgeS005G037082P02AtanValue.lo = q11EdgeS005G037082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G037082P02.a.hi = N3.frac (-186283533441) (137438953472) := by simp only [q11EdgeS005G037082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-186283533441 : Int) * 137438953472 = (-186283533441 : Int) * 137438953472 := by decide +kernel
  have hBridge115 : q11EdgeS005G037082P02AtanValue.hi = q11EdgeS005G037082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G037082P02_exact : edge (q11EdgeS005G037082X - pinnedEdge 2) q11EdgeS005G037082Y = q11EdgeS005G037082P02 := by
  rw [q11EdgeS005G037082P02U_exact]
  exact q11EdgeS005G037082P02AtU_exact

end Li2Lean.P0.Q11Data
end
