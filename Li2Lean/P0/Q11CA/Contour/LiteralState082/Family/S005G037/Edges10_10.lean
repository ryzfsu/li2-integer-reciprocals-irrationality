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

def q11EdgeS005G037082F01U : Rat := ((1129761705555448617149 : Rat) / 831065587905948005000)
def q11EdgeS005G037082F01LogArgument : Rat := ((1289929646455298622349505186882736376888201 : Rat) / 690670011401458990954349657763480025000000)
def q11EdgeS005G037082F01AtanArgument : Rat := ((1129761705555448617149 : Rat) / 116482338213750000000)
theorem q11EdgeS005G037082F01U_exact : q11EdgeS005G037082X + frequencyEdge 1 = q11EdgeS005G037082F01U := by
  have hBridge1 : q11EdgeS005G037082X = N3.frac (-116836676303473390351) (831065587905948005000) := by simp only [q11EdgeS005G037082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (831065587905948005000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (831065587905948005000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((-116836676303473390351 : Int) * 2 + (3 : Int) * 831065587905948005000) * (831065587905948005000 : Int) = (1129761705555448617149 : Int) * 831065587905948005000 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeS005G037082X + frequencyEdge 1) = N3.frac (1129761705555448617149) (831065587905948005000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G037082F01U = N3.frac (1129761705555448617149) (831065587905948005000) := by simp only [q11EdgeS005G037082F01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (831065587905948005000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (831065587905948005000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1129761705555448617149 : Int) * 831065587905948005000 = (1129761705555448617149 : Int) * 831065587905948005000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G037082X + frequencyEdge 1) = q11EdgeS005G037082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G037082F01LogArgument_exact : q11EdgeS005G037082F01U ^ 2 + q11EdgeS005G037082Y ^ 2 = q11EdgeS005G037082F01LogArgument := by
  have hBridge1 : q11EdgeS005G037082F01U = N3.frac (1129761705555448617149) (831065587905948005000) := by simp only [q11EdgeS005G037082F01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (831065587905948005000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (831065587905948005000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (690670011401458990954349657763480025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1129761705555448617149 : Int) * (1129761705555448617149 : Int) * (690670011401458990954349657763480025000000 : Int) = (1276361511339556178808816124382736376888201 : Int) * 831065587905948005000 * 831065587905948005000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G037082F01U * q11EdgeS005G037082F01U) = N3.frac (1276361511339556178808816124382736376888201) (690670011401458990954349657763480025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082F01U ^ 2) = (q11EdgeS005G037082F01U * q11EdgeS005G037082F01U) := pow_two q11EdgeS005G037082F01U
  have hBridge8 : (q11EdgeS005G037082F01U ^ 2) = N3.frac (1276361511339556178808816124382736376888201) (690670011401458990954349657763480025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((1276361511339556178808816124382736376888201 : Int) * 27626800456058359638173986310539201 + (542725404629697741627562500000000 : Int) * 690670011401458990954349657763480025000000) * (690670011401458990954349657763480025000000 : Int) = (1289929646455298622349505186882736376888201 : Int) * 690670011401458990954349657763480025000000 * 27626800456058359638173986310539201 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G037082F01U ^ 2) + (q11EdgeS005G037082Y ^ 2)) = N3.frac (1289929646455298622349505186882736376888201) (690670011401458990954349657763480025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G037082F01LogArgument = N3.frac (1289929646455298622349505186882736376888201) (690670011401458990954349657763480025000000) := by simp only [q11EdgeS005G037082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (690670011401458990954349657763480025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (690670011401458990954349657763480025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1289929646455298622349505186882736376888201 : Int) * 690670011401458990954349657763480025000000 = (1289929646455298622349505186882736376888201 : Int) * 690670011401458990954349657763480025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G037082F01U ^ 2) + (q11EdgeS005G037082Y ^ 2)) = q11EdgeS005G037082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G037082F01AtanArgument_exact : q11EdgeS005G037082F01U / q11EdgeS005G037082Y = q11EdgeS005G037082F01AtanArgument := by
  have hBridge1 : q11EdgeS005G037082F01U = N3.frac (1129761705555448617149) (831065587905948005000) := by simp only [q11EdgeS005G037082F01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G037082Y = N3.frac (23296467642750000) (166213117581189601) := by simp only [q11EdgeS005G037082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (831065587905948005000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (166213117581189601 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (116482338213750000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (23296467642750000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1129761705555448617149 : Int) * 166213117581189601 * (116482338213750000000 : Int) = (1129761705555448617149 : Int) * 831065587905948005000 * (23296467642750000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G037082F01U / q11EdgeS005G037082Y) = N3.frac (1129761705555448617149) (116482338213750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G037082F01AtanArgument = N3.frac (1129761705555448617149) (116482338213750000000) := by simp only [q11EdgeS005G037082F01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (116482338213750000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (116482338213750000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1129761705555448617149 : Int) * 116482338213750000000 = (1129761705555448617149 : Int) * 116482338213750000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G037082F01U / q11EdgeS005G037082Y) = q11EdgeS005G037082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G037082F01LogK : Int := 1
def q11EdgeS005G037082F01LogDown : Rat := ((1026751286343 : Rat) / 1099511627776)
def q11EdgeS005G037082F01LogUp : Rat := ((128343910793 : Rat) / 137438953472)
def q11EdgeS005G037082F01LogY : Rat := ((-72760341433 : Rat) / 2126262914119)
theorem q11EdgeS005G037082F01LogK_exact : logRed q11EdgeS005G037082F01LogArgument = q11EdgeS005G037082F01LogK := by
  have hBridge1 : q11EdgeS005G037082F01LogArgument = N3.frac (1289929646455298622349505186882736376888201) (690670011401458990954349657763480025000000) := by simp only [q11EdgeS005G037082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (690670011401458990954349657763480025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-4613374698415716064182156670848170648199 : Int) * 1289929646455298622349505186882736376888201 + (8616167917321324742007196672279562339389 : Int) * 690670011401458990954349657763480025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G037082F01LogArgument.num = (1289929646455298622349505186882736376888201 : Int) ∧ q11EdgeS005G037082F01LogArgument.den = (690670011401458990954349657763480025000000 : Nat) := N3.canonical hInt2 (-4613374698415716064182156670848170648199) (8616167917321324742007196672279562339389) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 139 ≤ 1289929646455298622349505186882736376888201 := by decide +kernel
  have hInt6 : (1289929646455298622349505186882736376888201 : Nat) < 2 ^ (139 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 1289929646455298622349505186882736376888201 = 139 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 138 ≤ 690670011401458990954349657763480025000000 := by decide +kernel
  have hInt9 : (690670011401458990954349657763480025000000 : Nat) < 2 ^ (138 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 690670011401458990954349657763480025000000 = 138 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (690670011401458990954349657763480025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1381340022802917981908699315526960050000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1289929646455298622349505186882736376888201 : Int) * 1 * (1381340022802917981908699315526960050000000 : Int) = (1289929646455298622349505186882736376888201 : Int) * 690670011401458990954349657763480025000000 * (2 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G037082F01LogArgument / pow2z (1 : Int)) = N3.frac (1289929646455298622349505186882736376888201) (1381340022802917981908699315526960050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (1381340022802917981908699315526960050000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (1289929646455298622349505186882736376888201 : Int) * 3 ≤ (4 : Int) * 1381340022802917981908699315526960050000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G037082F01LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (1381340022802917981908699315526960050000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 1381340022802917981908699315526960050000000 ≤ (1289929646455298622349505186882736376888201 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G037082F01LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (139 : Int) - 138 = 1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G037082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G037082F01LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1289929646455298622349505186882736376888201 : Int) - (Nat.log2 690670011401458990954349657763480025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G037082F01LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS005G037082F01LogDown_exact : rdn (q11EdgeS005G037082F01LogArgument / pow2z q11EdgeS005G037082F01LogK) = q11EdgeS005G037082F01LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G037082F01LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G037082F01LogK]
  have hBridge8 : pow2z q11EdgeS005G037082F01LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G037082F01LogArgument = N3.frac (1289929646455298622349505186882736376888201) (690670011401458990954349657763480025000000) := by simp only [q11EdgeS005G037082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (690670011401458990954349657763480025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1381340022802917981908699315526960050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1289929646455298622349505186882736376888201 : Int) * 1 * (1381340022802917981908699315526960050000000 : Int) = (1289929646455298622349505186882736376888201 : Int) * 690670011401458990954349657763480025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G037082F01LogArgument / pow2z q11EdgeS005G037082F01LogK) = N3.frac (1289929646455298622349505186882736376888201) (1381340022802917981908699315526960050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1381340022802917981908699315526960050000000 : Nat) := by decide +kernel
  have hInt17 : (1026751286343 : Int) * 1381340022802917981908699315526960050000000 ≤ (1289929646455298622349505186882736376888201 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (1289929646455298622349505186882736376888201 : Int) * 1099511627776 < ((1026751286343 : Int)+1) * 1381340022802917981908699315526960050000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G037082F01LogArgument / pow2z q11EdgeS005G037082F01LogK)) = N3.frac (1026751286343) 1099511627776 := root129_rdn_cert (1026751286343 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G037082F01LogDown = N3.frac (1026751286343) (1099511627776) := by simp only [q11EdgeS005G037082F01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1026751286343 : Int) * 1099511627776 = (1026751286343 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G037082F01LogArgument / pow2z q11EdgeS005G037082F01LogK)) = q11EdgeS005G037082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G037082F01LogUp_exact : rup (q11EdgeS005G037082F01LogArgument / pow2z q11EdgeS005G037082F01LogK) = q11EdgeS005G037082F01LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G037082F01LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G037082F01LogK]
  have hBridge8 : pow2z q11EdgeS005G037082F01LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G037082F01LogArgument = N3.frac (1289929646455298622349505186882736376888201) (690670011401458990954349657763480025000000) := by simp only [q11EdgeS005G037082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (690670011401458990954349657763480025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1381340022802917981908699315526960050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1289929646455298622349505186882736376888201 : Int) * 1 * (1381340022802917981908699315526960050000000 : Int) = (1289929646455298622349505186882736376888201 : Int) * 690670011401458990954349657763480025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G037082F01LogArgument / pow2z q11EdgeS005G037082F01LogK) = N3.frac (1289929646455298622349505186882736376888201) (1381340022802917981908699315526960050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1381340022802917981908699315526960050000000 : Nat) := by decide +kernel
  have hInt17 : ((1026751286344 : Int)-1) * 1381340022802917981908699315526960050000000 < (1289929646455298622349505186882736376888201 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (1289929646455298622349505186882736376888201 : Int) * 1099511627776 ≤ (1026751286344 : Int) * 1381340022802917981908699315526960050000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G037082F01LogArgument / pow2z q11EdgeS005G037082F01LogK)) = N3.frac (1026751286344) 1099511627776 := root129_rup_cert (1026751286344 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G037082F01LogUp = N3.frac (128343910793) (137438953472) := by simp only [q11EdgeS005G037082F01LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1026751286344 : Int) * 137438953472 = (128343910793 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G037082F01LogArgument / pow2z q11EdgeS005G037082F01LogK)) = q11EdgeS005G037082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G037082F01LogY_exact : logCoordinate q11EdgeS005G037082F01LogDown = q11EdgeS005G037082F01LogY := by
  have hBridge1 : q11EdgeS005G037082F01LogDown = N3.frac (1026751286343) (1099511627776) := by simp only [q11EdgeS005G037082F01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1026751286343 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-72760341433 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G037082F01LogDown - (1 : Rat)) = N3.frac (-72760341433) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((1026751286343 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2126262914119 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G037082F01LogDown + (1 : Rat)) = N3.frac (2126262914119) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2126262914119 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2126262914119 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-72760341433 : Int) * 1099511627776 * (2126262914119 : Int) = (-72760341433 : Int) * 1099511627776 * (2126262914119 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G037082F01LogDown - (1 : Rat)) / (q11EdgeS005G037082F01LogDown + (1 : Rat))) = N3.frac (-72760341433) (2126262914119) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G037082F01LogDown = ((q11EdgeS005G037082F01LogDown - (1 : Rat)) / (q11EdgeS005G037082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G037082F01LogDown = N3.frac (-72760341433) (2126262914119) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G037082F01LogY = N3.frac (-72760341433) (2126262914119) := by simp only [q11EdgeS005G037082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2126262914119 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2126262914119 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-72760341433 : Int) * 2126262914119 = (-72760341433 : Int) * 2126262914119 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G037082F01LogDown = q11EdgeS005G037082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G037082F01LogH0 : Rat := ((6547002214240052969042449869596921322573798990028939825617390486560378768693523928616682214604349181810066083265478964309190828 : Rat) / 6544445910600439048224404678564235087339028093696304502164887707346530521435039151760178506026278591121911967542538960664665465)
def q11EdgeS005G037082F01LogH1 : Rat := ((482861947493780061539688212775749088763066760536275276216251027827001702838378253151585983056166994467 : Rat) / 1447567932983952925455079375644329303139869178312213493629007372724538833163217573988327600308471765065)
def q11EdgeS005G037082F01LogH2 : Rat := ((64091207667210669628848365014288197153742933137724381050610217520107062803808 : Rat) / 320187980652311734300072169636964276890276372384749361606393610240457877488665)
def q11EdgeS005G037082F01LogH3 : Rat := ((2025343988192201205729897857209463606949952387041935 : Rat) / 14164494890802702939427925814844845804293374717679253)
def q11EdgeS005G037082F01LogH4 : Rat := ((49778580385105062293449172 : Rat) / 447578404015824374985069939)
def q11EdgeS005G037082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G037082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G037082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G037082F01LogP1 : Rat := ((5294067285446736493489 : Rat) / 4520993979957821969546161)
def q11EdgeS005G037082F01LogP2 : Rat := ((28027148422837377335591034309344847339393121 : Rat) / 20439386566814867156461653412474524970120309837921)
def q11EdgeS005G037082F01LogP3 : Rat := ((148377609569703456236467087515402226349503823645436978972827889169 : Rat) / 92406343622600789119789947947175837486371247441486107245712441627837771281)
def q11EdgeS005G037082F01LogP4 : Rat := ((785521048715755687824358844163166135619260448622518569059641393186663292382664582120641 : Rat) / 417768523227692041978377886188839625725791970652875467136798664566966474217378809231840577289602241)
def q11EdgeS005G037082F01LogP5 : Rat := ((4158601286035894369828689625630092441962897790945597907152709699246830118613462960212224980716693643909006449 : Rat) / 1888728978528265237582800773034411280617324125164878644203430795771004479490631789829777346616530617928401722234498978546801)
def q11EdgeS005G037082F01LogP6 : Rat := ((22015915021619354675368278153234436069507238018565285294385968500486770993990492489706649320904594984742256919110684509012147510561 : Rat) / 8538932341698173530579698648502905866866603743519802761219258752985045721116585659229041454475765407456515509133799725523770195088680889093268380961)
theorem q11EdgeS005G037082F01LogH6_exact : hsum (q11EdgeS005G037082F01LogY ^ 2) 6 0 = q11EdgeS005G037082F01LogH6 := by
  have hBridge1 : q11EdgeS005G037082F01LogY = N3.frac (-72760341433) (2126262914119) := by simp only [q11EdgeS005G037082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2126262914119 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2126262914119 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4520993979957821969546161 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-72760341433 : Int) * (-72760341433 : Int) * (4520993979957821969546161 : Int) = (5294067285446736493489 : Int) * 2126262914119 * 2126262914119 := by decide +kernel
  have hBridge6 : (q11EdgeS005G037082F01LogY * q11EdgeS005G037082F01LogY) = N3.frac (5294067285446736493489) (4520993979957821969546161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082F01LogY ^ 2) = (q11EdgeS005G037082F01LogY * q11EdgeS005G037082F01LogY) := pow_two q11EdgeS005G037082F01LogY
  have hBridge8 : (q11EdgeS005G037082F01LogY ^ 2) = N3.frac (5294067285446736493489) (4520993979957821969546161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G037082F01LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G037082F01LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G037082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G037082F01LogH5_exact : hsum (q11EdgeS005G037082F01LogY ^ 2) 5 1 = q11EdgeS005G037082F01LogH5 := by
  have hBridge1 : q11EdgeS005G037082F01LogY = N3.frac (-72760341433) (2126262914119) := by simp only [q11EdgeS005G037082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2126262914119 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2126262914119 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4520993979957821969546161 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-72760341433 : Int) * (-72760341433 : Int) * (4520993979957821969546161 : Int) = (5294067285446736493489 : Int) * 2126262914119 * 2126262914119 := by decide +kernel
  have hBridge6 : (q11EdgeS005G037082F01LogY * q11EdgeS005G037082F01LogY) = N3.frac (5294067285446736493489) (4520993979957821969546161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082F01LogY ^ 2) = (q11EdgeS005G037082F01LogY * q11EdgeS005G037082F01LogY) := pow_two q11EdgeS005G037082F01LogY
  have hBridge8 : (q11EdgeS005G037082F01LogY ^ 2) = N3.frac (5294067285446736493489) (4520993979957821969546161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G037082F01LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G037082F01LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G037082F01LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G037082F01LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4520993979957821969546161 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (5294067285446736493489 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4520993979957821969546161 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G037082F01LogY ^ 2) * q11EdgeS005G037082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G037082F01LogY ^ 2) * q11EdgeS005G037082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G037082F01LogY ^ 2) * q11EdgeS005G037082F01LogH6)) = q11EdgeS005G037082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G037082F01LogY ^ 2) 5 0 q11EdgeS005G037082F01LogH6 q11EdgeS005G037082F01LogH5 q11EdgeS005G037082F01LogH6_exact hBridge32
theorem q11EdgeS005G037082F01LogH4_exact : hsum (q11EdgeS005G037082F01LogY ^ 2) 4 2 = q11EdgeS005G037082F01LogH4 := by
  have hBridge1 : q11EdgeS005G037082F01LogY = N3.frac (-72760341433) (2126262914119) := by simp only [q11EdgeS005G037082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2126262914119 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2126262914119 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4520993979957821969546161 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-72760341433 : Int) * (-72760341433 : Int) * (4520993979957821969546161 : Int) = (5294067285446736493489 : Int) * 2126262914119 * 2126262914119 := by decide +kernel
  have hBridge6 : (q11EdgeS005G037082F01LogY * q11EdgeS005G037082F01LogY) = N3.frac (5294067285446736493489) (4520993979957821969546161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082F01LogY ^ 2) = (q11EdgeS005G037082F01LogY * q11EdgeS005G037082F01LogY) := pow_two q11EdgeS005G037082F01LogY
  have hBridge8 : (q11EdgeS005G037082F01LogY ^ 2) = N3.frac (5294067285446736493489) (4520993979957821969546161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G037082F01LogH4 = N3.frac (49778580385105062293449172) (447578404015824374985069939) := by simp only [q11EdgeS005G037082F01LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G037082F01LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G037082F01LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4520993979957821969546161 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (49730933779536041665007771 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (5294067285446736493489 : Int) * (1 : Int) * (49730933779536041665007771 : Int) = (5294067285446736493489 : Int) * 4520993979957821969546161 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G037082F01LogY ^ 2) * q11EdgeS005G037082F01LogH5) = N3.frac (5294067285446736493489) (49730933779536041665007771) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (49730933779536041665007771 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (447578404015824374985069939 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 49730933779536041665007771 + (5294067285446736493489 : Int) * 9) * (447578404015824374985069939 : Int) = (49778580385105062293449172 : Int) * 9 * 49730933779536041665007771 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G037082F01LogY ^ 2) * q11EdgeS005G037082F01LogH5)) = N3.frac (49778580385105062293449172) (447578404015824374985069939) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (447578404015824374985069939 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (447578404015824374985069939 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (49778580385105062293449172 : Int) * 447578404015824374985069939 = (49778580385105062293449172 : Int) * 447578404015824374985069939 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G037082F01LogY ^ 2) * q11EdgeS005G037082F01LogH5)) = q11EdgeS005G037082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G037082F01LogY ^ 2) 4 1 q11EdgeS005G037082F01LogH5 q11EdgeS005G037082F01LogH4 q11EdgeS005G037082F01LogH5_exact hBridge32
theorem q11EdgeS005G037082F01LogH3_exact : hsum (q11EdgeS005G037082F01LogY ^ 2) 3 3 = q11EdgeS005G037082F01LogH3 := by
  have hBridge1 : q11EdgeS005G037082F01LogY = N3.frac (-72760341433) (2126262914119) := by simp only [q11EdgeS005G037082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2126262914119 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2126262914119 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4520993979957821969546161 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-72760341433 : Int) * (-72760341433 : Int) * (4520993979957821969546161 : Int) = (5294067285446736493489 : Int) * 2126262914119 * 2126262914119 := by decide +kernel
  have hBridge6 : (q11EdgeS005G037082F01LogY * q11EdgeS005G037082F01LogY) = N3.frac (5294067285446736493489) (4520993979957821969546161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082F01LogY ^ 2) = (q11EdgeS005G037082F01LogY * q11EdgeS005G037082F01LogY) := pow_two q11EdgeS005G037082F01LogY
  have hBridge8 : (q11EdgeS005G037082F01LogY ^ 2) = N3.frac (5294067285446736493489) (4520993979957821969546161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G037082F01LogH3 = N3.frac (2025343988192201205729897857209463606949952387041935) (14164494890802702939427925814844845804293374717679253) := by simp only [q11EdgeS005G037082F01LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G037082F01LogH4 = N3.frac (49778580385105062293449172) (447578404015824374985069939) := by simp only [q11EdgeS005G037082F01LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4520993979957821969546161 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (447578404015824374985069939 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2023499270114671848489703687834977972041910673954179 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (5294067285446736493489 : Int) * (49778580385105062293449172 : Int) * (2023499270114671848489703687834977972041910673954179 : Int) = (263531153932765320027738482069376415434530441108 : Int) * 4520993979957821969546161 * 447578404015824374985069939 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G037082F01LogY ^ 2) * q11EdgeS005G037082F01LogH4) = N3.frac (263531153932765320027738482069376415434530441108) (2023499270114671848489703687834977972041910673954179) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2023499270114671848489703687834977972041910673954179 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (14164494890802702939427925814844845804293374717679253 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 2023499270114671848489703687834977972041910673954179 + (263531153932765320027738482069376415434530441108 : Int) * 7) * (14164494890802702939427925814844845804293374717679253 : Int) = (2025343988192201205729897857209463606949952387041935 : Int) * 7 * 2023499270114671848489703687834977972041910673954179 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G037082F01LogY ^ 2) * q11EdgeS005G037082F01LogH4)) = N3.frac (2025343988192201205729897857209463606949952387041935) (14164494890802702939427925814844845804293374717679253) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (14164494890802702939427925814844845804293374717679253 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (14164494890802702939427925814844845804293374717679253 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2025343988192201205729897857209463606949952387041935 : Int) * 14164494890802702939427925814844845804293374717679253 = (2025343988192201205729897857209463606949952387041935 : Int) * 14164494890802702939427925814844845804293374717679253 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G037082F01LogY ^ 2) * q11EdgeS005G037082F01LogH4)) = q11EdgeS005G037082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G037082F01LogY ^ 2) 3 2 q11EdgeS005G037082F01LogH4 q11EdgeS005G037082F01LogH3 q11EdgeS005G037082F01LogH4_exact hBridge32
theorem q11EdgeS005G037082F01LogH2_exact : hsum (q11EdgeS005G037082F01LogY ^ 2) 2 4 = q11EdgeS005G037082F01LogH2 := by
  have hBridge1 : q11EdgeS005G037082F01LogY = N3.frac (-72760341433) (2126262914119) := by simp only [q11EdgeS005G037082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2126262914119 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2126262914119 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4520993979957821969546161 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-72760341433 : Int) * (-72760341433 : Int) * (4520993979957821969546161 : Int) = (5294067285446736493489 : Int) * 2126262914119 * 2126262914119 := by decide +kernel
  have hBridge6 : (q11EdgeS005G037082F01LogY * q11EdgeS005G037082F01LogY) = N3.frac (5294067285446736493489) (4520993979957821969546161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082F01LogY ^ 2) = (q11EdgeS005G037082F01LogY * q11EdgeS005G037082F01LogY) := pow_two q11EdgeS005G037082F01LogY
  have hBridge8 : (q11EdgeS005G037082F01LogY ^ 2) = N3.frac (5294067285446736493489) (4520993979957821969546161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G037082F01LogH2 = N3.frac (64091207667210669628848365014288197153742933137724381050610217520107062803808) (320187980652311734300072169636964276890276372384749361606393610240457877488665) := by simp only [q11EdgeS005G037082F01LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G037082F01LogH3 = N3.frac (2025343988192201205729897857209463606949952387041935) (14164494890802702939427925814844845804293374717679253) := by simp only [q11EdgeS005G037082F01LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4520993979957821969546161 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (14164494890802702939427925814844845804293374717679253 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (64037596130462346860014433927392855378055274476949872321278722048091575497733 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (5294067285446736493489 : Int) * (2025343988192201205729897857209463606949952387041935 : Int) * (64037596130462346860014433927392855378055274476949872321278722048091575497733 : Int) = (10722307349664553766786217379068355137531732154901745866299094403097461215 : Int) * 4520993979957821969546161 * 14164494890802702939427925814844845804293374717679253 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G037082F01LogY ^ 2) * q11EdgeS005G037082F01LogH3) = N3.frac (10722307349664553766786217379068355137531732154901745866299094403097461215) (64037596130462346860014433927392855378055274476949872321278722048091575497733) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (64037596130462346860014433927392855378055274476949872321278722048091575497733 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (320187980652311734300072169636964276890276372384749361606393610240457877488665 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 64037596130462346860014433927392855378055274476949872321278722048091575497733 + (10722307349664553766786217379068355137531732154901745866299094403097461215 : Int) * 5) * (320187980652311734300072169636964276890276372384749361606393610240457877488665 : Int) = (64091207667210669628848365014288197153742933137724381050610217520107062803808 : Int) * 5 * 64037596130462346860014433927392855378055274476949872321278722048091575497733 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G037082F01LogY ^ 2) * q11EdgeS005G037082F01LogH3)) = N3.frac (64091207667210669628848365014288197153742933137724381050610217520107062803808) (320187980652311734300072169636964276890276372384749361606393610240457877488665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (320187980652311734300072169636964276890276372384749361606393610240457877488665 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (320187980652311734300072169636964276890276372384749361606393610240457877488665 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (64091207667210669628848365014288197153742933137724381050610217520107062803808 : Int) * 320187980652311734300072169636964276890276372384749361606393610240457877488665 = (64091207667210669628848365014288197153742933137724381050610217520107062803808 : Int) * 320187980652311734300072169636964276890276372384749361606393610240457877488665 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G037082F01LogY ^ 2) * q11EdgeS005G037082F01LogH3)) = q11EdgeS005G037082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G037082F01LogY ^ 2) 2 3 q11EdgeS005G037082F01LogH3 q11EdgeS005G037082F01LogH2 q11EdgeS005G037082F01LogH3_exact hBridge32
theorem q11EdgeS005G037082F01LogH1_exact : hsum (q11EdgeS005G037082F01LogY ^ 2) 1 5 = q11EdgeS005G037082F01LogH1 := by
  have hBridge1 : q11EdgeS005G037082F01LogY = N3.frac (-72760341433) (2126262914119) := by simp only [q11EdgeS005G037082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2126262914119 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2126262914119 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4520993979957821969546161 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-72760341433 : Int) * (-72760341433 : Int) * (4520993979957821969546161 : Int) = (5294067285446736493489 : Int) * 2126262914119 * 2126262914119 := by decide +kernel
  have hBridge6 : (q11EdgeS005G037082F01LogY * q11EdgeS005G037082F01LogY) = N3.frac (5294067285446736493489) (4520993979957821969546161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082F01LogY ^ 2) = (q11EdgeS005G037082F01LogY * q11EdgeS005G037082F01LogY) := pow_two q11EdgeS005G037082F01LogY
  have hBridge8 : (q11EdgeS005G037082F01LogY ^ 2) = N3.frac (5294067285446736493489) (4520993979957821969546161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G037082F01LogH1 = N3.frac (482861947493780061539688212775749088763066760536275276216251027827001702838378253151585983056166994467) (1447567932983952925455079375644329303139869178312213493629007372724538833163217573988327600308471765065) := by simp only [q11EdgeS005G037082F01LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G037082F01LogH2 = N3.frac (64091207667210669628848365014288197153742933137724381050610217520107062803808) (320187980652311734300072169636964276890276372384749361606393610240457877488665) := by simp only [q11EdgeS005G037082F01LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4520993979957821969546161 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (320187980652311734300072169636964276890276372384749361606393610240457877488665 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1447567932983952925455079375644329303139869178312213493629007372724538833163217573988327600308471765065 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (5294067285446736493489 : Int) * (64091207667210669628848365014288197153742933137724381050610217520107062803808 : Int) * (1447567932983952925455079375644329303139869178312213493629007372724538833163217573988327600308471765065 : Int) = (339303165795753054661754227639321049777034432204111673248570252155425117305728488810116286676406112 : Int) * 4520993979957821969546161 * 320187980652311734300072169636964276890276372384749361606393610240457877488665 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G037082F01LogY ^ 2) * q11EdgeS005G037082F01LogH2) = N3.frac (339303165795753054661754227639321049777034432204111673248570252155425117305728488810116286676406112) (1447567932983952925455079375644329303139869178312213493629007372724538833163217573988327600308471765065) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1447567932983952925455079375644329303139869178312213493629007372724538833163217573988327600308471765065 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1447567932983952925455079375644329303139869178312213493629007372724538833163217573988327600308471765065 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1447567932983952925455079375644329303139869178312213493629007372724538833163217573988327600308471765065 + (339303165795753054661754227639321049777034432204111673248570252155425117305728488810116286676406112 : Int) * 3) * (1447567932983952925455079375644329303139869178312213493629007372724538833163217573988327600308471765065 : Int) = (482861947493780061539688212775749088763066760536275276216251027827001702838378253151585983056166994467 : Int) * 3 * 1447567932983952925455079375644329303139869178312213493629007372724538833163217573988327600308471765065 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G037082F01LogY ^ 2) * q11EdgeS005G037082F01LogH2)) = N3.frac (482861947493780061539688212775749088763066760536275276216251027827001702838378253151585983056166994467) (1447567932983952925455079375644329303139869178312213493629007372724538833163217573988327600308471765065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1447567932983952925455079375644329303139869178312213493629007372724538833163217573988327600308471765065 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1447567932983952925455079375644329303139869178312213493629007372724538833163217573988327600308471765065 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (482861947493780061539688212775749088763066760536275276216251027827001702838378253151585983056166994467 : Int) * 1447567932983952925455079375644329303139869178312213493629007372724538833163217573988327600308471765065 = (482861947493780061539688212775749088763066760536275276216251027827001702838378253151585983056166994467 : Int) * 1447567932983952925455079375644329303139869178312213493629007372724538833163217573988327600308471765065 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G037082F01LogY ^ 2) * q11EdgeS005G037082F01LogH2)) = q11EdgeS005G037082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G037082F01LogY ^ 2) 1 4 q11EdgeS005G037082F01LogH2 q11EdgeS005G037082F01LogH1 q11EdgeS005G037082F01LogH2_exact hBridge32
theorem q11EdgeS005G037082F01LogH0_exact : hsum (q11EdgeS005G037082F01LogY ^ 2) 0 6 = q11EdgeS005G037082F01LogH0 := by
  have hBridge1 : q11EdgeS005G037082F01LogY = N3.frac (-72760341433) (2126262914119) := by simp only [q11EdgeS005G037082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2126262914119 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2126262914119 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4520993979957821969546161 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-72760341433 : Int) * (-72760341433 : Int) * (4520993979957821969546161 : Int) = (5294067285446736493489 : Int) * 2126262914119 * 2126262914119 := by decide +kernel
  have hBridge6 : (q11EdgeS005G037082F01LogY * q11EdgeS005G037082F01LogY) = N3.frac (5294067285446736493489) (4520993979957821969546161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082F01LogY ^ 2) = (q11EdgeS005G037082F01LogY * q11EdgeS005G037082F01LogY) := pow_two q11EdgeS005G037082F01LogY
  have hBridge8 : (q11EdgeS005G037082F01LogY ^ 2) = N3.frac (5294067285446736493489) (4520993979957821969546161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G037082F01LogH0 = N3.frac (6547002214240052969042449869596921322573798990028939825617390486560378768693523928616682214604349181810066083265478964309190828) (6544445910600439048224404678564235087339028093696304502164887707346530521435039151760178506026278591121911967542538960664665465) := by simp only [q11EdgeS005G037082F01LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G037082F01LogH1 = N3.frac (482861947493780061539688212775749088763066760536275276216251027827001702838378253151585983056166994467) (1447567932983952925455079375644329303139869178312213493629007372724538833163217573988327600308471765065) := by simp only [q11EdgeS005G037082F01LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4520993979957821969546161 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1447567932983952925455079375644329303139869178312213493629007372724538833163217573988327600308471765065 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (6544445910600439048224404678564235087339028093696304502164887707346530521435039151760178506026278591121911967542538960664665465 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (5294067285446736493489 : Int) * (482861947493780061539688212775749088763066760536275276216251027827001702838378253151585983056166994467 : Int) * (6544445910600439048224404678564235087339028093696304502164887707346530521435039151760178506026278591121911967542538960664665465 : Int) = (2556303639613920818045191032686235234770896332635323452502779213848247258484776856503708578070590688154115722940003644525363 : Int) * 4520993979957821969546161 * 1447567932983952925455079375644329303139869178312213493629007372724538833163217573988327600308471765065 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G037082F01LogY ^ 2) * q11EdgeS005G037082F01LogH1) = N3.frac (2556303639613920818045191032686235234770896332635323452502779213848247258484776856503708578070590688154115722940003644525363) (6544445910600439048224404678564235087339028093696304502164887707346530521435039151760178506026278591121911967542538960664665465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (6544445910600439048224404678564235087339028093696304502164887707346530521435039151760178506026278591121911967542538960664665465 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (6544445910600439048224404678564235087339028093696304502164887707346530521435039151760178506026278591121911967542538960664665465 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 6544445910600439048224404678564235087339028093696304502164887707346530521435039151760178506026278591121911967542538960664665465 + (2556303639613920818045191032686235234770896332635323452502779213848247258484776856503708578070590688154115722940003644525363 : Int) * 1) * (6544445910600439048224404678564235087339028093696304502164887707346530521435039151760178506026278591121911967542538960664665465 : Int) = (6547002214240052969042449869596921322573798990028939825617390486560378768693523928616682214604349181810066083265478964309190828 : Int) * 1 * 6544445910600439048224404678564235087339028093696304502164887707346530521435039151760178506026278591121911967542538960664665465 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G037082F01LogY ^ 2) * q11EdgeS005G037082F01LogH1)) = N3.frac (6547002214240052969042449869596921322573798990028939825617390486560378768693523928616682214604349181810066083265478964309190828) (6544445910600439048224404678564235087339028093696304502164887707346530521435039151760178506026278591121911967542538960664665465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6544445910600439048224404678564235087339028093696304502164887707346530521435039151760178506026278591121911967542538960664665465 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (6544445910600439048224404678564235087339028093696304502164887707346530521435039151760178506026278591121911967542538960664665465 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (6547002214240052969042449869596921322573798990028939825617390486560378768693523928616682214604349181810066083265478964309190828 : Int) * 6544445910600439048224404678564235087339028093696304502164887707346530521435039151760178506026278591121911967542538960664665465 = (6547002214240052969042449869596921322573798990028939825617390486560378768693523928616682214604349181810066083265478964309190828 : Int) * 6544445910600439048224404678564235087339028093696304502164887707346530521435039151760178506026278591121911967542538960664665465 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G037082F01LogY ^ 2) * q11EdgeS005G037082F01LogH1)) = q11EdgeS005G037082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G037082F01LogY ^ 2) 0 5 q11EdgeS005G037082F01LogH1 q11EdgeS005G037082F01LogH0 q11EdgeS005G037082F01LogH1_exact hBridge32
theorem q11EdgeS005G037082F01LogP0_exact : (q11EdgeS005G037082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G037082F01LogP0 := by
  have hBridge1 : q11EdgeS005G037082F01LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G037082F01LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G037082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G037082F01LogP1_exact : (q11EdgeS005G037082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G037082F01LogP1 := by
  have hBridge1 : q11EdgeS005G037082F01LogP1 = N3.frac (5294067285446736493489) (4520993979957821969546161) := by simp only [q11EdgeS005G037082F01LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G037082F01LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G037082F01LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G037082F01LogY = N3.frac (-72760341433) (2126262914119) := by simp only [q11EdgeS005G037082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2126262914119 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2126262914119 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4520993979957821969546161 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-72760341433 : Int) * (-72760341433 : Int) * (4520993979957821969546161 : Int) = (5294067285446736493489 : Int) * 2126262914119 * 2126262914119 := by decide +kernel
  have hBridge8 : (q11EdgeS005G037082F01LogY * q11EdgeS005G037082F01LogY) = N3.frac (5294067285446736493489) (4520993979957821969546161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G037082F01LogY ^ 2) = (q11EdgeS005G037082F01LogY * q11EdgeS005G037082F01LogY) := pow_two q11EdgeS005G037082F01LogY
  have hBridge10 : (q11EdgeS005G037082F01LogY ^ 2) = N3.frac (5294067285446736493489) (4520993979957821969546161) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4520993979957821969546161 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4520993979957821969546161 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (5294067285446736493489 : Int) * (4520993979957821969546161 : Int) = (5294067285446736493489 : Int) * 1 * 4520993979957821969546161 := by decide +kernel
  have hBridge15 : (q11EdgeS005G037082F01LogP0 * (q11EdgeS005G037082F01LogY ^ 2)) = N3.frac (5294067285446736493489) (4520993979957821969546161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4520993979957821969546161 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4520993979957821969546161 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (5294067285446736493489 : Int) * 4520993979957821969546161 = (5294067285446736493489 : Int) * 4520993979957821969546161 := by decide +kernel
  have hBridge19 : (q11EdgeS005G037082F01LogP0 * (q11EdgeS005G037082F01LogY ^ 2)) = q11EdgeS005G037082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G037082F01LogY ^ 2) 0 q11EdgeS005G037082F01LogP0 q11EdgeS005G037082F01LogP1 q11EdgeS005G037082F01LogP0_exact hBridge19
theorem q11EdgeS005G037082F01LogP2_exact : (q11EdgeS005G037082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G037082F01LogP2 := by
  have hBridge1 : q11EdgeS005G037082F01LogP2 = N3.frac (28027148422837377335591034309344847339393121) (20439386566814867156461653412474524970120309837921) := by simp only [q11EdgeS005G037082F01LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G037082F01LogP1 = N3.frac (5294067285446736493489) (4520993979957821969546161) := by simp only [q11EdgeS005G037082F01LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G037082F01LogY = N3.frac (-72760341433) (2126262914119) := by simp only [q11EdgeS005G037082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2126262914119 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2126262914119 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4520993979957821969546161 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-72760341433 : Int) * (-72760341433 : Int) * (4520993979957821969546161 : Int) = (5294067285446736493489 : Int) * 2126262914119 * 2126262914119 := by decide +kernel
  have hBridge8 : (q11EdgeS005G037082F01LogY * q11EdgeS005G037082F01LogY) = N3.frac (5294067285446736493489) (4520993979957821969546161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G037082F01LogY ^ 2) = (q11EdgeS005G037082F01LogY * q11EdgeS005G037082F01LogY) := pow_two q11EdgeS005G037082F01LogY
  have hBridge10 : (q11EdgeS005G037082F01LogY ^ 2) = N3.frac (5294067285446736493489) (4520993979957821969546161) := hBridge9.trans hBridge8
  have hInt11 : (4520993979957821969546161 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4520993979957821969546161 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (20439386566814867156461653412474524970120309837921 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5294067285446736493489 : Int) * (5294067285446736493489 : Int) * (20439386566814867156461653412474524970120309837921 : Int) = (28027148422837377335591034309344847339393121 : Int) * 4520993979957821969546161 * 4520993979957821969546161 := by decide +kernel
  have hBridge15 : (q11EdgeS005G037082F01LogP1 * (q11EdgeS005G037082F01LogY ^ 2)) = N3.frac (28027148422837377335591034309344847339393121) (20439386566814867156461653412474524970120309837921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (20439386566814867156461653412474524970120309837921 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (20439386566814867156461653412474524970120309837921 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (28027148422837377335591034309344847339393121 : Int) * 20439386566814867156461653412474524970120309837921 = (28027148422837377335591034309344847339393121 : Int) * 20439386566814867156461653412474524970120309837921 := by decide +kernel
  have hBridge19 : (q11EdgeS005G037082F01LogP1 * (q11EdgeS005G037082F01LogY ^ 2)) = q11EdgeS005G037082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G037082F01LogY ^ 2) 1 q11EdgeS005G037082F01LogP1 q11EdgeS005G037082F01LogP2 q11EdgeS005G037082F01LogP1_exact hBridge19
theorem q11EdgeS005G037082F01LogP3_exact : (q11EdgeS005G037082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G037082F01LogP3 := by
  have hBridge1 : q11EdgeS005G037082F01LogP3 = N3.frac (148377609569703456236467087515402226349503823645436978972827889169) (92406343622600789119789947947175837486371247441486107245712441627837771281) := by simp only [q11EdgeS005G037082F01LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G037082F01LogP2 = N3.frac (28027148422837377335591034309344847339393121) (20439386566814867156461653412474524970120309837921) := by simp only [q11EdgeS005G037082F01LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G037082F01LogY = N3.frac (-72760341433) (2126262914119) := by simp only [q11EdgeS005G037082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2126262914119 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2126262914119 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4520993979957821969546161 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-72760341433 : Int) * (-72760341433 : Int) * (4520993979957821969546161 : Int) = (5294067285446736493489 : Int) * 2126262914119 * 2126262914119 := by decide +kernel
  have hBridge8 : (q11EdgeS005G037082F01LogY * q11EdgeS005G037082F01LogY) = N3.frac (5294067285446736493489) (4520993979957821969546161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G037082F01LogY ^ 2) = (q11EdgeS005G037082F01LogY * q11EdgeS005G037082F01LogY) := pow_two q11EdgeS005G037082F01LogY
  have hBridge10 : (q11EdgeS005G037082F01LogY ^ 2) = N3.frac (5294067285446736493489) (4520993979957821969546161) := hBridge9.trans hBridge8
  have hInt11 : (20439386566814867156461653412474524970120309837921 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4520993979957821969546161 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (92406343622600789119789947947175837486371247441486107245712441627837771281 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (28027148422837377335591034309344847339393121 : Int) * (5294067285446736493489 : Int) * (92406343622600789119789947947175837486371247441486107245712441627837771281 : Int) = (148377609569703456236467087515402226349503823645436978972827889169 : Int) * 20439386566814867156461653412474524970120309837921 * 4520993979957821969546161 := by decide +kernel
  have hBridge15 : (q11EdgeS005G037082F01LogP2 * (q11EdgeS005G037082F01LogY ^ 2)) = N3.frac (148377609569703456236467087515402226349503823645436978972827889169) (92406343622600789119789947947175837486371247441486107245712441627837771281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (92406343622600789119789947947175837486371247441486107245712441627837771281 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (92406343622600789119789947947175837486371247441486107245712441627837771281 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (148377609569703456236467087515402226349503823645436978972827889169 : Int) * 92406343622600789119789947947175837486371247441486107245712441627837771281 = (148377609569703456236467087515402226349503823645436978972827889169 : Int) * 92406343622600789119789947947175837486371247441486107245712441627837771281 := by decide +kernel
  have hBridge19 : (q11EdgeS005G037082F01LogP2 * (q11EdgeS005G037082F01LogY ^ 2)) = q11EdgeS005G037082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G037082F01LogY ^ 2) 2 q11EdgeS005G037082F01LogP2 q11EdgeS005G037082F01LogP3 q11EdgeS005G037082F01LogP2_exact hBridge19
theorem q11EdgeS005G037082F01LogP4_exact : (q11EdgeS005G037082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G037082F01LogP4 := by
  have hBridge1 : q11EdgeS005G037082F01LogP4 = N3.frac (785521048715755687824358844163166135619260448622518569059641393186663292382664582120641) (417768523227692041978377886188839625725791970652875467136798664566966474217378809231840577289602241) := by simp only [q11EdgeS005G037082F01LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G037082F01LogP3 = N3.frac (148377609569703456236467087515402226349503823645436978972827889169) (92406343622600789119789947947175837486371247441486107245712441627837771281) := by simp only [q11EdgeS005G037082F01LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G037082F01LogY = N3.frac (-72760341433) (2126262914119) := by simp only [q11EdgeS005G037082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2126262914119 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2126262914119 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4520993979957821969546161 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-72760341433 : Int) * (-72760341433 : Int) * (4520993979957821969546161 : Int) = (5294067285446736493489 : Int) * 2126262914119 * 2126262914119 := by decide +kernel
  have hBridge8 : (q11EdgeS005G037082F01LogY * q11EdgeS005G037082F01LogY) = N3.frac (5294067285446736493489) (4520993979957821969546161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G037082F01LogY ^ 2) = (q11EdgeS005G037082F01LogY * q11EdgeS005G037082F01LogY) := pow_two q11EdgeS005G037082F01LogY
  have hBridge10 : (q11EdgeS005G037082F01LogY ^ 2) = N3.frac (5294067285446736493489) (4520993979957821969546161) := hBridge9.trans hBridge8
  have hInt11 : (92406343622600789119789947947175837486371247441486107245712441627837771281 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4520993979957821969546161 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (417768523227692041978377886188839625725791970652875467136798664566966474217378809231840577289602241 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (148377609569703456236467087515402226349503823645436978972827889169 : Int) * (5294067285446736493489 : Int) * (417768523227692041978377886188839625725791970652875467136798664566966474217378809231840577289602241 : Int) = (785521048715755687824358844163166135619260448622518569059641393186663292382664582120641 : Int) * 92406343622600789119789947947175837486371247441486107245712441627837771281 * 4520993979957821969546161 := by decide +kernel
  have hBridge15 : (q11EdgeS005G037082F01LogP3 * (q11EdgeS005G037082F01LogY ^ 2)) = N3.frac (785521048715755687824358844163166135619260448622518569059641393186663292382664582120641) (417768523227692041978377886188839625725791970652875467136798664566966474217378809231840577289602241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (417768523227692041978377886188839625725791970652875467136798664566966474217378809231840577289602241 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (417768523227692041978377886188839625725791970652875467136798664566966474217378809231840577289602241 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (785521048715755687824358844163166135619260448622518569059641393186663292382664582120641 : Int) * 417768523227692041978377886188839625725791970652875467136798664566966474217378809231840577289602241 = (785521048715755687824358844163166135619260448622518569059641393186663292382664582120641 : Int) * 417768523227692041978377886188839625725791970652875467136798664566966474217378809231840577289602241 := by decide +kernel
  have hBridge19 : (q11EdgeS005G037082F01LogP3 * (q11EdgeS005G037082F01LogY ^ 2)) = q11EdgeS005G037082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G037082F01LogY ^ 2) 3 q11EdgeS005G037082F01LogP3 q11EdgeS005G037082F01LogP4 q11EdgeS005G037082F01LogP3_exact hBridge19
theorem q11EdgeS005G037082F01LogP5_exact : (q11EdgeS005G037082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G037082F01LogP5 := by
  have hBridge1 : q11EdgeS005G037082F01LogP5 = N3.frac (4158601286035894369828689625630092441962897790945597907152709699246830118613462960212224980716693643909006449) (1888728978528265237582800773034411280617324125164878644203430795771004479490631789829777346616530617928401722234498978546801) := by simp only [q11EdgeS005G037082F01LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G037082F01LogP4 = N3.frac (785521048715755687824358844163166135619260448622518569059641393186663292382664582120641) (417768523227692041978377886188839625725791970652875467136798664566966474217378809231840577289602241) := by simp only [q11EdgeS005G037082F01LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G037082F01LogY = N3.frac (-72760341433) (2126262914119) := by simp only [q11EdgeS005G037082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2126262914119 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2126262914119 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4520993979957821969546161 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-72760341433 : Int) * (-72760341433 : Int) * (4520993979957821969546161 : Int) = (5294067285446736493489 : Int) * 2126262914119 * 2126262914119 := by decide +kernel
  have hBridge8 : (q11EdgeS005G037082F01LogY * q11EdgeS005G037082F01LogY) = N3.frac (5294067285446736493489) (4520993979957821969546161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G037082F01LogY ^ 2) = (q11EdgeS005G037082F01LogY * q11EdgeS005G037082F01LogY) := pow_two q11EdgeS005G037082F01LogY
  have hBridge10 : (q11EdgeS005G037082F01LogY ^ 2) = N3.frac (5294067285446736493489) (4520993979957821969546161) := hBridge9.trans hBridge8
  have hInt11 : (417768523227692041978377886188839625725791970652875467136798664566966474217378809231840577289602241 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4520993979957821969546161 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1888728978528265237582800773034411280617324125164878644203430795771004479490631789829777346616530617928401722234498978546801 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (785521048715755687824358844163166135619260448622518569059641393186663292382664582120641 : Int) * (5294067285446736493489 : Int) * (1888728978528265237582800773034411280617324125164878644203430795771004479490631789829777346616530617928401722234498978546801 : Int) = (4158601286035894369828689625630092441962897790945597907152709699246830118613462960212224980716693643909006449 : Int) * 417768523227692041978377886188839625725791970652875467136798664566966474217378809231840577289602241 * 4520993979957821969546161 := by decide +kernel
  have hBridge15 : (q11EdgeS005G037082F01LogP4 * (q11EdgeS005G037082F01LogY ^ 2)) = N3.frac (4158601286035894369828689625630092441962897790945597907152709699246830118613462960212224980716693643909006449) (1888728978528265237582800773034411280617324125164878644203430795771004479490631789829777346616530617928401722234498978546801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1888728978528265237582800773034411280617324125164878644203430795771004479490631789829777346616530617928401722234498978546801 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1888728978528265237582800773034411280617324125164878644203430795771004479490631789829777346616530617928401722234498978546801 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (4158601286035894369828689625630092441962897790945597907152709699246830118613462960212224980716693643909006449 : Int) * 1888728978528265237582800773034411280617324125164878644203430795771004479490631789829777346616530617928401722234498978546801 = (4158601286035894369828689625630092441962897790945597907152709699246830118613462960212224980716693643909006449 : Int) * 1888728978528265237582800773034411280617324125164878644203430795771004479490631789829777346616530617928401722234498978546801 := by decide +kernel
  have hBridge19 : (q11EdgeS005G037082F01LogP4 * (q11EdgeS005G037082F01LogY ^ 2)) = q11EdgeS005G037082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G037082F01LogY ^ 2) 4 q11EdgeS005G037082F01LogP4 q11EdgeS005G037082F01LogP5 q11EdgeS005G037082F01LogP4_exact hBridge19
theorem q11EdgeS005G037082F01LogP6_exact : (q11EdgeS005G037082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G037082F01LogP6 := by
  have hBridge1 : q11EdgeS005G037082F01LogP6 = N3.frac (22015915021619354675368278153234436069507238018565285294385968500486770993990492489706649320904594984742256919110684509012147510561) (8538932341698173530579698648502905866866603743519802761219258752985045721116585659229041454475765407456515509133799725523770195088680889093268380961) := by simp only [q11EdgeS005G037082F01LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G037082F01LogP5 = N3.frac (4158601286035894369828689625630092441962897790945597907152709699246830118613462960212224980716693643909006449) (1888728978528265237582800773034411280617324125164878644203430795771004479490631789829777346616530617928401722234498978546801) := by simp only [q11EdgeS005G037082F01LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G037082F01LogY = N3.frac (-72760341433) (2126262914119) := by simp only [q11EdgeS005G037082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2126262914119 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2126262914119 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4520993979957821969546161 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-72760341433 : Int) * (-72760341433 : Int) * (4520993979957821969546161 : Int) = (5294067285446736493489 : Int) * 2126262914119 * 2126262914119 := by decide +kernel
  have hBridge8 : (q11EdgeS005G037082F01LogY * q11EdgeS005G037082F01LogY) = N3.frac (5294067285446736493489) (4520993979957821969546161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G037082F01LogY ^ 2) = (q11EdgeS005G037082F01LogY * q11EdgeS005G037082F01LogY) := pow_two q11EdgeS005G037082F01LogY
  have hBridge10 : (q11EdgeS005G037082F01LogY ^ 2) = N3.frac (5294067285446736493489) (4520993979957821969546161) := hBridge9.trans hBridge8
  have hInt11 : (1888728978528265237582800773034411280617324125164878644203430795771004479490631789829777346616530617928401722234498978546801 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4520993979957821969546161 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (8538932341698173530579698648502905866866603743519802761219258752985045721116585659229041454475765407456515509133799725523770195088680889093268380961 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (4158601286035894369828689625630092441962897790945597907152709699246830118613462960212224980716693643909006449 : Int) * (5294067285446736493489 : Int) * (8538932341698173530579698648502905866866603743519802761219258752985045721116585659229041454475765407456515509133799725523770195088680889093268380961 : Int) = (22015915021619354675368278153234436069507238018565285294385968500486770993990492489706649320904594984742256919110684509012147510561 : Int) * 1888728978528265237582800773034411280617324125164878644203430795771004479490631789829777346616530617928401722234498978546801 * 4520993979957821969546161 := by decide +kernel
  have hBridge15 : (q11EdgeS005G037082F01LogP5 * (q11EdgeS005G037082F01LogY ^ 2)) = N3.frac (22015915021619354675368278153234436069507238018565285294385968500486770993990492489706649320904594984742256919110684509012147510561) (8538932341698173530579698648502905866866603743519802761219258752985045721116585659229041454475765407456515509133799725523770195088680889093268380961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (8538932341698173530579698648502905866866603743519802761219258752985045721116585659229041454475765407456515509133799725523770195088680889093268380961 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (8538932341698173530579698648502905866866603743519802761219258752985045721116585659229041454475765407456515509133799725523770195088680889093268380961 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (22015915021619354675368278153234436069507238018565285294385968500486770993990492489706649320904594984742256919110684509012147510561 : Int) * 8538932341698173530579698648502905866866603743519802761219258752985045721116585659229041454475765407456515509133799725523770195088680889093268380961 = (22015915021619354675368278153234436069507238018565285294385968500486770993990492489706649320904594984742256919110684509012147510561 : Int) * 8538932341698173530579698648502905866866603743519802761219258752985045721116585659229041454475765407456515509133799725523770195088680889093268380961 := by decide +kernel
  have hBridge19 : (q11EdgeS005G037082F01LogP5 * (q11EdgeS005G037082F01LogY ^ 2)) = q11EdgeS005G037082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G037082F01LogY ^ 2) 5 q11EdgeS005G037082F01LogP5 q11EdgeS005G037082F01LogP6 q11EdgeS005G037082F01LogP5_exact hBridge19
def q11EdgeS005G037082F01LogPositive : QI := ⟨((686843804099 : Rat) / 1099511627776), ((686843804101 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G037082F01LogPositive_exact : logPos q11EdgeS005G037082F01LogArgument q11EdgeS005G037082F01LogK = q11EdgeS005G037082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G037082F01LogArgument q11EdgeS005G037082F01LogK q11EdgeS005G037082F01LogDown q11EdgeS005G037082F01LogUp q11EdgeS005G037082F01LogY q11EdgeS005G037082F01LogH0 q11EdgeS005G037082F01LogP6 q11EdgeS005G037082F01LogPositive
    q11EdgeS005G037082F01LogDown_exact q11EdgeS005G037082F01LogUp_exact q11EdgeS005G037082F01LogY_exact q11EdgeS005G037082F01LogH0_exact q11EdgeS005G037082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G037082F01LogDown = N3.frac (1026751286343) (1099511627776) := by simp only [q11EdgeS005G037082F01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G037082F01LogUp = N3.frac (128343910793) (137438953472) := by simp only [q11EdgeS005G037082F01LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G037082F01LogY = N3.frac (-72760341433) (2126262914119) := by simp only [q11EdgeS005G037082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G037082F01LogH0 = N3.frac (6547002214240052969042449869596921322573798990028939825617390486560378768693523928616682214604349181810066083265478964309190828) (6544445910600439048224404678564235087339028093696304502164887707346530521435039151760178506026278591121911967542538960664665465) := by simp only [q11EdgeS005G037082F01LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G037082F01LogP6 = N3.frac (22015915021619354675368278153234436069507238018565285294385968500486770993990492489706649320904594984742256919110684509012147510561) (8538932341698173530579698648502905866866603743519802761219258752985045721116585659229041454475765407456515509133799725523770195088680889093268380961) := by simp only [q11EdgeS005G037082F01LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (1026751286343 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G037082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2126262914119 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-72760341433 : Int) * 1 < (0 : Int) * 2126262914119 := by decide +kernel
  have hBridge16 : q11EdgeS005G037082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G037082F01LogY) = N3.frac (72760341433) (2126262914119) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-72760341433) (2126262914119))
  have hInt18 : (2126262914119 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (6544445910600439048224404678564235087339028093696304502164887707346530521435039151760178506026278591121911967542538960664665465 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (13915212633167462083718461464497927989735670355823913784954293680863034831470642940576455038443062919951818221701979833598945104765160200335 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-72760341433 : Int) * (6547002214240052969042449869596921322573798990028939825617390486560378768693523928616682214604349181810066083265478964309190828 : Int) * (13915212633167462083718461464497927989735670355823913784954293680863034831470642940576455038443062919951818221701979833598945104765160200335 : Int) = (-476362116470713268651534031582658321516107544854416224262932811824619156979944932382105317314271025475254601174689257025415945625231976524 : Int) * 2126262914119 * 6544445910600439048224404678564235087339028093696304502164887707346530521435039151760178506026278591121911967542538960664665465 := by decide +kernel
  have hBridge22 : (q11EdgeS005G037082F01LogY * q11EdgeS005G037082F01LogH0) = N3.frac (-476362116470713268651534031582658321516107544854416224262932811824619156979944932382105317314271025475254601174689257025415945625231976524) (13915212633167462083718461464497927989735670355823913784954293680863034831470642940576455038443062919951818221701979833598945104765160200335) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (13915212633167462083718461464497927989735670355823913784954293680863034831470642940576455038443062919951818221701979833598945104765160200335 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (13915212633167462083718461464497927989735670355823913784954293680863034831470642940576455038443062919951818221701979833598945104765160200335 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-476362116470713268651534031582658321516107544854416224262932811824619156979944932382105317314271025475254601174689257025415945625231976524 : Int) * (13915212633167462083718461464497927989735670355823913784954293680863034831470642940576455038443062919951818221701979833598945104765160200335 : Int) = (-952724232941426537303068063165316643032215089708832448525865623649238313959889864764210634628542050950509202349378514050831891250463953048 : Int) * 1 * 13915212633167462083718461464497927989735670355823913784954293680863034831470642940576455038443062919951818221701979833598945104765160200335 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G037082F01LogY * q11EdgeS005G037082F01LogH0)) = N3.frac (-952724232941426537303068063165316643032215089708832448525865623649238313959889864764210634628542050950509202349378514050831891250463953048) (13915212633167462083718461464497927989735670355823913784954293680863034831470642940576455038443062919951818221701979833598945104765160200335) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2126262914119 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (8538932341698173530579698648502905866866603743519802761219258752985045721116585659229041454475765407456515509133799725523770195088680889093268380961 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (18156015164324135108270140807746634505123326723136850281254163837627081305009803198335826369868695230721504078224351965871493958612935768875116671288296917688359 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (72760341433 : Int) * (22015915021619354675368278153234436069507238018565285294385968500486770993990492489706649320904594984742256919110684509012147510561 : Int) * (18156015164324135108270140807746634505123326723136850281254163837627081305009803198335826369868695230721504078224351965871493958612935768875116671288296917688359 : Int) = (1601885493932937822740920793446652261710557158295608550820576986179800484222429024706878042599415915508426038937500067594067818412979333373913 : Int) * 2126262914119 * 8538932341698173530579698648502905866866603743519802761219258752985045721116585659229041454475765407456515509133799725523770195088680889093268380961 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G037082F01LogY) * q11EdgeS005G037082F01LogP6) = N3.frac (1601885493932937822740920793446652261710557158295608550820576986179800484222429024706878042599415915508426038937500067594067818412979333373913) (18156015164324135108270140807746634505123326723136850281254163837627081305009803198335826369868695230721504078224351965871493958612935768875116671288296917688359) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2126262914119 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (2126262914119 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (4520993979957821969546161 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-72760341433 : Int) * (-72760341433 : Int) * (4520993979957821969546161 : Int) = (5294067285446736493489 : Int) * 2126262914119 * 2126262914119 := by decide +kernel
  have hBridge37 : (q11EdgeS005G037082F01LogY * q11EdgeS005G037082F01LogY) = N3.frac (5294067285446736493489) (4520993979957821969546161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G037082F01LogY ^ 2) = (q11EdgeS005G037082F01LogY * q11EdgeS005G037082F01LogY) := pow_two q11EdgeS005G037082F01LogY
  have hBridge39 : (q11EdgeS005G037082F01LogY ^ 2) = N3.frac (5294067285446736493489) (4520993979957821969546161) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (4520993979957821969546161 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (4520993979957821969546161 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 4520993979957821969546161 - (5294067285446736493489 : Int) * 1) * (4520993979957821969546161 : Int) = (4515699912672375233052672 : Int) * 1 * 4520993979957821969546161 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G037082F01LogY ^ 2)) = N3.frac (4515699912672375233052672) (4520993979957821969546161) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (18156015164324135108270140807746634505123326723136850281254163837627081305009803198335826369868695230721504078224351965871493958612935768875116671288296917688359 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (4520993979957821969546161 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (18134754537492594848460101297079869305598452493918855409292163078155230813110170389610426059694781142969728720288820767826478375016376139245214864952601102778368 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (4515699912672375233052672 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1601885493932937822740920793446652261710557158295608550820576986179800484222429024706878042599415915508426038937500067594067818412979333373913 : Int) * 4520993979957821969546161 * (18134754537492594848460101297079869305598452493918855409292163078155230813110170389610426059694781142969728720288820767826478375016376139245214864952601102778368 : Int) = (1601885493932937822740920793446652261710557158295608550820576986179800484222429024706878042599415915508426038937500067594067818412979333373913 : Int) * 18156015164324135108270140807746634505123326723136850281254163837627081305009803198335826369868695230721504078224351965871493958612935768875116671288296917688359 * (4515699912672375233052672 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G037082F01LogY) * q11EdgeS005G037082F01LogP6) / ((1 : Rat) - (q11EdgeS005G037082F01LogY ^ 2))) = N3.frac (1601885493932937822740920793446652261710557158295608550820576986179800484222429024706878042599415915508426038937500067594067818412979333373913) (18134754537492594848460101297079869305598452493918855409292163078155230813110170389610426059694781142969728720288820767826478375016376139245214864952601102778368) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (18134754537492594848460101297079869305598452493918855409292163078155230813110170389610426059694781142969728720288820767826478375016376139245214864952601102778368 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (9067377268746297424230050648539934652799226246959427704646081539077615406555085194805213029847390571484864360144410383913239187508188069622607432476300551389184 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (1601885493932937822740920793446652261710557158295608550820576986179800484222429024706878042599415915508426038937500067594067818412979333373913 : Int) * (9067377268746297424230050648539934652799226246959427704646081539077615406555085194805213029847390571484864360144410383913239187508188069622607432476300551389184 : Int) = (1601885493932937822740920793446652261710557158295608550820576986179800484222429024706878042599415915508426038937500067594067818412979333373913 : Int) * 1 * 18134754537492594848460101297079869305598452493918855409292163078155230813110170389610426059694781142969728720288820767826478375016376139245214864952601102778368 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G037082F01LogY) * q11EdgeS005G037082F01LogP6) / ((1 : Rat) - (q11EdgeS005G037082F01LogY ^ 2)))) = N3.frac (1601885493932937822740920793446652261710557158295608550820576986179800484222429024706878042599415915508426038937500067594067818412979333373913) (9067377268746297424230050648539934652799226246959427704646081539077615406555085194805213029847390571484864360144410383913239187508188069622607432476300551389184) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS005G037082F01LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS005G037082F01LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS005G037082F01LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G037082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((128343910793 : Int) * 1099511627776 - (1026751286343 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := by decide +kernel
  have hBridge71 : (q11EdgeS005G037082F01LogUp - q11EdgeS005G037082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1026751286343 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1026751286343 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 1099511627776 * (1026751286343 : Int) = (1 : Int) * 1099511627776 * (1026751286343 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G037082F01LogUp - q11EdgeS005G037082F01LogDown) / q11EdgeS005G037082F01LogDown) = N3.frac (1) (1026751286343) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (13915212633167462083718461464497927989735670355823913784954293680863034831470642940576455038443062919951818221701979833598945104765160200335 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (9067377268746297424230050648539934652799226246959427704646081539077615406555085194805213029847390571484864360144410383913239187508188069622607432476300551389184 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (10472820745401973524985708499063624523983106315238138998866224177634645794571123400000021049473736110065018335966793993419791261571957220414111584510127136854507520 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-952724232941426537303068063165316643032215089708832448525865623649238313959889864764210634628542050950509202349378514050831891250463953048 : Int) * 9067377268746297424230050648539934652799226246959427704646081539077615406555085194805213029847390571484864360144410383913239187508188069622607432476300551389184 - (1601885493932937822740920793446652261710557158295608550820576986179800484222429024706878042599415915508426038937500067594067818412979333373913 : Int) * 13915212633167462083718461464497927989735670355823913784954293680863034831470642940576455038443062919951818221701979833598945104765160200335) * (10472820745401973524985708499063624523983106315238138998866224177634645794571123400000021049473736110065018335966793993419791261571957220414111584510127136854507520 : Int) = (-717036122582409250818985912881652386190959314791525662126006997727656809726483810636936000025179094643413848187255351155566255196609573830060415423773546300026891 : Int) * 13915212633167462083718461464497927989735670355823913784954293680863034831470642940576455038443062919951818221701979833598945104765160200335 * 9067377268746297424230050648539934652799226246959427704646081539077615406555085194805213029847390571484864360144410383913239187508188069622607432476300551389184 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G037082F01LogY * q11EdgeS005G037082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS005G037082F01LogY) * q11EdgeS005G037082F01LogP6) / ((1 : Rat) - (q11EdgeS005G037082F01LogY ^ 2))))) = N3.frac (-717036122582409250818985912881652386190959314791525662126006997727656809726483810636936000025179094643413848187255351155566255196609573830060415423773546300026891) (10472820745401973524985708499063624523983106315238138998866224177634645794571123400000021049473736110065018335966793993419791261571957220414111584510127136854507520) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G037082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (10472820745401973524985708499063624523983106315238138998866224177634645794571123400000021049473736110065018335966793993419791261571957220414111584510127136854507520 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (998766016521642067431040620714533283613501197360814952742216508639778689820396747589113335559247599607946237179450415937403799206920358697329672289860452352000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-717036122582409250818985912881652386190959314791525662126006997727656809726483810636936000025179094643413848187255351155566255196609573830060415423773546300026891 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 10472820745401973524985708499063624523983106315238138998866224177634645794571123400000021049473736110065018335966793993419791261571957220414111584510127136854507520) * (998766016521642067431040620714533283613501197360814952742216508639778689820396747589113335559247599607946237179450415937403799206920358697329672289860452352000000000000000000000 : Int) = (623909954986827232094993793395700103683273418818207856784149739456846189729258326923886881006668321463242288513353647150517038005216314364727194707853292476066241339950477351909 : Int) * 10472820745401973524985708499063624523983106315238138998866224177634645794571123400000021049473736110065018335966793993419791261571957220414111584510127136854507520 * 1000000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G037082F01LogY * q11EdgeS005G037082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS005G037082F01LogY) * q11EdgeS005G037082F01LogP6) / ((1 : Rat) - (q11EdgeS005G037082F01LogY ^ 2))))) + ((q11EdgeS005G037082F01LogK : Rat) * L2.lo)) = N3.frac (623909954986827232094993793395700103683273418818207856784149739456846189729258326923886881006668321463242288513353647150517038005216314364727194707853292476066241339950477351909) (998766016521642067431040620714533283613501197360814952742216508639778689820396747589113335559247599607946237179450415937403799206920358697329672289860452352000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (13915212633167462083718461464497927989735670355823913784954293680863034831470642940576455038443062919951818221701979833598945104765160200335 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (9067377268746297424230050648539934652799226246959427704646081539077615406555085194805213029847390571484864360144410383913239187508188069622607432476300551389184 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (10472820745401973524985708499063624523983106315238138998866224177634645794571123400000021049473736110065018335966793993419791261571957220414111584510127136854507520 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-952724232941426537303068063165316643032215089708832448525865623649238313959889864764210634628542050950509202349378514050831891250463953048 : Int) * 9067377268746297424230050648539934652799226246959427704646081539077615406555085194805213029847390571484864360144410383913239187508188069622607432476300551389184 + (1601885493932937822740920793446652261710557158295608550820576986179800484222429024706878042599415915508426038937500067594067818412979333373913 : Int) * 13915212633167462083718461464497927989735670355823913784954293680863034831470642940576455038443062919951818221701979833598945104765160200335) * (10472820745401973524985708499063624523983106315238138998866224177634645794571123400000021049473736110065018335966793993419791261571957220414111584510127136854507520 : Int) = (-717036122582409247118630421896566015659432281929758937574619962064801057330950972561596881471368047570525569782604586331102105250984417687763754889791286206287861 : Int) * 13915212633167462083718461464497927989735670355823913784954293680863034831470642940576455038443062919951818221701979833598945104765160200335 * 9067377268746297424230050648539934652799226246959427704646081539077615406555085194805213029847390571484864360144410383913239187508188069622607432476300551389184 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G037082F01LogY * q11EdgeS005G037082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS005G037082F01LogY) * q11EdgeS005G037082F01LogP6) / ((1 : Rat) - (q11EdgeS005G037082F01LogY ^ 2))))) = N3.frac (-717036122582409247118630421896566015659432281929758937574619962064801057330950972561596881471368047570525569782604586331102105250984417687763754889791286206287861) (10472820745401973524985708499063624523983106315238138998866224177634645794571123400000021049473736110065018335966793993419791261571957220414111584510127136854507520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (10472820745401973524985708499063624523983106315238138998866224177634645794571123400000021049473736110065018335966793993419791261571957220414111584510127136854507520 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (1026751286343 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (10472820745401973524985708499063624523983106315238138998866224177634645794571123400000021049473736110065018335966793993419791261571957220414111584510127136854507520 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-717036122582409247118630421896566015659432281929758937574619962064801057330950972561596881471368047570525569782604586331102105250984417687763754889791286206287861 : Int) * 1026751286343 + (1 : Int) * 10472820745401973524985708499063624523983106315238138998866224177634645794571123400000021049473736110065018335966793993419791261571957220414111584510127136854507520) * (10472820745401973524985708499063624523983106315238138998866224177634645794571123400000021049473736110065018335966793993419791261571957220414111584510127136854507520 : Int) = (-717036122572209288389868344961587318091610651504043272019351628353252936889080261836225099837001046691126763937396978837479170920316216522099216125735455465951221 : Int) * 10472820745401973524985708499063624523983106315238138998866224177634645794571123400000021049473736110065018335966793993419791261571957220414111584510127136854507520 * 1026751286343 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G037082F01LogY * q11EdgeS005G037082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS005G037082F01LogY) * q11EdgeS005G037082F01LogP6) / ((1 : Rat) - (q11EdgeS005G037082F01LogY ^ 2))))) + ((q11EdgeS005G037082F01LogUp - q11EdgeS005G037082F01LogDown) / q11EdgeS005G037082F01LogDown)) = N3.frac (-717036122572209288389868344961587318091610651504043272019351628353252936889080261836225099837001046691126763937396978837479170920316216522099216125735455465951221) (10472820745401973524985708499063624523983106315238138998866224177634645794571123400000021049473736110065018335966793993419791261571957220414111584510127136854507520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G037082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (10472820745401973524985708499063624523983106315238138998866224177634645794571123400000021049473736110065018335966793993419791261571957220414111584510127136854507520 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (998766016521642067431040620714533283613501197360814952742216508639778689820396747589113335559247599607946237179450415937403799206920358697329672289860452352000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-717036122572209288389868344961587318091610651504043272019351628353252936889080261836225099837001046691126763937396978837479170920316216522099216125735455465951221 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 10472820745401973524985708499063624523983106315238138998866224177634645794571123400000021049473736110065018335966793993419791261571957220414111584510127136854507520) * (998766016521642067431040620714533283613501197360814952742216508639778689820396747589113335559247599607946237179450415937403799206920358697329672289860452352000000000000000000000 : Int) = (623909954987799976315688372392879806596971078481078837488518185395876075196431881628395237671588095647687393617736363179507984070380894833990365957205752198059666860323833898011 : Int) * 10472820745401973524985708499063624523983106315238138998866224177634645794571123400000021049473736110065018335966793993419791261571957220414111584510127136854507520 * 500000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G037082F01LogY * q11EdgeS005G037082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS005G037082F01LogY) * q11EdgeS005G037082F01LogP6) / ((1 : Rat) - (q11EdgeS005G037082F01LogY ^ 2))))) + ((q11EdgeS005G037082F01LogUp - q11EdgeS005G037082F01LogDown) / q11EdgeS005G037082F01LogDown)) + ((q11EdgeS005G037082F01LogK : Rat) * L2.hi)) = N3.frac (623909954987799976315688372392879806596971078481078837488518185395876075196431881628395237671588095647687393617736363179507984070380894833990365957205752198059666860323833898011) (998766016521642067431040620714533283613501197360814952742216508639778689820396747589113335559247599607946237179450415937403799206920358697329672289860452352000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (998766016521642067431040620714533283613501197360814952742216508639778689820396747589113335559247599607946237179450415937403799206920358697329672289860452352000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (686843804099 : Int) * 998766016521642067431040620714533283613501197360814952742216508639778689820396747589113335559247599607946237179450415937403799206920358697329672289860452352000000000000000000000 ≤ (623909954986827232094993793395700103683273418818207856784149739456846189729258326923886881006668321463242288513353647150517038005216314364727194707853292476066241339950477351909 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (623909954986827232094993793395700103683273418818207856784149739456846189729258326923886881006668321463242288513353647150517038005216314364727194707853292476066241339950477351909 : Int) * 1099511627776 < ((686843804099 : Int)+1) * 998766016521642067431040620714533283613501197360814952742216508639778689820396747589113335559247599607946237179450415937403799206920358697329672289860452352000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G037082F01LogY * q11EdgeS005G037082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS005G037082F01LogY) * q11EdgeS005G037082F01LogP6) / ((1 : Rat) - (q11EdgeS005G037082F01LogY ^ 2))))) + ((q11EdgeS005G037082F01LogK : Rat) * L2.lo))) = N3.frac (686843804099) 1099511627776 := root129_rdn_cert (686843804099 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (998766016521642067431040620714533283613501197360814952742216508639778689820396747589113335559247599607946237179450415937403799206920358697329672289860452352000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((686843804101 : Int)-1) * 998766016521642067431040620714533283613501197360814952742216508639778689820396747589113335559247599607946237179450415937403799206920358697329672289860452352000000000000000000000 < (623909954987799976315688372392879806596971078481078837488518185395876075196431881628395237671588095647687393617736363179507984070380894833990365957205752198059666860323833898011 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (623909954987799976315688372392879806596971078481078837488518185395876075196431881628395237671588095647687393617736363179507984070380894833990365957205752198059666860323833898011 : Int) * 1099511627776 ≤ (686843804101 : Int) * 998766016521642067431040620714533283613501197360814952742216508639778689820396747589113335559247599607946237179450415937403799206920358697329672289860452352000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G037082F01LogY * q11EdgeS005G037082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS005G037082F01LogY) * q11EdgeS005G037082F01LogP6) / ((1 : Rat) - (q11EdgeS005G037082F01LogY ^ 2))))) + ((q11EdgeS005G037082F01LogUp - q11EdgeS005G037082F01LogDown) / q11EdgeS005G037082F01LogDown)) + ((q11EdgeS005G037082F01LogK : Rat) * L2.hi))) = N3.frac (686843804101) 1099511627776 := root129_rup_cert (686843804101 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G037082F01LogPositive.lo = N3.frac (686843804099) (1099511627776) := by simp only [q11EdgeS005G037082F01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G037082F01LogPositive.hi = N3.frac (686843804101) (1099511627776) := by simp only [q11EdgeS005G037082F01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (686843804099 : Int) * 1099511627776 = (686843804099 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G037082F01LogY * q11EdgeS005G037082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS005G037082F01LogY) * q11EdgeS005G037082F01LogP6) / ((1 : Rat) - (q11EdgeS005G037082F01LogY ^ 2))))) + ((q11EdgeS005G037082F01LogK : Rat) * L2.lo))) = q11EdgeS005G037082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (686843804101 : Int) * 1099511627776 = (686843804101 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G037082F01LogY * q11EdgeS005G037082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS005G037082F01LogY) * q11EdgeS005G037082F01LogP6) / ((1 : Rat) - (q11EdgeS005G037082F01LogY ^ 2))))) + ((q11EdgeS005G037082F01LogUp - q11EdgeS005G037082F01LogDown) / q11EdgeS005G037082F01LogDown)) + ((q11EdgeS005G037082F01LogK : Rat) * L2.hi))) = q11EdgeS005G037082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G037082F01LogValue : QI := ⟨((686843804099 : Rat) / 1099511627776), ((686843804101 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G037082F01LogValue_exact : logI q11EdgeS005G037082F01LogArgument = q11EdgeS005G037082F01LogValue := by
  refine q11LogI082_exact q11EdgeS005G037082F01LogArgument q11EdgeS005G037082F01LogK q11EdgeS005G037082F01LogPositive q11EdgeS005G037082F01LogValue q11EdgeS005G037082F01LogK_exact q11EdgeS005G037082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G037082F01LogArgument = N3.frac (1289929646455298622349505186882736376888201) (690670011401458990954349657763480025000000) := by simp only [q11EdgeS005G037082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (690670011401458990954349657763480025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 690670011401458990954349657763480025000000 < (1289929646455298622349505186882736376888201 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G037082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G037082F01LogPositive.lo = N3.frac (686843804099) (1099511627776) := by simp only [q11EdgeS005G037082F01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G037082F01LogPositive.hi = N3.frac (686843804101) (1099511627776) := by simp only [q11EdgeS005G037082F01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G037082F01LogValue.lo = N3.frac (686843804099) (1099511627776) := by simp only [q11EdgeS005G037082F01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G037082F01LogValue.hi = N3.frac (686843804101) (1099511627776) := by simp only [q11EdgeS005G037082F01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (686843804099 : Int) * 1099511627776 = (686843804099 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G037082F01LogPositive.lo = q11EdgeS005G037082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (686843804101 : Int) * 1099511627776 = (686843804101 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G037082F01LogPositive.hi = q11EdgeS005G037082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G037082F01AtanMagnitude : Rat := ((1129761705555448617149 : Rat) / 116482338213750000000)
def q11EdgeS005G037082F01AtanReduced : Rat := ((116482338213750000000 : Rat) / 1129761705555448617149)
def q11EdgeS005G037082F01AtanRatio : Rat := ((116482338213750000000 : Rat) / 1129761705555448617149)
def q11EdgeS005G037082F01AtanDown : Rat := ((113363450599 : Rat) / 1099511627776)
def q11EdgeS005G037082F01AtanUp : Rat := ((14170431325 : Rat) / 137438953472)
def q11EdgeS005G037082F01AtanIndex : Nat := 0
theorem q11EdgeS005G037082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G037082F01AtanArgument = q11EdgeS005G037082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS005G037082F01AtanArgument = N3.frac (1129761705555448617149) (116482338213750000000) := by simp only [q11EdgeS005G037082F01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (116482338213750000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 116482338213750000000 ≤ (1129761705555448617149 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G037082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G037082F01AtanMagnitude = N3.frac (1129761705555448617149) (116482338213750000000) := by simp only [q11EdgeS005G037082F01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (116482338213750000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (116482338213750000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1129761705555448617149 : Int) * 116482338213750000000 = (1129761705555448617149 : Int) * 116482338213750000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G037082F01AtanArgument = q11EdgeS005G037082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G037082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS005G037082F01AtanMagnitude = q11EdgeS005G037082F01AtanReduced := by
  have hBridge1 : q11EdgeS005G037082F01AtanMagnitude = N3.frac (1129761705555448617149) (116482338213750000000) := by simp only [q11EdgeS005G037082F01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (116482338213750000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 116482338213750000000 < (1129761705555448617149 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G037082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (116482338213750000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1129761705555448617149 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1129761705555448617149 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 116482338213750000000 * (1129761705555448617149 : Int) = (116482338213750000000 : Int) * 1 * (1129761705555448617149 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G037082F01AtanMagnitude) = N3.frac (116482338213750000000) (1129761705555448617149) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G037082F01AtanReduced = N3.frac (116482338213750000000) (1129761705555448617149) := by simp only [q11EdgeS005G037082F01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (1129761705555448617149 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1129761705555448617149 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (116482338213750000000 : Int) * 1129761705555448617149 = (116482338213750000000 : Int) * 1129761705555448617149 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G037082F01AtanMagnitude) = q11EdgeS005G037082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G037082F01AtanIndex_exact : atIdx q11EdgeS005G037082F01AtanReduced = q11EdgeS005G037082F01AtanIndex := by
  have hBridge1 : q11EdgeS005G037082F01AtanReduced = N3.frac (116482338213750000000) (1129761705555448617149) := by simp only [q11EdgeS005G037082F01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (1129761705555448617149 : Int) := by decide +kernel
  have hInt11 : 0 < (8 : Int) := by decide +kernel
  have hInt12 : (116482338213750000000 : Int) * 8 < (1 : Int) * 1129761705555448617149 := by decide +kernel
  have hBridge13 : q11EdgeS005G037082F01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS005G037082F01AtanIndex]
theorem q11EdgeS005G037082F01AtanRatio_exact : (q11EdgeS005G037082F01AtanReduced - (q11EdgeS005G037082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS005G037082F01AtanReduced * ((q11EdgeS005G037082F01AtanIndex : Rat) / 4)) = q11EdgeS005G037082F01AtanRatio := by
  have hBridge1 : q11EdgeS005G037082F01AtanReduced = N3.frac (116482338213750000000) (1129761705555448617149) := by simp only [q11EdgeS005G037082F01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS005G037082F01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS005G037082F01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS005G037082F01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G037082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1129761705555448617149 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1129761705555448617149 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((116482338213750000000 : Int) * 1 - (0 : Int) * 1129761705555448617149) * (1129761705555448617149 : Int) = (116482338213750000000 : Int) * 1129761705555448617149 * 1 := by decide +kernel
  have hBridge16 : (q11EdgeS005G037082F01AtanReduced - ((q11EdgeS005G037082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (116482338213750000000) (1129761705555448617149) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1129761705555448617149 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (116482338213750000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1129761705555448617149 * 1 := by decide +kernel
  have hBridge22 : (q11EdgeS005G037082F01AtanReduced * ((q11EdgeS005G037082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G037082F01AtanReduced * ((q11EdgeS005G037082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1129761705555448617149 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1129761705555448617149 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (116482338213750000000 : Int) * 1 * (1129761705555448617149 : Int) = (116482338213750000000 : Int) * 1129761705555448617149 * (1 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G037082F01AtanReduced - ((q11EdgeS005G037082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G037082F01AtanReduced * ((q11EdgeS005G037082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (116482338213750000000) (1129761705555448617149) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G037082F01AtanRatio = N3.frac (116482338213750000000) (1129761705555448617149) := by simp only [q11EdgeS005G037082F01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (1129761705555448617149 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (1129761705555448617149 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (116482338213750000000 : Int) * 1129761705555448617149 = (116482338213750000000 : Int) * 1129761705555448617149 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G037082F01AtanReduced - ((q11EdgeS005G037082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G037082F01AtanReduced * ((q11EdgeS005G037082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G037082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G037082F01AtanDown_exact : rdn q11EdgeS005G037082F01AtanRatio = q11EdgeS005G037082F01AtanDown := by
  have hBridge1 : q11EdgeS005G037082F01AtanRatio = N3.frac (116482338213750000000) (1129761705555448617149) := by simp only [q11EdgeS005G037082F01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1129761705555448617149 : Nat) := by decide +kernel
  have hInt3 : (113363450599 : Int) * 1129761705555448617149 ≤ (116482338213750000000 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (116482338213750000000 : Int) * 1099511627776 < ((113363450599 : Int)+1) * 1129761705555448617149 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G037082F01AtanRatio) = N3.frac (113363450599) 1099511627776 := root129_rdn_cert (113363450599 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G037082F01AtanDown = N3.frac (113363450599) (1099511627776) := by simp only [q11EdgeS005G037082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (113363450599 : Int) * 1099511627776 = (113363450599 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G037082F01AtanRatio) = q11EdgeS005G037082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G037082F01AtanUp_exact : rup q11EdgeS005G037082F01AtanRatio = q11EdgeS005G037082F01AtanUp := by
  have hBridge1 : q11EdgeS005G037082F01AtanRatio = N3.frac (116482338213750000000) (1129761705555448617149) := by simp only [q11EdgeS005G037082F01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1129761705555448617149 : Nat) := by decide +kernel
  have hInt3 : ((113363450600 : Int)-1) * 1129761705555448617149 < (116482338213750000000 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (116482338213750000000 : Int) * 1099511627776 ≤ (113363450600 : Int) * 1129761705555448617149 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G037082F01AtanRatio) = N3.frac (113363450600) 1099511627776 := root129_rup_cert (113363450600 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G037082F01AtanUp = N3.frac (14170431325) (137438953472) := by simp only [q11EdgeS005G037082F01AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (113363450600 : Int) * 137438953472 = (14170431325 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G037082F01AtanRatio) = q11EdgeS005G037082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G037082F01AtanH0 : Rat := ((1273713085899796857987777756256465995826313199293175508112434293778130668088920680944170516623590561423745588099121715879779 : Rat) / (495 * 2 ^ 400))
def q11EdgeS005G037082F01AtanH1 : Rat := ((350206872684497777426536320040114746414057478487074282075117503695346402024668155897161295068130541 : Rat) / (495 * 2 ^ 320))
def q11EdgeS005G037082F01AtanH2 : Rat := ((173600578550297394708258046683411775597944889364598036378554110301359823299 : Rat) / (495 * 2 ^ 240))
def q11EdgeS005G037082F01AtanH3 : Rat := ((143502776819854527323082106397596397930986824650335 : Rat) / (693 * 2 ^ 160))
def q11EdgeS005G037082F01AtanH4 : Rat := ((13182522568375513700638727 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G037082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G037082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G037082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G037082F01AtanP1 : Rat := ((12851271931711913458801 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G037082F01AtanP2 : Rat := ((165155190262806455662287653202284003124357601 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G037082F01AtanP3 : Rat := ((2122454261000945319677285112882145528809808328515171241259104696401 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G037082F01AtanP4 : Rat := ((27276236870743800305330619536328612035275995555029874920498653318016021682978418926475201 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G037082F01AtanP5 : Rat := ((350534337299715396089891204162955287873091068581409167652475219896657917242039316632032882704268452655261694001 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G037082F01AtanP6 : Rat := ((4504812090041068916554122759126443799318916288890704538047380057121056731907113594675746665552721475215329512110798050979054382352801 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G037082F01AtanH6_exact : hsum (-q11EdgeS005G037082F01AtanDown ^ 2) 6 0 = q11EdgeS005G037082F01AtanH6 := by
  have hBridge1 : q11EdgeS005G037082F01AtanDown = N3.frac (113363450599) (1099511627776) := by simp only [q11EdgeS005G037082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (113363450599 : Int) * (113363450599 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12851271931711913458801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G037082F01AtanDown * q11EdgeS005G037082F01AtanDown) = N3.frac (12851271931711913458801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082F01AtanDown ^ 2) = (q11EdgeS005G037082F01AtanDown * q11EdgeS005G037082F01AtanDown) := pow_two q11EdgeS005G037082F01AtanDown
  have hBridge8 : (q11EdgeS005G037082F01AtanDown ^ 2) = N3.frac (12851271931711913458801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G037082F01AtanDown ^ 2)) = N3.frac (-12851271931711913458801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12851271931711913458801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G037082F01AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G037082F01AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G037082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G037082F01AtanH5_exact : hsum (-q11EdgeS005G037082F01AtanDown ^ 2) 5 1 = q11EdgeS005G037082F01AtanH5 := by
  have hBridge1 : q11EdgeS005G037082F01AtanDown = N3.frac (113363450599) (1099511627776) := by simp only [q11EdgeS005G037082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (113363450599 : Int) * (113363450599 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12851271931711913458801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G037082F01AtanDown * q11EdgeS005G037082F01AtanDown) = N3.frac (12851271931711913458801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082F01AtanDown ^ 2) = (q11EdgeS005G037082F01AtanDown * q11EdgeS005G037082F01AtanDown) := pow_two q11EdgeS005G037082F01AtanDown
  have hBridge8 : (q11EdgeS005G037082F01AtanDown ^ 2) = N3.frac (12851271931711913458801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G037082F01AtanDown ^ 2)) = N3.frac (-12851271931711913458801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12851271931711913458801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G037082F01AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G037082F01AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G037082F01AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G037082F01AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-12851271931711913458801 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G037082F01AtanDown ^ 2)) * q11EdgeS005G037082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G037082F01AtanDown ^ 2)) * q11EdgeS005G037082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G037082F01AtanDown ^ 2)) * q11EdgeS005G037082F01AtanH6)) = q11EdgeS005G037082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G037082F01AtanDown ^ 2) 5 0 q11EdgeS005G037082F01AtanH6 q11EdgeS005G037082F01AtanH5 q11EdgeS005G037082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_5ed2e5a9e8c1de03 : q11EdgeS005G037082F01AtanH4 = N3.frac (13182522568375513700638727) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G037082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082F01AtanH4_exact : hsum (-q11EdgeS005G037082F01AtanDown ^ 2) 4 2 = q11EdgeS005G037082F01AtanH4 := by
  have hBridge1 : q11EdgeS005G037082F01AtanDown = N3.frac (113363450599) (1099511627776) := by simp only [q11EdgeS005G037082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (113363450599 : Int) * (113363450599 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12851271931711913458801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G037082F01AtanDown * q11EdgeS005G037082F01AtanDown) = N3.frac (12851271931711913458801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082F01AtanDown ^ 2) = (q11EdgeS005G037082F01AtanDown * q11EdgeS005G037082F01AtanDown) := pow_two q11EdgeS005G037082F01AtanDown
  have hBridge8 : (q11EdgeS005G037082F01AtanDown ^ 2) = N3.frac (12851271931711913458801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G037082F01AtanDown ^ 2)) = N3.frac (-12851271931711913458801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12851271931711913458801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G037082F01AtanH4 = N3.frac (13182522568375513700638727) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5ed2e5a9e8c1de03
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G037082F01AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G037082F01AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-12851271931711913458801 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-12851271931711913458801 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G037082F01AtanDown ^ 2)) * q11EdgeS005G037082F01AtanH5) = N3.frac (-12851271931711913458801) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-12851271931711913458801 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13182522568375513700638727 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G037082F01AtanDown ^ 2)) * q11EdgeS005G037082F01AtanH5)) = N3.frac (13182522568375513700638727) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13182522568375513700638727 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13182522568375513700638727 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G037082F01AtanDown ^ 2)) * q11EdgeS005G037082F01AtanH5)) = q11EdgeS005G037082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G037082F01AtanDown ^ 2) 4 1 q11EdgeS005G037082F01AtanH5 q11EdgeS005G037082F01AtanH4 q11EdgeS005G037082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_5c81bb9798db8395 : q11EdgeS005G037082F01AtanH3 = N3.frac (143502776819854527323082106397596397930986824650335) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G037082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082F01AtanH3_exact : hsum (-q11EdgeS005G037082F01AtanDown ^ 2) 3 3 = q11EdgeS005G037082F01AtanH3 := by
  have hBridge1 : q11EdgeS005G037082F01AtanDown = N3.frac (113363450599) (1099511627776) := by simp only [q11EdgeS005G037082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (113363450599 : Int) * (113363450599 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12851271931711913458801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G037082F01AtanDown * q11EdgeS005G037082F01AtanDown) = N3.frac (12851271931711913458801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082F01AtanDown ^ 2) = (q11EdgeS005G037082F01AtanDown * q11EdgeS005G037082F01AtanDown) := pow_two q11EdgeS005G037082F01AtanDown
  have hBridge8 : (q11EdgeS005G037082F01AtanDown ^ 2) = N3.frac (12851271931711913458801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G037082F01AtanDown ^ 2)) = N3.frac (-12851271931711913458801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12851271931711913458801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G037082F01AtanH3 = N3.frac (143502776819854527323082106397596397930986824650335) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5c81bb9798db8395
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G037082F01AtanH4 = N3.frac (13182522568375513700638727) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5ed2e5a9e8c1de03
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-12851271931711913458801 : Int) * (13182522568375513700638727 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-169412182272123082726098863045088716421499586327 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G037082F01AtanDown ^ 2)) * q11EdgeS005G037082F01AtanH4) = N3.frac (-169412182272123082726098863045088716421499586327) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-169412182272123082726098863045088716421499586327 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143502776819854527323082106397596397930986824650335 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G037082F01AtanDown ^ 2)) * q11EdgeS005G037082F01AtanH4)) = N3.frac (143502776819854527323082106397596397930986824650335) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143502776819854527323082106397596397930986824650335 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143502776819854527323082106397596397930986824650335 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G037082F01AtanDown ^ 2)) * q11EdgeS005G037082F01AtanH4)) = q11EdgeS005G037082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G037082F01AtanDown ^ 2) 3 2 q11EdgeS005G037082F01AtanH4 q11EdgeS005G037082F01AtanH3 q11EdgeS005G037082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_de3514762c5f0cff : q11EdgeS005G037082F01AtanH2 = N3.frac (173600578550297394708258046683411775597944889364598036378554110301359823299) (((495 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G037082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082F01AtanH2_exact : hsum (-q11EdgeS005G037082F01AtanDown ^ 2) 2 4 = q11EdgeS005G037082F01AtanH2 := by
  have hBridge1 : q11EdgeS005G037082F01AtanDown = N3.frac (113363450599) (1099511627776) := by simp only [q11EdgeS005G037082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (113363450599 : Int) * (113363450599 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12851271931711913458801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G037082F01AtanDown * q11EdgeS005G037082F01AtanDown) = N3.frac (12851271931711913458801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082F01AtanDown ^ 2) = (q11EdgeS005G037082F01AtanDown * q11EdgeS005G037082F01AtanDown) := pow_two q11EdgeS005G037082F01AtanDown
  have hBridge8 : (q11EdgeS005G037082F01AtanDown ^ 2) = N3.frac (12851271931711913458801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G037082F01AtanDown ^ 2)) = N3.frac (-12851271931711913458801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12851271931711913458801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G037082F01AtanH2 = N3.frac (173600578550297394708258046683411775597944889364598036378554110301359823299) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_de3514762c5f0cff
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G037082F01AtanH3 = N3.frac (143502776819854527323082106397596397930986824650335) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5c81bb9798db8395
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-12851271931711913458801 : Int) * (143502776819854527323082106397596397930986824650335 : Int) * (((99 * 2 ^ 240 : Nat) : Int) : Int) = (-263456172552530784097681178027431493795203285217648095096980725321906905 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G037082F01AtanDown ^ 2)) * q11EdgeS005G037082F01AtanH3) = N3.frac (-263456172552530784097681178027431493795203285217648095096980725321906905) (((99 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 240 : Nat) : Int) + (-263456172552530784097681178027431493795203285217648095096980725321906905 : Int) * 5) * (((495 * 2 ^ 240 : Nat) : Int) : Int) = (173600578550297394708258046683411775597944889364598036378554110301359823299 : Int) * 5 * ((99 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G037082F01AtanDown ^ 2)) * q11EdgeS005G037082F01AtanH3)) = N3.frac (173600578550297394708258046683411775597944889364598036378554110301359823299) (((495 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (173600578550297394708258046683411775597944889364598036378554110301359823299 : Int) * ((495 * 2 ^ 240 : Nat) : Int) = (173600578550297394708258046683411775597944889364598036378554110301359823299 : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G037082F01AtanDown ^ 2)) * q11EdgeS005G037082F01AtanH3)) = q11EdgeS005G037082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G037082F01AtanDown ^ 2) 2 3 q11EdgeS005G037082F01AtanH3 q11EdgeS005G037082F01AtanH2 q11EdgeS005G037082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_0fcaa2a50daeec7c : q11EdgeS005G037082F01AtanH1 = N3.frac (350206872684497777426536320040114746414057478487074282075117503695346402024668155897161295068130541) (((495 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G037082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082F01AtanH1_exact : hsum (-q11EdgeS005G037082F01AtanDown ^ 2) 1 5 = q11EdgeS005G037082F01AtanH1 := by
  have hBridge1 : q11EdgeS005G037082F01AtanDown = N3.frac (113363450599) (1099511627776) := by simp only [q11EdgeS005G037082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (113363450599 : Int) * (113363450599 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12851271931711913458801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G037082F01AtanDown * q11EdgeS005G037082F01AtanDown) = N3.frac (12851271931711913458801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082F01AtanDown ^ 2) = (q11EdgeS005G037082F01AtanDown * q11EdgeS005G037082F01AtanDown) := pow_two q11EdgeS005G037082F01AtanDown
  have hBridge8 : (q11EdgeS005G037082F01AtanDown ^ 2) = N3.frac (12851271931711913458801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G037082F01AtanDown ^ 2)) = N3.frac (-12851271931711913458801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12851271931711913458801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G037082F01AtanH1 = N3.frac (350206872684497777426536320040114746414057478487074282075117503695346402024668155897161295068130541) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0fcaa2a50daeec7c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G037082F01AtanH2 = N3.frac (173600578550297394708258046683411775597944889364598036378554110301359823299) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_de3514762c5f0cff
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-12851271931711913458801 : Int) * (173600578550297394708258046683411775597944889364598036378554110301359823299 : Int) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (-2230988242452386168642261477861352495388767701773424966144361595319852729137534856627449276404499 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G037082F01AtanDown ^ 2)) * q11EdgeS005G037082F01AtanH2) = N3.frac (-2230988242452386168642261477861352495388767701773424966144361595319852729137534856627449276404499) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 320 : Nat) : Int) + (-2230988242452386168642261477861352495388767701773424966144361595319852729137534856627449276404499 : Int) * 3) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (350206872684497777426536320040114746414057478487074282075117503695346402024668155897161295068130541 : Int) * 3 * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G037082F01AtanDown ^ 2)) * q11EdgeS005G037082F01AtanH2)) = N3.frac (350206872684497777426536320040114746414057478487074282075117503695346402024668155897161295068130541) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (350206872684497777426536320040114746414057478487074282075117503695346402024668155897161295068130541 : Int) * ((495 * 2 ^ 320 : Nat) : Int) = (350206872684497777426536320040114746414057478487074282075117503695346402024668155897161295068130541 : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G037082F01AtanDown ^ 2)) * q11EdgeS005G037082F01AtanH2)) = q11EdgeS005G037082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G037082F01AtanDown ^ 2) 1 4 q11EdgeS005G037082F01AtanH2 q11EdgeS005G037082F01AtanH1 q11EdgeS005G037082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_537b65ef76decdd7 : q11EdgeS005G037082F01AtanH0 = N3.frac (1273713085899796857987777756256465995826313199293175508112434293778130668088920680944170516623590561423745588099121715879779) (((495 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G037082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082F01AtanH0_exact : hsum (-q11EdgeS005G037082F01AtanDown ^ 2) 0 6 = q11EdgeS005G037082F01AtanH0 := by
  have hBridge1 : q11EdgeS005G037082F01AtanDown = N3.frac (113363450599) (1099511627776) := by simp only [q11EdgeS005G037082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (113363450599 : Int) * (113363450599 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12851271931711913458801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G037082F01AtanDown * q11EdgeS005G037082F01AtanDown) = N3.frac (12851271931711913458801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082F01AtanDown ^ 2) = (q11EdgeS005G037082F01AtanDown * q11EdgeS005G037082F01AtanDown) := pow_two q11EdgeS005G037082F01AtanDown
  have hBridge8 : (q11EdgeS005G037082F01AtanDown ^ 2) = N3.frac (12851271931711913458801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G037082F01AtanDown ^ 2)) = N3.frac (-12851271931711913458801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12851271931711913458801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G037082F01AtanH0 = N3.frac (1273713085899796857987777756256465995826313199293175508112434293778130668088920680944170516623590561423745588099121715879779) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_537b65ef76decdd7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G037082F01AtanH1 = N3.frac (350206872684497777426536320040114746414057478487074282075117503695346402024668155897161295068130541) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0fcaa2a50daeec7c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-12851271931711913458801 : Int) * (350206872684497777426536320040114746414057478487074282075117503695346402024668155897161295068130541 : Int) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (-4500603753222893891902233885024881966891168157290130738742087709489904809415710397503933250077665137026482027388293341341 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G037082F01AtanDown ^ 2)) * q11EdgeS005G037082F01AtanH1) = N3.frac (-4500603753222893891902233885024881966891168157290130738742087709489904809415710397503933250077665137026482027388293341341) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 400 : Nat) : Int) + (-4500603753222893891902233885024881966891168157290130738742087709489904809415710397503933250077665137026482027388293341341 : Int) * 1) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (1273713085899796857987777756256465995826313199293175508112434293778130668088920680944170516623590561423745588099121715879779 : Int) * 1 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G037082F01AtanDown ^ 2)) * q11EdgeS005G037082F01AtanH1)) = N3.frac (1273713085899796857987777756256465995826313199293175508112434293778130668088920680944170516623590561423745588099121715879779) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1273713085899796857987777756256465995826313199293175508112434293778130668088920680944170516623590561423745588099121715879779 : Int) * ((495 * 2 ^ 400 : Nat) : Int) = (1273713085899796857987777756256465995826313199293175508112434293778130668088920680944170516623590561423745588099121715879779 : Int) * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G037082F01AtanDown ^ 2)) * q11EdgeS005G037082F01AtanH1)) = q11EdgeS005G037082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G037082F01AtanDown ^ 2) 0 5 q11EdgeS005G037082F01AtanH1 q11EdgeS005G037082F01AtanH0 q11EdgeS005G037082F01AtanH1_exact hBridge33
theorem q11EdgeS005G037082F01AtanP0_exact : (q11EdgeS005G037082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G037082F01AtanP0 := by
  have hBridge1 : q11EdgeS005G037082F01AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G037082F01AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G037082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_9de8c53fa631b575 : q11EdgeS005G037082F01AtanP1 = N3.frac (12851271931711913458801) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G037082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082F01AtanP1_exact : (q11EdgeS005G037082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G037082F01AtanP1 := by
  have hBridge1 : q11EdgeS005G037082F01AtanP1 = N3.frac (12851271931711913458801) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9de8c53fa631b575
  have hBridge2 : q11EdgeS005G037082F01AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G037082F01AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G037082F01AtanDown = N3.frac (113363450599) (1099511627776) := by simp only [q11EdgeS005G037082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (113363450599 : Int) * (113363450599 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12851271931711913458801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G037082F01AtanDown * q11EdgeS005G037082F01AtanDown) = N3.frac (12851271931711913458801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G037082F01AtanDown ^ 2) = (q11EdgeS005G037082F01AtanDown * q11EdgeS005G037082F01AtanDown) := pow_two q11EdgeS005G037082F01AtanDown
  have hBridge10 : (q11EdgeS005G037082F01AtanDown ^ 2) = N3.frac (12851271931711913458801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (12851271931711913458801 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12851271931711913458801 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G037082F01AtanP0 * (q11EdgeS005G037082F01AtanDown ^ 2)) = N3.frac (12851271931711913458801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12851271931711913458801 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (12851271931711913458801 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G037082F01AtanP0 * (q11EdgeS005G037082F01AtanDown ^ 2)) = q11EdgeS005G037082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G037082F01AtanDown ^ 2) 0 q11EdgeS005G037082F01AtanP0 q11EdgeS005G037082F01AtanP1 q11EdgeS005G037082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_44a417353a491dce : q11EdgeS005G037082F01AtanP2 = N3.frac (165155190262806455662287653202284003124357601) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G037082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082F01AtanP2_exact : (q11EdgeS005G037082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G037082F01AtanP2 := by
  have hBridge1 : q11EdgeS005G037082F01AtanP2 = N3.frac (165155190262806455662287653202284003124357601) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_44a417353a491dce
  have hBridge2 : q11EdgeS005G037082F01AtanP1 = N3.frac (12851271931711913458801) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9de8c53fa631b575
  have hBridge3 : q11EdgeS005G037082F01AtanDown = N3.frac (113363450599) (1099511627776) := by simp only [q11EdgeS005G037082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (113363450599 : Int) * (113363450599 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12851271931711913458801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G037082F01AtanDown * q11EdgeS005G037082F01AtanDown) = N3.frac (12851271931711913458801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G037082F01AtanDown ^ 2) = (q11EdgeS005G037082F01AtanDown * q11EdgeS005G037082F01AtanDown) := pow_two q11EdgeS005G037082F01AtanDown
  have hBridge10 : (q11EdgeS005G037082F01AtanDown ^ 2) = N3.frac (12851271931711913458801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12851271931711913458801 : Int) * (12851271931711913458801 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (165155190262806455662287653202284003124357601 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G037082F01AtanP1 * (q11EdgeS005G037082F01AtanDown ^ 2)) = N3.frac (165155190262806455662287653202284003124357601) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (165155190262806455662287653202284003124357601 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (165155190262806455662287653202284003124357601 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G037082F01AtanP1 * (q11EdgeS005G037082F01AtanDown ^ 2)) = q11EdgeS005G037082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G037082F01AtanDown ^ 2) 1 q11EdgeS005G037082F01AtanP1 q11EdgeS005G037082F01AtanP2 q11EdgeS005G037082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_0a66c92e38f6aeda : q11EdgeS005G037082F01AtanP3 = N3.frac (2122454261000945319677285112882145528809808328515171241259104696401) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G037082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082F01AtanP3_exact : (q11EdgeS005G037082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G037082F01AtanP3 := by
  have hBridge1 : q11EdgeS005G037082F01AtanP3 = N3.frac (2122454261000945319677285112882145528809808328515171241259104696401) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0a66c92e38f6aeda
  have hBridge2 : q11EdgeS005G037082F01AtanP2 = N3.frac (165155190262806455662287653202284003124357601) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_44a417353a491dce
  have hBridge3 : q11EdgeS005G037082F01AtanDown = N3.frac (113363450599) (1099511627776) := by simp only [q11EdgeS005G037082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (113363450599 : Int) * (113363450599 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12851271931711913458801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G037082F01AtanDown * q11EdgeS005G037082F01AtanDown) = N3.frac (12851271931711913458801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G037082F01AtanDown ^ 2) = (q11EdgeS005G037082F01AtanDown * q11EdgeS005G037082F01AtanDown) := pow_two q11EdgeS005G037082F01AtanDown
  have hBridge10 : (q11EdgeS005G037082F01AtanDown ^ 2) = N3.frac (12851271931711913458801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (165155190262806455662287653202284003124357601 : Int) * (12851271931711913458801 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (2122454261000945319677285112882145528809808328515171241259104696401 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G037082F01AtanP2 * (q11EdgeS005G037082F01AtanDown ^ 2)) = N3.frac (2122454261000945319677285112882145528809808328515171241259104696401) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2122454261000945319677285112882145528809808328515171241259104696401 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (2122454261000945319677285112882145528809808328515171241259104696401 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G037082F01AtanP2 * (q11EdgeS005G037082F01AtanDown ^ 2)) = q11EdgeS005G037082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G037082F01AtanDown ^ 2) 2 q11EdgeS005G037082F01AtanP2 q11EdgeS005G037082F01AtanP3 q11EdgeS005G037082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_4f7f071b0041a1ec : q11EdgeS005G037082F01AtanP4 = N3.frac (27276236870743800305330619536328612035275995555029874920498653318016021682978418926475201) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G037082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082F01AtanP4_exact : (q11EdgeS005G037082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G037082F01AtanP4 := by
  have hBridge1 : q11EdgeS005G037082F01AtanP4 = N3.frac (27276236870743800305330619536328612035275995555029874920498653318016021682978418926475201) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4f7f071b0041a1ec
  have hBridge2 : q11EdgeS005G037082F01AtanP3 = N3.frac (2122454261000945319677285112882145528809808328515171241259104696401) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0a66c92e38f6aeda
  have hBridge3 : q11EdgeS005G037082F01AtanDown = N3.frac (113363450599) (1099511627776) := by simp only [q11EdgeS005G037082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (113363450599 : Int) * (113363450599 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12851271931711913458801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G037082F01AtanDown * q11EdgeS005G037082F01AtanDown) = N3.frac (12851271931711913458801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G037082F01AtanDown ^ 2) = (q11EdgeS005G037082F01AtanDown * q11EdgeS005G037082F01AtanDown) := pow_two q11EdgeS005G037082F01AtanDown
  have hBridge10 : (q11EdgeS005G037082F01AtanDown ^ 2) = N3.frac (12851271931711913458801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2122454261000945319677285112882145528809808328515171241259104696401 : Int) * (12851271931711913458801 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (27276236870743800305330619536328612035275995555029874920498653318016021682978418926475201 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G037082F01AtanP3 * (q11EdgeS005G037082F01AtanDown ^ 2)) = N3.frac (27276236870743800305330619536328612035275995555029874920498653318016021682978418926475201) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (27276236870743800305330619536328612035275995555029874920498653318016021682978418926475201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (27276236870743800305330619536328612035275995555029874920498653318016021682978418926475201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G037082F01AtanP3 * (q11EdgeS005G037082F01AtanDown ^ 2)) = q11EdgeS005G037082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G037082F01AtanDown ^ 2) 3 q11EdgeS005G037082F01AtanP3 q11EdgeS005G037082F01AtanP4 q11EdgeS005G037082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_b5c01b55de2df690 : q11EdgeS005G037082F01AtanP5 = N3.frac (350534337299715396089891204162955287873091068581409167652475219896657917242039316632032882704268452655261694001) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G037082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082F01AtanP5_exact : (q11EdgeS005G037082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G037082F01AtanP5 := by
  have hBridge1 : q11EdgeS005G037082F01AtanP5 = N3.frac (350534337299715396089891204162955287873091068581409167652475219896657917242039316632032882704268452655261694001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b5c01b55de2df690
  have hBridge2 : q11EdgeS005G037082F01AtanP4 = N3.frac (27276236870743800305330619536328612035275995555029874920498653318016021682978418926475201) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4f7f071b0041a1ec
  have hBridge3 : q11EdgeS005G037082F01AtanDown = N3.frac (113363450599) (1099511627776) := by simp only [q11EdgeS005G037082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (113363450599 : Int) * (113363450599 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12851271931711913458801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G037082F01AtanDown * q11EdgeS005G037082F01AtanDown) = N3.frac (12851271931711913458801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G037082F01AtanDown ^ 2) = (q11EdgeS005G037082F01AtanDown * q11EdgeS005G037082F01AtanDown) := pow_two q11EdgeS005G037082F01AtanDown
  have hBridge10 : (q11EdgeS005G037082F01AtanDown ^ 2) = N3.frac (12851271931711913458801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (27276236870743800305330619536328612035275995555029874920498653318016021682978418926475201 : Int) * (12851271931711913458801 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (350534337299715396089891204162955287873091068581409167652475219896657917242039316632032882704268452655261694001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G037082F01AtanP4 * (q11EdgeS005G037082F01AtanDown ^ 2)) = N3.frac (350534337299715396089891204162955287873091068581409167652475219896657917242039316632032882704268452655261694001) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (350534337299715396089891204162955287873091068581409167652475219896657917242039316632032882704268452655261694001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (350534337299715396089891204162955287873091068581409167652475219896657917242039316632032882704268452655261694001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G037082F01AtanP4 * (q11EdgeS005G037082F01AtanDown ^ 2)) = q11EdgeS005G037082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G037082F01AtanDown ^ 2) 4 q11EdgeS005G037082F01AtanP4 q11EdgeS005G037082F01AtanP5 q11EdgeS005G037082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_f3f8b4eba4688050 : q11EdgeS005G037082F01AtanP6 = N3.frac (4504812090041068916554122759126443799318916288890704538047380057121056731907113594675746665552721475215329512110798050979054382352801) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G037082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082F01AtanP6_exact : (q11EdgeS005G037082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G037082F01AtanP6 := by
  have hBridge1 : q11EdgeS005G037082F01AtanP6 = N3.frac (4504812090041068916554122759126443799318916288890704538047380057121056731907113594675746665552721475215329512110798050979054382352801) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_f3f8b4eba4688050
  have hBridge2 : q11EdgeS005G037082F01AtanP5 = N3.frac (350534337299715396089891204162955287873091068581409167652475219896657917242039316632032882704268452655261694001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b5c01b55de2df690
  have hBridge3 : q11EdgeS005G037082F01AtanDown = N3.frac (113363450599) (1099511627776) := by simp only [q11EdgeS005G037082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (113363450599 : Int) * (113363450599 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12851271931711913458801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G037082F01AtanDown * q11EdgeS005G037082F01AtanDown) = N3.frac (12851271931711913458801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G037082F01AtanDown ^ 2) = (q11EdgeS005G037082F01AtanDown * q11EdgeS005G037082F01AtanDown) := pow_two q11EdgeS005G037082F01AtanDown
  have hBridge10 : (q11EdgeS005G037082F01AtanDown ^ 2) = N3.frac (12851271931711913458801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (350534337299715396089891204162955287873091068581409167652475219896657917242039316632032882704268452655261694001 : Int) * (12851271931711913458801 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (4504812090041068916554122759126443799318916288890704538047380057121056731907113594675746665552721475215329512110798050979054382352801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G037082F01AtanP5 * (q11EdgeS005G037082F01AtanDown ^ 2)) = N3.frac (4504812090041068916554122759126443799318916288890704538047380057121056731907113594675746665552721475215329512110798050979054382352801) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4504812090041068916554122759126443799318916288890704538047380057121056731907113594675746665552721475215329512110798050979054382352801 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (4504812090041068916554122759126443799318916288890704538047380057121056731907113594675746665552721475215329512110798050979054382352801 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G037082F01AtanP5 * (q11EdgeS005G037082F01AtanDown ^ 2)) = q11EdgeS005G037082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G037082F01AtanDown ^ 2) 5 q11EdgeS005G037082F01AtanP5 q11EdgeS005G037082F01AtanP6 q11EdgeS005G037082F01AtanP5_exact hBridge19
def q11EdgeS005G037082F01AtanSeries : QI := ⟨((2269277843185154936410323433382896503860066254502702967424825960297054512667945648632363013957631954377286773021346395821618163587222836737029039328123424604343 : Rat) / (6435 * 2 ^ 520)), ((2269277843205748962564005720561279990405012151746353449911071308671278334595311468277528531897562362413878730522585605739317757640351007680432269795486651907913 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS005G037082F01AtanShifted : QI := ⟨((2269277843185154936410323433382896503860066254502702967424825960297054512667945648632363013957631954377286773021346395821618163587222836737029039328123424604343 : Rat) / (6435 * 2 ^ 520)), ((2269277843205748962564005720561279990405012151746353449911071308671278334595311468277528531897562362413878730522585605739317757640351007680432269795486651907913 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS005G037082F01AtanPositive : QI := ⟨((618470473753198072026076495239794378528315092797389341284233892301918339616221283293899852695112594217103645546278677866984178801445506948669887432354722359103059583202218651 : Rat) / (122737884521484375 * 2 ^ 520)), ((618470473753590871904466229880597423235321875831692479938352761869127187571944077837067213838278949345870919176809614300221194496304794577741608136420210579525895594709888357 : Rat) / (122737884521484375 * 2 ^ 520))⟩
def q11EdgeS005G037082F01AtanValue : QI := ⟨((25221008273 : Rat) / 17179869184), ((807072264737 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_1130c70db4c21b7f : q11EdgeS005G037082F01AtanSeries.lo = N3.frac (2269277843185154936410323433382896503860066254502702967424825960297054512667945648632363013957631954377286773021346395821618163587222836737029039328123424604343) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G037082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_24138cf998087201 : q11EdgeS005G037082F01AtanSeries.hi = N3.frac (2269277843205748962564005720561279990405012151746353449911071308671278334595311468277528531897562362413878730522585605739317757640351007680432269795486651907913) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G037082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082F01AtanSeries_exact : atser q11EdgeS005G037082F01AtanRatio = q11EdgeS005G037082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G037082F01AtanRatio q11EdgeS005G037082F01AtanDown q11EdgeS005G037082F01AtanUp q11EdgeS005G037082F01AtanH0 q11EdgeS005G037082F01AtanP6 q11EdgeS005G037082F01AtanSeries
    q11EdgeS005G037082F01AtanDown_exact q11EdgeS005G037082F01AtanUp_exact q11EdgeS005G037082F01AtanH0_exact q11EdgeS005G037082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G037082F01AtanDown = N3.frac (113363450599) (1099511627776) := by simp only [q11EdgeS005G037082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G037082F01AtanUp = N3.frac (14170431325) (137438953472) := by simp only [q11EdgeS005G037082F01AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G037082F01AtanH0 = N3.frac (1273713085899796857987777756256465995826313199293175508112434293778130668088920680944170516623590561423745588099121715879779) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_537b65ef76decdd7
  have hBridge7 : q11EdgeS005G037082F01AtanP6 = N3.frac (4504812090041068916554122759126443799318916288890704538047380057121056731907113594675746665552721475215329512110798050979054382352801) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_f3f8b4eba4688050
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1099511627776 ≤ (113363450599 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G037082F01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (113363450599 : Int) * (1273713085899796857987777756256465995826313199293175508112434293778130668088920680944170516623590561423745588099121715879779 : Int) * (((495 * 2 ^ 440 : Nat) : Int) : Int) = (144392510490701464574632862217170946092179596552373543431740668800350569058465225353443915038290716887963458082018986953425440489537621 : Int) * 1099511627776 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G037082F01AtanDown * q11EdgeS005G037082F01AtanH0) = N3.frac (144392510490701464574632862217170946092179596552373543431740668800350569058465225353443915038290716887963458082018986953425440489537621) (((495 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (113363450599 : Int) * (4504812090041068916554122759126443799318916288890704538047380057121056731907113594675746665552721475215329512110798050979054382352801 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (510681042827148656002937748714012188038639836561877796409239285026820712990228459046705316543824915985579410033679227066629515057586213552777799 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G037082F01AtanDown * q11EdgeS005G037082F01AtanP6) = N3.frac (510681042827148656002937748714012188038639836561877796409239285026820712990228459046705316543824915985579410033679227066629515057586213552777799) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (510681042827148656002937748714012188038639836561877796409239285026820712990228459046705316543824915985579410033679227066629515057586213552777799 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (510681042827148656002937748714012188038639836561877796409239285026820712990228459046705316543824915985579410033679227066629515057586213552777799 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G037082F01AtanDown * q11EdgeS005G037082F01AtanP6) / (13 : Rat)) = N3.frac (510681042827148656002937748714012188038639836561877796409239285026820712990228459046705316543824915985579410033679227066629515057586213552777799) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : ((144392510490701464574632862217170946092179596552373543431740668800350569058465225353443915038290716887963458082018986953425440489537621 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (510681042827148656002937748714012188038639836561877796409239285026820712990228459046705316543824915985579410033679227066629515057586213552777799 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (2269277843185154936410323433382896503860066254502702967424825960297054512667945648632363013957631954377286773021346395821618163587222836737029039328123424604343 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G037082F01AtanDown * q11EdgeS005G037082F01AtanH0) - ((q11EdgeS005G037082F01AtanDown * q11EdgeS005G037082F01AtanP6) / (13 : Rat))) = N3.frac (2269277843185154936410323433382896503860066254502702967424825960297054512667945648632363013957631954377286773021346395821618163587222836737029039328123424604343) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt37 : ((144392510490701464574632862217170946092179596552373543431740668800350569058465225353443915038290716887963458082018986953425440489537621 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (510681042827148656002937748714012188038639836561877796409239285026820712990228459046705316543824915985579410033679227066629515057586213552777799 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (2269277843185660510642722310552339412231293126568861220863022219315499659560122201138223340132088192640665159688172119437551506022018799956936049679540674625353 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G037082F01AtanDown * q11EdgeS005G037082F01AtanH0) + ((q11EdgeS005G037082F01AtanDown * q11EdgeS005G037082F01AtanP6) / (13 : Rat))) = N3.frac (2269277843185660510642722310552339412231293126568861220863022219315499659560122201138223340132088192640665159688172119437551506022018799956936049679540674625353) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((14170431325 : Int) * 1099511627776 - (113363450599 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := by decide +kernel
  have hBridge43 : (q11EdgeS005G037082F01AtanUp - q11EdgeS005G037082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt47 : ((2269277843185660510642722310552339412231293126568861220863022219315499659560122201138223340132088192640665159688172119437551506022018799956936049679540674625353 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 520 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (2269277843205748962564005720561279990405012151746353449911071308671278334595311468277528531897562362413878730522585605739317757640351007680432269795486651907913 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G037082F01AtanDown * q11EdgeS005G037082F01AtanH0) + ((q11EdgeS005G037082F01AtanDown * q11EdgeS005G037082F01AtanP6) / (13 : Rat))) + (q11EdgeS005G037082F01AtanUp - q11EdgeS005G037082F01AtanDown)) = N3.frac (2269277843205748962564005720561279990405012151746353449911071308671278334595311468277528531897562362413878730522585605739317757640351007680432269795486651907913) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G037082F01AtanSeries.lo = N3.frac (2269277843185154936410323433382896503860066254502702967424825960297054512667945648632363013957631954377286773021346395821618163587222836737029039328123424604343) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1130c70db4c21b7f
  have hBridge52 : q11EdgeS005G037082F01AtanSeries.hi = N3.frac (2269277843205748962564005720561279990405012151746353449911071308671278334595311468277528531897562362413878730522585605739317757640351007680432269795486651907913) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_24138cf998087201
  have hInt53 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt54 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (2269277843185154936410323433382896503860066254502702967424825960297054512667945648632363013957631954377286773021346395821618163587222836737029039328123424604343 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (2269277843185154936410323433382896503860066254502702967424825960297054512667945648632363013957631954377286773021346395821618163587222836737029039328123424604343 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G037082F01AtanDown * q11EdgeS005G037082F01AtanH0) - ((q11EdgeS005G037082F01AtanDown * q11EdgeS005G037082F01AtanP6) / (13 : Rat))) = q11EdgeS005G037082F01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt58 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (2269277843205748962564005720561279990405012151746353449911071308671278334595311468277528531897562362413878730522585605739317757640351007680432269795486651907913 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (2269277843205748962564005720561279990405012151746353449911071308671278334595311468277528531897562362413878730522585605739317757640351007680432269795486651907913 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G037082F01AtanDown * q11EdgeS005G037082F01AtanH0) + ((q11EdgeS005G037082F01AtanDown * q11EdgeS005G037082F01AtanP6) / (13 : Rat))) + (q11EdgeS005G037082F01AtanUp - q11EdgeS005G037082F01AtanDown)) = q11EdgeS005G037082F01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_866f83f8912d7a81 : q11EdgeS005G037082F01AtanShifted.lo = N3.frac (2269277843185154936410323433382896503860066254502702967424825960297054512667945648632363013957631954377286773021346395821618163587222836737029039328123424604343) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G037082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4a827a3611bdf295 : q11EdgeS005G037082F01AtanShifted.hi = N3.frac (2269277843205748962564005720561279990405012151746353449911071308671278334595311468277528531897562362413878730522585605739317757640351007680432269795486651907913) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G037082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082F01AtanShifted_exact : atanS q11EdgeS005G037082F01AtanReduced = q11EdgeS005G037082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G037082F01AtanReduced q11EdgeS005G037082F01AtanRatio q11EdgeS005G037082F01AtanIndex q11EdgeS005G037082F01AtanSeries q11EdgeS005G037082F01AtanShifted
    q11EdgeS005G037082F01AtanIndex_exact q11EdgeS005G037082F01AtanRatio_exact q11EdgeS005G037082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G037082F01AtanSeries.lo = N3.frac (2269277843185154936410323433382896503860066254502702967424825960297054512667945648632363013957631954377286773021346395821618163587222836737029039328123424604343) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1130c70db4c21b7f
  have hBridge5 : q11EdgeS005G037082F01AtanSeries.hi = N3.frac (2269277843205748962564005720561279990405012151746353449911071308671278334595311468277528531897562362413878730522585605739317757640351007680432269795486651907913) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_24138cf998087201
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt8 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt9 : ((0 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (2269277843185154936410323433382896503860066254502702967424825960297054512667945648632363013957631954377286773021346395821618163587222836737029039328123424604343 : Int) * 1) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (2269277843185154936410323433382896503860066254502702967424825960297054512667945648632363013957631954377286773021346395821618163587222836737029039328123424604343 : Int) * 1 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS005G037082F01AtanSeries.lo) = N3.frac (2269277843185154936410323433382896503860066254502702967424825960297054512667945648632363013957631954377286773021346395821618163587222836737029039328123424604343) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt13 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt14 : ((0 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (2269277843205748962564005720561279990405012151746353449911071308671278334595311468277528531897562362413878730522585605739317757640351007680432269795486651907913 : Int) * 1) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (2269277843205748962564005720561279990405012151746353449911071308671278334595311468277528531897562362413878730522585605739317757640351007680432269795486651907913 : Int) * 1 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS005G037082F01AtanSeries.hi) = N3.frac (2269277843205748962564005720561279990405012151746353449911071308671278334595311468277528531897562362413878730522585605739317757640351007680432269795486651907913) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS005G037082F01AtanShifted.lo = N3.frac (2269277843185154936410323433382896503860066254502702967424825960297054512667945648632363013957631954377286773021346395821618163587222836737029039328123424604343) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_866f83f8912d7a81
  have hBridge17 : q11EdgeS005G037082F01AtanShifted.hi = N3.frac (2269277843205748962564005720561279990405012151746353449911071308671278334595311468277528531897562362413878730522585605739317757640351007680432269795486651907913) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4a827a3611bdf295
  have hInt18 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt19 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt20 : (2269277843185154936410323433382896503860066254502702967424825960297054512667945648632363013957631954377286773021346395821618163587222836737029039328123424604343 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (2269277843185154936410323433382896503860066254502702967424825960297054512667945648632363013957631954377286773021346395821618163587222836737029039328123424604343 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS005G037082F01AtanSeries.lo) = q11EdgeS005G037082F01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt23 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt24 : (2269277843205748962564005720561279990405012151746353449911071308671278334595311468277528531897562362413878730522585605739317757640351007680432269795486651907913 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (2269277843205748962564005720561279990405012151746353449911071308671278334595311468277528531897562362413878730522585605739317757640351007680432269795486651907913 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS005G037082F01AtanSeries.hi) = q11EdgeS005G037082F01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS005G037082F01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_bde7d7193e8fe9e8 : q11EdgeS005G037082F01AtanPositive.lo = N3.frac (618470473753198072026076495239794378528315092797389341284233892301918339616221283293899852695112594217103645546278677866984178801445506948669887432354722359103059583202218651) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G037082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2a5adc72954c522d : q11EdgeS005G037082F01AtanPositive.hi = N3.frac (618470473753590871904466229880597423235321875831692479938352761869127187571944077837067213838278949345870919176809614300221194496304794577741608136420210579525895594709888357) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G037082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082F01AtanPositive_exact : atanP q11EdgeS005G037082F01AtanMagnitude = q11EdgeS005G037082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G037082F01AtanMagnitude q11EdgeS005G037082F01AtanReduced q11EdgeS005G037082F01AtanShifted q11EdgeS005G037082F01AtanPositive
    q11EdgeS005G037082F01AtanReduced_exact q11EdgeS005G037082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G037082F01AtanMagnitude = N3.frac (1129761705555448617149) (116482338213750000000) := by simp only [q11EdgeS005G037082F01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (116482338213750000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 116482338213750000000 < (1129761705555448617149 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G037082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G037082F01AtanShifted.lo = N3.frac (2269277843185154936410323433382896503860066254502702967424825960297054512667945648632363013957631954377286773021346395821618163587222836737029039328123424604343) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_866f83f8912d7a81
  have hBridge24 : q11EdgeS005G037082F01AtanShifted.hi = N3.frac (2269277843205748962564005720561279990405012151746353449911071308671278334595311468277528531897562362413878730522585605739317757640351007680432269795486651907913) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4a827a3611bdf295
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt33 : ((157079632679489661923 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) - (2269277843205748962564005720561279990405012151746353449911071308671278334595311468277528531897562362413878730522585605739317757640351007680432269795486651907913 : Int) * 100000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (618470473753198072026076495239794378528315092797389341284233892301918339616221283293899852695112594217103645546278677866984178801445506948669887432354722359103059583202218651 : Int) * 100000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G037082F01AtanShifted.hi) = N3.frac (618470473753198072026076495239794378528315092797389341284233892301918339616221283293899852695112594217103645546278677866984178801445506948669887432354722359103059583202218651) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt42 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt43 : ((314159265358979323847 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) - (2269277843185154936410323433382896503860066254502702967424825960297054512667945648632363013957631954377286773021346395821618163587222836737029039328123424604343 : Int) * 200000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (618470473753590871904466229880597423235321875831692479938352761869127187571944077837067213838278949345870919176809614300221194496304794577741608136420210579525895594709888357 : Int) * 200000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G037082F01AtanShifted.lo) = N3.frac (618470473753590871904466229880597423235321875831692479938352761869127187571944077837067213838278949345870919176809614300221194496304794577741608136420210579525895594709888357) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G037082F01AtanPositive.lo = N3.frac (618470473753198072026076495239794378528315092797389341284233892301918339616221283293899852695112594217103645546278677866984178801445506948669887432354722359103059583202218651) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bde7d7193e8fe9e8
  have hBridge46 : q11EdgeS005G037082F01AtanPositive.hi = N3.frac (618470473753590871904466229880597423235321875831692479938352761869127187571944077837067213838278949345870919176809614300221194496304794577741608136420210579525895594709888357) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2a5adc72954c522d
  have hInt47 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt48 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt49 : (618470473753198072026076495239794378528315092797389341284233892301918339616221283293899852695112594217103645546278677866984178801445506948669887432354722359103059583202218651 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (618470473753198072026076495239794378528315092797389341284233892301918339616221283293899852695112594217103645546278677866984178801445506948669887432354722359103059583202218651 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G037082F01AtanShifted.hi) = q11EdgeS005G037082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt52 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt53 : (618470473753590871904466229880597423235321875831692479938352761869127187571944077837067213838278949345870919176809614300221194496304794577741608136420210579525895594709888357 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (618470473753590871904466229880597423235321875831692479938352761869127187571944077837067213838278949345870919176809614300221194496304794577741608136420210579525895594709888357 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G037082F01AtanShifted.lo) = q11EdgeS005G037082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G037082F01AtanValue_exact : atanI q11EdgeS005G037082F01AtanArgument = q11EdgeS005G037082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G037082F01AtanArgument q11EdgeS005G037082F01AtanMagnitude q11EdgeS005G037082F01AtanPositive q11EdgeS005G037082F01AtanValue
    q11EdgeS005G037082F01AtanMagnitude_exact q11EdgeS005G037082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G037082F01AtanArgument = N3.frac (1129761705555448617149) (116482338213750000000) := by simp only [q11EdgeS005G037082F01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (116482338213750000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 116482338213750000000 ≤ (1129761705555448617149 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G037082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G037082F01AtanPositive.lo = N3.frac (618470473753198072026076495239794378528315092797389341284233892301918339616221283293899852695112594217103645546278677866984178801445506948669887432354722359103059583202218651) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bde7d7193e8fe9e8
  have hBridge10 : q11EdgeS005G037082F01AtanPositive.hi = N3.frac (618470473753590871904466229880597423235321875831692479938352761869127187571944077837067213838278949345870919176809614300221194496304794577741608136420210579525895594709888357) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2a5adc72954c522d
  have hInt11 : 0 < ((122737884521484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt12 : (1614144529472 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) ≤ (618470473753198072026076495239794378528315092797389341284233892301918339616221283293899852695112594217103645546278677866984178801445506948669887432354722359103059583202218651 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 225797155580060299748757555697124545525049795939168396176651086099165809657697605839328343446191393181677390933055731284431536364202424468543918836232807268587535535676850176 rfl
  have hInt13 : (618470473753198072026076495239794378528315092797389341284233892301918339616221283293899852695112594217103645546278677866984178801445506948669887432354722359103059583202218651 : Int) * 1099511627776 < ((1614144529472 : Int)+1) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 195488215656173158921939958284587465365232035386574042229848512974806609939584009374148517436152471843641725314161249854454724553253025617419462664519883931412464464323149823 rfl
  have hBridge14 : (rdn q11EdgeS005G037082F01AtanPositive.lo) = N3.frac (1614144529472) 1099511627776 := root129_rdn_cert (1614144529472 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((122737884521484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt16 : ((1614144529474 : Int)-1) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) < (618470473753590871904466229880597423235321875831692479938352761869127187571944077837067213838278949345870919176809614300221194496304794577741608136420210579525895594709888357 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 236399818022338821716110395333341541354672392029490082608980535771653192845971539943142788951638641939029403519853425616740331759174305558866271476746026083696921888300204031 rfl
  have hInt17 : (618470473753590871904466229880597423235321875831692479938352761869127187571944077837067213838278949345870919176809614300221194496304794577741608136420210579525895594709888357 : Int) * 1099511627776 ≤ (1614144529474 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 184885553213894636954587118648370469535609439296252355797519063302319226751310075270334071930705223086289712727363555522145929158281144527097110024006665116303078111699795968 rfl
  have hBridge18 : (rup q11EdgeS005G037082F01AtanPositive.hi) = N3.frac (1614144529474) 1099511627776 := root129_rup_cert (1614144529474 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G037082F01AtanValue.lo = N3.frac (25221008273) (17179869184) := by simp only [q11EdgeS005G037082F01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G037082F01AtanValue.hi = N3.frac (807072264737) (549755813888) := by simp only [q11EdgeS005G037082F01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1614144529472 : Int) * 17179869184 = (25221008273 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G037082F01AtanPositive.lo) = q11EdgeS005G037082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1614144529474 : Int) * 549755813888 = (807072264737 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G037082F01AtanPositive.hi) = q11EdgeS005G037082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G037082F01 : EV := ⟨⟨((-801599655643 : Rat) / 1099511627776), ((-801599655641 : Rat) / 1099511627776)⟩, ⟨((686843804099 : Rat) / 2199023255552), ((686843804101 : Rat) / 2199023255552)⟩, ⟨((25221008273 : Rat) / 17179869184), ((807072264737 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS005G037082F01AtU_exact : edge q11EdgeS005G037082F01U q11EdgeS005G037082Y = q11EdgeS005G037082F01 := by
  refine q11Edge082_exact q11EdgeS005G037082F01U q11EdgeS005G037082Y q11EdgeS005G037082F01LogArgument q11EdgeS005G037082F01AtanArgument q11EdgeS005G037082F01LogValue q11EdgeS005G037082F01AtanValue q11EdgeS005G037082F01
    q11EdgeS005G037082F01LogArgument_exact q11EdgeS005G037082F01AtanArgument_exact q11EdgeS005G037082F01LogValue_exact q11EdgeS005G037082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G037082F01U = N3.frac (1129761705555448617149) (831065587905948005000) := by simp only [q11EdgeS005G037082F01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 831065587905948005000 ≤ (1129761705555448617149 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G037082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (166213117581189601 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 166213117581189601 ≤ (23296467642750000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G037082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G037082F01LogValue.lo = N3.frac (686843804099) (1099511627776) := by simp only [q11EdgeS005G037082F01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G037082F01LogValue.hi = N3.frac (686843804101) (1099511627776) := by simp only [q11EdgeS005G037082F01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (686843804099 : Int) * (2199023255552 : Int) = (686843804099 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082F01LogValue.lo) = N3.frac (686843804099) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (686843804101 : Int) * (2199023255552 : Int) = (686843804101 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082F01LogValue.hi) = N3.frac (686843804101) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G037082F01AtanValue.lo = N3.frac (25221008273) (17179869184) := by simp only [q11EdgeS005G037082F01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G037082F01AtanValue.hi = N3.frac (807072264737) (549755813888) := by simp only [q11EdgeS005G037082F01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((686843804099 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1512179451453 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082F01LogValue.lo) - (1 : Rat)) = N3.frac (-1512179451453) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (831065587905948005000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (1827532554694174620339939573760000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (1129761705555448617149 : Int) * (-1512179451453 : Int) * (1827532554694174620339939573760000 : Int) = (-1708402436179443992555702228767497 : Int) * 831065587905948005000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G037082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082F01LogValue.lo) - (1 : Rat))) = N3.frac (-1708402436179443992555702228767497) (1827532554694174620339939573760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (166213117581189601 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (178469976044352990267572224 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (23296467642750000 : Int) * (25221008273 : Int) * (178469976044352990267572224 : Int) = (36722525196842159904421875 : Int) * 166213117581189601 * 17179869184 := by decide +kernel
  have hBridge52 : (q11EdgeS005G037082Y * q11EdgeS005G037082F01AtanValue.lo) = N3.frac (36722525196842159904421875) (178469976044352990267572224) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1827532554694174620339939573760000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (178469976044352990267572224 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (1827532554694174620339939573760000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-1708402436179443992555702228767497 : Int) * 178469976044352990267572224 + (36722525196842159904421875 : Int) * 1827532554694174620339939573760000) * (1827532554694174620339939573760000 : Int) = (-1332363778163780275134422228767497 : Int) * 1827532554694174620339939573760000 * 178469976044352990267572224 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G037082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G037082Y * q11EdgeS005G037082F01AtanValue.lo)) = N3.frac (-1332363778163780275134422228767497) (1827532554694174620339939573760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((686843804101 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1512179451451 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082F01LogValue.hi) - (1 : Rat)) = N3.frac (-1512179451451) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (831065587905948005000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (1827532554694174620339939573760000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (1129761705555448617149 : Int) * (-1512179451451 : Int) * (1827532554694174620339939573760000 : Int) = (-1708402436177184469144591331533199 : Int) * 831065587905948005000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G037082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082F01LogValue.hi) - (1 : Rat))) = N3.frac (-1708402436177184469144591331533199) (1827532554694174620339939573760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (166213117581189601 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (5711039233419295688562311168 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (23296467642750000 : Int) * (807072264737 : Int) * (5711039233419295688562311168 : Int) = (1175120806300405146169171875 : Int) * 166213117581189601 * 549755813888 := by decide +kernel
  have hBridge72 : (q11EdgeS005G037082Y * q11EdgeS005G037082F01AtanValue.hi) = N3.frac (1175120806300405146169171875) (5711039233419295688562311168) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1827532554694174620339939573760000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (5711039233419295688562311168 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1827532554694174620339939573760000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-1708402436177184469144591331533199 : Int) * 5711039233419295688562311168 + (1175120806300405146169171875 : Int) * 1827532554694174620339939573760000) * (1827532554694174620339939573760000 : Int) = (-1332363778161054822370456331533199 : Int) * 1827532554694174620339939573760000 * 5711039233419295688562311168 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G037082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G037082Y * q11EdgeS005G037082F01AtanValue.hi)) = N3.frac (-1332363778161054822370456331533199) (1827532554694174620339939573760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1827532554694174620339939573760000 : Nat) := by decide +kernel
  have hInt79 : (-801599655643 : Int) * 1827532554694174620339939573760000 ≤ (-1332363778163780275134422228767497 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (-1332363778163780275134422228767497 : Int) * 1099511627776 < ((-801599655643 : Int)+1) * 1827532554694174620339939573760000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G037082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G037082Y * q11EdgeS005G037082F01AtanValue.lo))) = N3.frac (-801599655643) 1099511627776 := root129_rdn_cert (-801599655643 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1827532554694174620339939573760000 : Nat) := by decide +kernel
  have hInt83 : ((-801599655641 : Int)-1) * 1827532554694174620339939573760000 < (-1332363778161054822370456331533199 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (-1332363778161054822370456331533199 : Int) * 1099511627776 ≤ (-801599655641 : Int) * 1827532554694174620339939573760000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G037082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G037082Y * q11EdgeS005G037082F01AtanValue.hi))) = N3.frac (-801599655641) 1099511627776 := root129_rup_cert (-801599655641 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G037082F01.g.lo = N3.frac (-801599655643) (1099511627776) := by simp only [q11EdgeS005G037082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (-801599655643 : Int) * 1099511627776 = (-801599655643 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G037082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G037082Y * q11EdgeS005G037082F01AtanValue.lo))) = q11EdgeS005G037082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G037082F01.g.hi = N3.frac (-801599655641) (1099511627776) := by simp only [q11EdgeS005G037082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (-801599655641 : Int) * 1099511627776 = (-801599655641 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G037082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G037082Y * q11EdgeS005G037082F01AtanValue.hi))) = q11EdgeS005G037082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G037082F01.l.lo = N3.frac (686843804099) (2199023255552) := by simp only [q11EdgeS005G037082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (686843804099 : Int) * 2199023255552 = (686843804099 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082F01LogValue.lo) = q11EdgeS005G037082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G037082F01.l.hi = N3.frac (686843804101) (2199023255552) := by simp only [q11EdgeS005G037082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (686843804101 : Int) * 2199023255552 = (686843804101 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082F01LogValue.hi) = q11EdgeS005G037082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G037082F01.a.lo = N3.frac (25221008273) (17179869184) := by simp only [q11EdgeS005G037082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (25221008273 : Int) * 17179869184 = (25221008273 : Int) * 17179869184 := by decide +kernel
  have hBridge110 : q11EdgeS005G037082F01AtanValue.lo = q11EdgeS005G037082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G037082F01.a.hi = N3.frac (807072264737) (549755813888) := by simp only [q11EdgeS005G037082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (807072264737 : Int) * 549755813888 = (807072264737 : Int) * 549755813888 := by decide +kernel
  have hBridge115 : q11EdgeS005G037082F01AtanValue.hi = q11EdgeS005G037082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G037082F01_exact : edge (q11EdgeS005G037082X + frequencyEdge 1) q11EdgeS005G037082Y = q11EdgeS005G037082F01 := by
  rw [q11EdgeS005G037082F01U_exact]
  exact q11EdgeS005G037082F01AtU_exact

end Li2Lean.P0.Q11Data
end
