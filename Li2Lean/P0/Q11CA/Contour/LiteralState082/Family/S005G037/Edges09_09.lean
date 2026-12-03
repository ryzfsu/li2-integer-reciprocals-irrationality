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

def q11EdgeS005G037082F00U : Rat := ((298696117649500612149 : Rat) / 831065587905948005000)
def q11EdgeS005G037082F00LogArgument : Rat := ((102787505814626754638598758547925726398201 : Rat) / 690670011401458990954349657763480025000000)
def q11EdgeS005G037082F00AtanArgument : Rat := ((99565372549833537383 : Rat) / 38827446071250000000)
theorem q11EdgeS005G037082F00U_exact : q11EdgeS005G037082X + frequencyEdge 0 = q11EdgeS005G037082F00U := by
  have hBridge1 : q11EdgeS005G037082X = N3.frac (-116836676303473390351) (831065587905948005000) := by simp only [q11EdgeS005G037082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (831065587905948005000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (831065587905948005000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((-116836676303473390351 : Int) * 2 + (1 : Int) * 831065587905948005000) * (831065587905948005000 : Int) = (298696117649500612149 : Int) * 831065587905948005000 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeS005G037082X + frequencyEdge 0) = N3.frac (298696117649500612149) (831065587905948005000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G037082F00U = N3.frac (298696117649500612149) (831065587905948005000) := by simp only [q11EdgeS005G037082F00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (831065587905948005000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (831065587905948005000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (298696117649500612149 : Int) * 831065587905948005000 = (298696117649500612149 : Int) * 831065587905948005000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G037082X + frequencyEdge 0) = q11EdgeS005G037082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G037082F00LogArgument_exact : q11EdgeS005G037082F00U ^ 2 + q11EdgeS005G037082Y ^ 2 = q11EdgeS005G037082F00LogArgument := by
  have hBridge1 : q11EdgeS005G037082F00U = N3.frac (298696117649500612149) (831065587905948005000) := by simp only [q11EdgeS005G037082F00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (831065587905948005000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (831065587905948005000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (690670011401458990954349657763480025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (298696117649500612149 : Int) * (298696117649500612149 : Int) * (690670011401458990954349657763480025000000 : Int) = (89219370698884311097909696047925726398201 : Int) * 831065587905948005000 * 831065587905948005000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G037082F00U * q11EdgeS005G037082F00U) = N3.frac (89219370698884311097909696047925726398201) (690670011401458990954349657763480025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082F00U ^ 2) = (q11EdgeS005G037082F00U * q11EdgeS005G037082F00U) := pow_two q11EdgeS005G037082F00U
  have hBridge8 : (q11EdgeS005G037082F00U ^ 2) = N3.frac (89219370698884311097909696047925726398201) (690670011401458990954349657763480025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((89219370698884311097909696047925726398201 : Int) * 27626800456058359638173986310539201 + (542725404629697741627562500000000 : Int) * 690670011401458990954349657763480025000000) * (690670011401458990954349657763480025000000 : Int) = (102787505814626754638598758547925726398201 : Int) * 690670011401458990954349657763480025000000 * 27626800456058359638173986310539201 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G037082F00U ^ 2) + (q11EdgeS005G037082Y ^ 2)) = N3.frac (102787505814626754638598758547925726398201) (690670011401458990954349657763480025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G037082F00LogArgument = N3.frac (102787505814626754638598758547925726398201) (690670011401458990954349657763480025000000) := by simp only [q11EdgeS005G037082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (690670011401458990954349657763480025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (690670011401458990954349657763480025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (102787505814626754638598758547925726398201 : Int) * 690670011401458990954349657763480025000000 = (102787505814626754638598758547925726398201 : Int) * 690670011401458990954349657763480025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G037082F00U ^ 2) + (q11EdgeS005G037082Y ^ 2)) = q11EdgeS005G037082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G037082F00AtanArgument_exact : q11EdgeS005G037082F00U / q11EdgeS005G037082Y = q11EdgeS005G037082F00AtanArgument := by
  have hBridge1 : q11EdgeS005G037082F00U = N3.frac (298696117649500612149) (831065587905948005000) := by simp only [q11EdgeS005G037082F00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G037082Y = N3.frac (23296467642750000) (166213117581189601) := by simp only [q11EdgeS005G037082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (831065587905948005000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (166213117581189601 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (38827446071250000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (23296467642750000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (298696117649500612149 : Int) * 166213117581189601 * (38827446071250000000 : Int) = (99565372549833537383 : Int) * 831065587905948005000 * (23296467642750000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G037082F00U / q11EdgeS005G037082Y) = N3.frac (99565372549833537383) (38827446071250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G037082F00AtanArgument = N3.frac (99565372549833537383) (38827446071250000000) := by simp only [q11EdgeS005G037082F00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (38827446071250000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (38827446071250000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (99565372549833537383 : Int) * 38827446071250000000 = (99565372549833537383 : Int) * 38827446071250000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G037082F00U / q11EdgeS005G037082Y) = q11EdgeS005G037082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G037082F00LogK : Int := -3
def q11EdgeS005G037082F00LogDown : Rat := ((654529983741 : Rat) / 549755813888)
def q11EdgeS005G037082F00LogUp : Rat := ((1309059967483 : Rat) / 1099511627776)
def q11EdgeS005G037082F00LogY : Rat := ((104774169853 : Rat) / 1204285797629)
theorem q11EdgeS005G037082F00LogK_exact : logRed q11EdgeS005G037082F00LogArgument = q11EdgeS005G037082F00LogK := by
  have hBridge1 : q11EdgeS005G037082F00LogArgument = N3.frac (102787505814626754638598758547925726398201) (690670011401458990954349657763480025000000) := by simp only [q11EdgeS005G037082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (690670011401458990954349657763480025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-99792652059763949849315847529004956158199 : Int) * 102787505814626754638598758547925726398201 + (14851430689796912579756349792507710106985 : Int) * 690670011401458990954349657763480025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G037082F00LogArgument.num = (102787505814626754638598758547925726398201 : Int) ∧ q11EdgeS005G037082F00LogArgument.den = (690670011401458990954349657763480025000000 : Nat) := N3.canonical hInt2 (-99792652059763949849315847529004956158199) (14851430689796912579756349792507710106985) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 136 ≤ 102787505814626754638598758547925726398201 := by decide +kernel
  have hInt6 : (102787505814626754638598758547925726398201 : Nat) < 2 ^ (136 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 102787505814626754638598758547925726398201 = 136 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 138 ≤ 690670011401458990954349657763480025000000 := by decide +kernel
  have hInt9 : (690670011401458990954349657763480025000000 : Nat) < 2 ^ (138 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 690670011401458990954349657763480025000000 = 138 := N3.log2 hInt8 hInt9
  have hInt11 : (-2 : Int) < 0 := by decide +kernel
  have hInt12 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge13 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge13]
  have hBridge16 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge15
  have hBridge17 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge16.trans hBridge14
  have hInt18 : (690670011401458990954349657763480025000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (172667502850364747738587414440870006250000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (102787505814626754638598758547925726398201 : Int) * 4 * (172667502850364747738587414440870006250000 : Int) = (102787505814626754638598758547925726398201 : Int) * 690670011401458990954349657763480025000000 * (1 : Int) := by decide +kernel
  have hBridge23 : (q11EdgeS005G037082F00LogArgument / pow2z (-2 : Int)) = N3.frac (102787505814626754638598758547925726398201) (172667502850364747738587414440870006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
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
  have hInt40 : 0 < (172667502850364747738587414440870006250000 : Int) := by decide +kernel
  have hInt41 : 0 < (3 : Int) := by decide +kernel
  have hInt42 : (102787505814626754638598758547925726398201 : Int) * 3 ≤ (4 : Int) * 172667502850364747738587414440870006250000 := by decide +kernel
  have hBridge43 : (q11EdgeS005G037082F00LogArgument / pow2z (-2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge23, hBridge31] using N3.le hInt40 hInt41 hInt42
  have hInt44 : 0 < (172667502850364747738587414440870006250000 : Int) := by decide +kernel
  have hInt45 : 0 < (3 : Int) := by decide +kernel
  have hInt46 : (102787505814626754638598758547925726398201 : Int) * 3 < (2 : Int) * 172667502850364747738587414440870006250000 := by decide +kernel
  have hBridge47 : (q11EdgeS005G037082F00LogArgument / pow2z (-2 : Int)) < ((2 : Rat) / (3 : Rat)) := by simpa only [hBridge23, hBridge39] using N3.lt hInt44 hInt45 hInt46
  have hInt48 : (136 : Int) - 138 = -2 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G037082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G037082F00LogArgument.den : Int) = -2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 102787505814626754638598758547925726398201 : Int) - (Nat.log2 690670011401458990954349657763480025000000 : Int)) = -2
    rw [hBridge7, hBridge10]
    exact hInt48
  exact root129_logRed_lower q11EdgeS005G037082F00LogArgument (-2) he hBridge43 hBridge47
theorem q11EdgeS005G037082F00LogDown_exact : rdn (q11EdgeS005G037082F00LogArgument / pow2z q11EdgeS005G037082F00LogK) = q11EdgeS005G037082F00LogDown := by
  have hInt1 : (-3 : Int) < 0 := by decide +kernel
  have hInt2 : ((2 : Int) ^ 3) = 8 := by decide +kernel
  have hBridge3 : ((2 : Rat) ^ 3) = 8 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 8) = N3.frac (1) (8) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-3 : Int) = ((1 : Rat) / 8) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 3 = ((1 : Rat) / 8); rw [hBridge3]
  have hBridge6 : pow2z (-3 : Int) = ((1 : Rat) / 8) := hBridge5
  have hBridge7 : pow2z (-3 : Int) = N3.frac (1) (8) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS005G037082F00LogK = pow2z (-3 : Int) := by simp only [q11EdgeS005G037082F00LogK]
  have hBridge9 : pow2z q11EdgeS005G037082F00LogK = N3.frac (1) (8) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS005G037082F00LogArgument = N3.frac (102787505814626754638598758547925726398201) (690670011401458990954349657763480025000000) := by simp only [q11EdgeS005G037082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (690670011401458990954349657763480025000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (86333751425182373869293707220435003125000 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (102787505814626754638598758547925726398201 : Int) * 8 * (86333751425182373869293707220435003125000 : Int) = (102787505814626754638598758547925726398201 : Int) * 690670011401458990954349657763480025000000 * (1 : Int) := by decide +kernel
  have hBridge16 : (q11EdgeS005G037082F00LogArgument / pow2z q11EdgeS005G037082F00LogK) = N3.frac (102787505814626754638598758547925726398201) (86333751425182373869293707220435003125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (86333751425182373869293707220435003125000 : Nat) := by decide +kernel
  have hInt18 : (1309059967482 : Int) * 86333751425182373869293707220435003125000 ≤ (102787505814626754638598758547925726398201 : Int) * 1099511627776 := by decide +kernel
  have hInt19 : (102787505814626754638598758547925726398201 : Int) * 1099511627776 < ((1309059967482 : Int)+1) * 86333751425182373869293707220435003125000 := by decide +kernel
  have hBridge20 : (rdn (q11EdgeS005G037082F00LogArgument / pow2z q11EdgeS005G037082F00LogK)) = N3.frac (1309059967482) 1099511627776 := root129_rdn_cert (1309059967482 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G037082F00LogDown = N3.frac (654529983741) (549755813888) := by simp only [q11EdgeS005G037082F00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1309059967482 : Int) * 549755813888 = (654529983741 : Int) * 1099511627776 := by decide +kernel
  have hBridge25 : (rdn (q11EdgeS005G037082F00LogArgument / pow2z q11EdgeS005G037082F00LogK)) = q11EdgeS005G037082F00LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS005G037082F00LogUp_exact : rup (q11EdgeS005G037082F00LogArgument / pow2z q11EdgeS005G037082F00LogK) = q11EdgeS005G037082F00LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge8 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hInt9 : (-3 : Int) < 0 := by decide +kernel
  have hInt10 : (-(-3 : Int)).toNat = 3 := by decide +kernel
  have hInt11 : (2 : Nat) ^ 3 = 8 := by decide +kernel
  have hBridge12 : (2 : Rat) ^ 3 = 8 := by exact_mod_cast hInt11
  have hBridge13 : pow2z (-3 : Int) = ((1 : Rat) / (8 : Rat)) := by rw [root129_pow2z_neg _ hInt9, hInt10, hBridge12]
  have hBridge14 : pow2z (-3 : Int) = N3.frac (1) (8) := hBridge13.trans hBridge8
  have hBridge15 : pow2z q11EdgeS005G037082F00LogK = pow2z (-3 : Int) := by simp only [q11EdgeS005G037082F00LogK]
  have hBridge16 : pow2z q11EdgeS005G037082F00LogK = N3.frac (1) (8) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS005G037082F00LogArgument = N3.frac (102787505814626754638598758547925726398201) (690670011401458990954349657763480025000000) := by simp only [q11EdgeS005G037082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt18 : (690670011401458990954349657763480025000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (86333751425182373869293707220435003125000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (102787505814626754638598758547925726398201 : Int) * 8 * (86333751425182373869293707220435003125000 : Int) = (102787505814626754638598758547925726398201 : Int) * 690670011401458990954349657763480025000000 * (1 : Int) := by decide +kernel
  have hBridge23 : (q11EdgeS005G037082F00LogArgument / pow2z q11EdgeS005G037082F00LogK) = N3.frac (102787505814626754638598758547925726398201) (86333751425182373869293707220435003125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (86333751425182373869293707220435003125000 : Nat) := by decide +kernel
  have hInt25 : ((1309059967483 : Int)-1) * 86333751425182373869293707220435003125000 < (102787505814626754638598758547925726398201 : Int) * 1099511627776 := by decide +kernel
  have hInt26 : (102787505814626754638598758547925726398201 : Int) * 1099511627776 ≤ (1309059967483 : Int) * 86333751425182373869293707220435003125000 := by decide +kernel
  have hBridge27 : (rup (q11EdgeS005G037082F00LogArgument / pow2z q11EdgeS005G037082F00LogK)) = N3.frac (1309059967483) 1099511627776 := root129_rup_cert (1309059967483 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS005G037082F00LogUp = N3.frac (1309059967483) (1099511627776) := by simp only [q11EdgeS005G037082F00LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt29 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1309059967483 : Int) * 1099511627776 = (1309059967483 : Int) * 1099511627776 := by decide +kernel
  have hBridge32 : (rup (q11EdgeS005G037082F00LogArgument / pow2z q11EdgeS005G037082F00LogK)) = q11EdgeS005G037082F00LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS005G037082F00LogY_exact : logCoordinate q11EdgeS005G037082F00LogDown = q11EdgeS005G037082F00LogY := by
  have hBridge1 : q11EdgeS005G037082F00LogDown = N3.frac (654529983741) (549755813888) := by simp only [q11EdgeS005G037082F00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((654529983741 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (104774169853 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G037082F00LogDown - (1 : Rat)) = N3.frac (104774169853) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((654529983741 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1204285797629 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G037082F00LogDown + (1 : Rat)) = N3.frac (1204285797629) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1204285797629 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1204285797629 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (104774169853 : Int) * 549755813888 * (1204285797629 : Int) = (104774169853 : Int) * 549755813888 * (1204285797629 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G037082F00LogDown - (1 : Rat)) / (q11EdgeS005G037082F00LogDown + (1 : Rat))) = N3.frac (104774169853) (1204285797629) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G037082F00LogDown = ((q11EdgeS005G037082F00LogDown - (1 : Rat)) / (q11EdgeS005G037082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G037082F00LogDown = N3.frac (104774169853) (1204285797629) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G037082F00LogY = N3.frac (104774169853) (1204285797629) := by simp only [q11EdgeS005G037082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1204285797629 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1204285797629 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (104774169853 : Int) * 1204285797629 = (104774169853 : Int) * 1204285797629 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G037082F00LogDown = q11EdgeS005G037082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G037082F00LogH0 : Rat := ((22289393362695244333207578770500055601382725082513444049934763542919071976269986328689175532162573034330219496972209066084428 : Rat) / 22233041856880621000419381728918444807125381233590319201608584709090684014369215297038787259903902813922068616733113257156465)
def q11EdgeS005G037082F00LogH1 : Rat := ((5133304995415016327070262208216058299736023664065489153583244867217989541622104278675511464876506307 : Rat) / 15329915333722015963383616443305187974569745050863583496345200875257165094641065615937387980778957865)
def q11EdgeS005G037082F00LogH2 : Rat := ((2125524779857518158412685413789483099611267264909543824925779916144410181728 : Rat) / 10570137260203838443957137879656474417578187264729794807966321872972146303265)
def q11EdgeS005G037082F00LogH3 : Rat := ((209468369877468583032726322003852070897106288863135 : Rat) / 1457644080444149923185535142699712499622404646686533)
def q11EdgeS005G037082F00LogH4 : Rat := ((16052145746095551808612532 : Rat) / 143580123954720757460142459)
def q11EdgeS005G037082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G037082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G037082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G037082F00LogP1 : Rat := ((10977626668385294041609 : Rat) / 1450304282370916742021641)
def q11EdgeS005G037082F00LogP2 : Rat := ((120508287270444010516525371556123397823308881 : Rat) / 2103382511463419802576529787445472582427712332881)
def q11EdgeS005G037082F00LogP3 : Rat := ((1322894988101462223096889153116967830734377917586510940026073229529 : Rat) / 3050544663839491614417644409713268230181295025896044677623758116297877721)
def q11EdgeS005G037082F00LogP4 : Rat := ((14522247300855857946652878260796395832167326827906874566709278018781975041815027533472161 : Rat) / 4424217989530163337195848901386778636239464661143891340936565909165127011440422977182507353760161)
def q11EdgeS005G037082F00LogP5 : Rat := ((159419809254761620774988502607685041184378997313538665067520568693690042507913992749858535962552651440577147049 : Rat) / 6416462296358043578764612331578194749531134555148721270305507852551423957970913505638899642107908460006369009158185644201)
def q11EdgeS005G037082F00LogP6 : Rat := ((1750051149543967876822719580815765548800539191189463407126082081167933318749660201874998910244312354892207890906458907818071917561841 : Rat) / 9305822746079596897694744184842734475084974627855633774482543788695748585777075946068108830867194968502425566828870794245358982187398408668153841)
theorem q11EdgeS005G037082F00LogH6_exact : hsum (q11EdgeS005G037082F00LogY ^ 2) 6 0 = q11EdgeS005G037082F00LogH6 := by
  have hBridge1 : q11EdgeS005G037082F00LogY = N3.frac (104774169853) (1204285797629) := by simp only [q11EdgeS005G037082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1204285797629 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1204285797629 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1450304282370916742021641 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (104774169853 : Int) * (104774169853 : Int) * (1450304282370916742021641 : Int) = (10977626668385294041609 : Int) * 1204285797629 * 1204285797629 := by decide +kernel
  have hBridge6 : (q11EdgeS005G037082F00LogY * q11EdgeS005G037082F00LogY) = N3.frac (10977626668385294041609) (1450304282370916742021641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082F00LogY ^ 2) = (q11EdgeS005G037082F00LogY * q11EdgeS005G037082F00LogY) := pow_two q11EdgeS005G037082F00LogY
  have hBridge8 : (q11EdgeS005G037082F00LogY ^ 2) = N3.frac (10977626668385294041609) (1450304282370916742021641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G037082F00LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G037082F00LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G037082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G037082F00LogH5_exact : hsum (q11EdgeS005G037082F00LogY ^ 2) 5 1 = q11EdgeS005G037082F00LogH5 := by
  have hBridge1 : q11EdgeS005G037082F00LogY = N3.frac (104774169853) (1204285797629) := by simp only [q11EdgeS005G037082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1204285797629 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1204285797629 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1450304282370916742021641 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (104774169853 : Int) * (104774169853 : Int) * (1450304282370916742021641 : Int) = (10977626668385294041609 : Int) * 1204285797629 * 1204285797629 := by decide +kernel
  have hBridge6 : (q11EdgeS005G037082F00LogY * q11EdgeS005G037082F00LogY) = N3.frac (10977626668385294041609) (1450304282370916742021641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082F00LogY ^ 2) = (q11EdgeS005G037082F00LogY * q11EdgeS005G037082F00LogY) := pow_two q11EdgeS005G037082F00LogY
  have hBridge8 : (q11EdgeS005G037082F00LogY ^ 2) = N3.frac (10977626668385294041609) (1450304282370916742021641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G037082F00LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G037082F00LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G037082F00LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G037082F00LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1450304282370916742021641 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (10977626668385294041609 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1450304282370916742021641 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G037082F00LogY ^ 2) * q11EdgeS005G037082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G037082F00LogY ^ 2) * q11EdgeS005G037082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G037082F00LogY ^ 2) * q11EdgeS005G037082F00LogH6)) = q11EdgeS005G037082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G037082F00LogY ^ 2) 5 0 q11EdgeS005G037082F00LogH6 q11EdgeS005G037082F00LogH5 q11EdgeS005G037082F00LogH6_exact hBridge32
theorem q11EdgeS005G037082F00LogH4_exact : hsum (q11EdgeS005G037082F00LogY ^ 2) 4 2 = q11EdgeS005G037082F00LogH4 := by
  have hBridge1 : q11EdgeS005G037082F00LogY = N3.frac (104774169853) (1204285797629) := by simp only [q11EdgeS005G037082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1204285797629 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1204285797629 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1450304282370916742021641 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (104774169853 : Int) * (104774169853 : Int) * (1450304282370916742021641 : Int) = (10977626668385294041609 : Int) * 1204285797629 * 1204285797629 := by decide +kernel
  have hBridge6 : (q11EdgeS005G037082F00LogY * q11EdgeS005G037082F00LogY) = N3.frac (10977626668385294041609) (1450304282370916742021641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082F00LogY ^ 2) = (q11EdgeS005G037082F00LogY * q11EdgeS005G037082F00LogY) := pow_two q11EdgeS005G037082F00LogY
  have hBridge8 : (q11EdgeS005G037082F00LogY ^ 2) = N3.frac (10977626668385294041609) (1450304282370916742021641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G037082F00LogH4 = N3.frac (16052145746095551808612532) (143580123954720757460142459) := by simp only [q11EdgeS005G037082F00LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G037082F00LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G037082F00LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1450304282370916742021641 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (15953347106080084162238051 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (10977626668385294041609 : Int) * (1 : Int) * (15953347106080084162238051 : Int) = (10977626668385294041609 : Int) * 1450304282370916742021641 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G037082F00LogY ^ 2) * q11EdgeS005G037082F00LogH5) = N3.frac (10977626668385294041609) (15953347106080084162238051) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (15953347106080084162238051 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (143580123954720757460142459 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 15953347106080084162238051 + (10977626668385294041609 : Int) * 9) * (143580123954720757460142459 : Int) = (16052145746095551808612532 : Int) * 9 * 15953347106080084162238051 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G037082F00LogY ^ 2) * q11EdgeS005G037082F00LogH5)) = N3.frac (16052145746095551808612532) (143580123954720757460142459) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (143580123954720757460142459 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (143580123954720757460142459 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (16052145746095551808612532 : Int) * 143580123954720757460142459 = (16052145746095551808612532 : Int) * 143580123954720757460142459 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G037082F00LogY ^ 2) * q11EdgeS005G037082F00LogH5)) = q11EdgeS005G037082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G037082F00LogY ^ 2) 4 1 q11EdgeS005G037082F00LogH5 q11EdgeS005G037082F00LogH4 q11EdgeS005G037082F00LogH5_exact hBridge32
theorem q11EdgeS005G037082F00LogH3_exact : hsum (q11EdgeS005G037082F00LogY ^ 2) 3 3 = q11EdgeS005G037082F00LogH3 := by
  have hBridge1 : q11EdgeS005G037082F00LogY = N3.frac (104774169853) (1204285797629) := by simp only [q11EdgeS005G037082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1204285797629 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1204285797629 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1450304282370916742021641 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (104774169853 : Int) * (104774169853 : Int) * (1450304282370916742021641 : Int) = (10977626668385294041609 : Int) * 1204285797629 * 1204285797629 := by decide +kernel
  have hBridge6 : (q11EdgeS005G037082F00LogY * q11EdgeS005G037082F00LogY) = N3.frac (10977626668385294041609) (1450304282370916742021641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082F00LogY ^ 2) = (q11EdgeS005G037082F00LogY * q11EdgeS005G037082F00LogY) := pow_two q11EdgeS005G037082F00LogY
  have hBridge8 : (q11EdgeS005G037082F00LogY ^ 2) = N3.frac (10977626668385294041609) (1450304282370916742021641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G037082F00LogH3 = N3.frac (209468369877468583032726322003852070897106288863135) (1457644080444149923185535142699712499622404646686533) := by simp only [q11EdgeS005G037082F00LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G037082F00LogH4 = N3.frac (16052145746095551808612532) (143580123954720757460142459) := by simp only [q11EdgeS005G037082F00LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1450304282370916742021641 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (143580123954720757460142459 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (208234868634878560455076448957101785660343520955219 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (10977626668385294041609 : Int) * (16052145746095551808612532 : Int) * (208234868634878560455076448957101785660343520955219 : Int) = (176214463227146082521410435250040748108966843988 : Int) * 1450304282370916742021641 * 143580123954720757460142459 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G037082F00LogY ^ 2) * q11EdgeS005G037082F00LogH4) = N3.frac (176214463227146082521410435250040748108966843988) (208234868634878560455076448957101785660343520955219) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (208234868634878560455076448957101785660343520955219 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1457644080444149923185535142699712499622404646686533 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 208234868634878560455076448957101785660343520955219 + (176214463227146082521410435250040748108966843988 : Int) * 7) * (1457644080444149923185535142699712499622404646686533 : Int) = (209468369877468583032726322003852070897106288863135 : Int) * 7 * 208234868634878560455076448957101785660343520955219 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G037082F00LogY ^ 2) * q11EdgeS005G037082F00LogH4)) = N3.frac (209468369877468583032726322003852070897106288863135) (1457644080444149923185535142699712499622404646686533) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1457644080444149923185535142699712499622404646686533 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1457644080444149923185535142699712499622404646686533 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (209468369877468583032726322003852070897106288863135 : Int) * 1457644080444149923185535142699712499622404646686533 = (209468369877468583032726322003852070897106288863135 : Int) * 1457644080444149923185535142699712499622404646686533 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G037082F00LogY ^ 2) * q11EdgeS005G037082F00LogH4)) = q11EdgeS005G037082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G037082F00LogY ^ 2) 3 2 q11EdgeS005G037082F00LogH4 q11EdgeS005G037082F00LogH3 q11EdgeS005G037082F00LogH4_exact hBridge32
theorem q11EdgeS005G037082F00LogH2_exact : hsum (q11EdgeS005G037082F00LogY ^ 2) 2 4 = q11EdgeS005G037082F00LogH2 := by
  have hBridge1 : q11EdgeS005G037082F00LogY = N3.frac (104774169853) (1204285797629) := by simp only [q11EdgeS005G037082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1204285797629 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1204285797629 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1450304282370916742021641 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (104774169853 : Int) * (104774169853 : Int) * (1450304282370916742021641 : Int) = (10977626668385294041609 : Int) * 1204285797629 * 1204285797629 := by decide +kernel
  have hBridge6 : (q11EdgeS005G037082F00LogY * q11EdgeS005G037082F00LogY) = N3.frac (10977626668385294041609) (1450304282370916742021641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082F00LogY ^ 2) = (q11EdgeS005G037082F00LogY * q11EdgeS005G037082F00LogY) := pow_two q11EdgeS005G037082F00LogY
  have hBridge8 : (q11EdgeS005G037082F00LogY ^ 2) = N3.frac (10977626668385294041609) (1450304282370916742021641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G037082F00LogH2 = N3.frac (2125524779857518158412685413789483099611267264909543824925779916144410181728) (10570137260203838443957137879656474417578187264729794807966321872972146303265) := by simp only [q11EdgeS005G037082F00LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G037082F00LogH3 = N3.frac (209468369877468583032726322003852070897106288863135) (1457644080444149923185535142699712499622404646686533) := by simp only [q11EdgeS005G037082F00LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1450304282370916742021641 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1457644080444149923185535142699712499622404646686533 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2114027452040767688791427575931294883515637452945958961593264374594429260653 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (10977626668385294041609 : Int) * (209468369877468583032726322003852070897106288863135 : Int) * (2114027452040767688791427575931294883515637452945958961593264374594429260653 : Int) = (2299465563350093924251567571637643219125962392716972666503108309996184215 : Int) * 1450304282370916742021641 * 1457644080444149923185535142699712499622404646686533 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G037082F00LogY ^ 2) * q11EdgeS005G037082F00LogH3) = N3.frac (2299465563350093924251567571637643219125962392716972666503108309996184215) (2114027452040767688791427575931294883515637452945958961593264374594429260653) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2114027452040767688791427575931294883515637452945958961593264374594429260653 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (10570137260203838443957137879656474417578187264729794807966321872972146303265 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 2114027452040767688791427575931294883515637452945958961593264374594429260653 + (2299465563350093924251567571637643219125962392716972666503108309996184215 : Int) * 5) * (10570137260203838443957137879656474417578187264729794807966321872972146303265 : Int) = (2125524779857518158412685413789483099611267264909543824925779916144410181728 : Int) * 5 * 2114027452040767688791427575931294883515637452945958961593264374594429260653 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G037082F00LogY ^ 2) * q11EdgeS005G037082F00LogH3)) = N3.frac (2125524779857518158412685413789483099611267264909543824925779916144410181728) (10570137260203838443957137879656474417578187264729794807966321872972146303265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10570137260203838443957137879656474417578187264729794807966321872972146303265 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (10570137260203838443957137879656474417578187264729794807966321872972146303265 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2125524779857518158412685413789483099611267264909543824925779916144410181728 : Int) * 10570137260203838443957137879656474417578187264729794807966321872972146303265 = (2125524779857518158412685413789483099611267264909543824925779916144410181728 : Int) * 10570137260203838443957137879656474417578187264729794807966321872972146303265 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G037082F00LogY ^ 2) * q11EdgeS005G037082F00LogH3)) = q11EdgeS005G037082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G037082F00LogY ^ 2) 2 3 q11EdgeS005G037082F00LogH3 q11EdgeS005G037082F00LogH2 q11EdgeS005G037082F00LogH3_exact hBridge32
theorem q11EdgeS005G037082F00LogH1_exact : hsum (q11EdgeS005G037082F00LogY ^ 2) 1 5 = q11EdgeS005G037082F00LogH1 := by
  have hBridge1 : q11EdgeS005G037082F00LogY = N3.frac (104774169853) (1204285797629) := by simp only [q11EdgeS005G037082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1204285797629 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1204285797629 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1450304282370916742021641 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (104774169853 : Int) * (104774169853 : Int) * (1450304282370916742021641 : Int) = (10977626668385294041609 : Int) * 1204285797629 * 1204285797629 := by decide +kernel
  have hBridge6 : (q11EdgeS005G037082F00LogY * q11EdgeS005G037082F00LogY) = N3.frac (10977626668385294041609) (1450304282370916742021641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082F00LogY ^ 2) = (q11EdgeS005G037082F00LogY * q11EdgeS005G037082F00LogY) := pow_two q11EdgeS005G037082F00LogY
  have hBridge8 : (q11EdgeS005G037082F00LogY ^ 2) = N3.frac (10977626668385294041609) (1450304282370916742021641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G037082F00LogH1 = N3.frac (5133304995415016327070262208216058299736023664065489153583244867217989541622104278675511464876506307) (15329915333722015963383616443305187974569745050863583496345200875257165094641065615937387980778957865) := by simp only [q11EdgeS005G037082F00LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G037082F00LogH2 = N3.frac (2125524779857518158412685413789483099611267264909543824925779916144410181728) (10570137260203838443957137879656474417578187264729794807966321872972146303265) := by simp only [q11EdgeS005G037082F00LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1450304282370916742021641 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (10570137260203838443957137879656474417578187264729794807966321872972146303265 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (15329915333722015963383616443305187974569745050863583496345200875257165094641065615937387980778957865 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (10977626668385294041609 : Int) * (2125524779857518158412685413789483099611267264909543824925779916144410181728 : Int) * (15329915333722015963383616443305187974569745050863583496345200875257165094641065615937387980778957865 : Int) = (23333217507677672609056727114328974879441980444294654801511242132267843408415740029715471283520352 : Int) * 1450304282370916742021641 * 10570137260203838443957137879656474417578187264729794807966321872972146303265 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G037082F00LogY ^ 2) * q11EdgeS005G037082F00LogH2) = N3.frac (23333217507677672609056727114328974879441980444294654801511242132267843408415740029715471283520352) (15329915333722015963383616443305187974569745050863583496345200875257165094641065615937387980778957865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (15329915333722015963383616443305187974569745050863583496345200875257165094641065615937387980778957865 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (15329915333722015963383616443305187974569745050863583496345200875257165094641065615937387980778957865 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 15329915333722015963383616443305187974569745050863583496345200875257165094641065615937387980778957865 + (23333217507677672609056727114328974879441980444294654801511242132267843408415740029715471283520352 : Int) * 3) * (15329915333722015963383616443305187974569745050863583496345200875257165094641065615937387980778957865 : Int) = (5133304995415016327070262208216058299736023664065489153583244867217989541622104278675511464876506307 : Int) * 3 * 15329915333722015963383616443305187974569745050863583496345200875257165094641065615937387980778957865 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G037082F00LogY ^ 2) * q11EdgeS005G037082F00LogH2)) = N3.frac (5133304995415016327070262208216058299736023664065489153583244867217989541622104278675511464876506307) (15329915333722015963383616443305187974569745050863583496345200875257165094641065615937387980778957865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (15329915333722015963383616443305187974569745050863583496345200875257165094641065615937387980778957865 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (15329915333722015963383616443305187974569745050863583496345200875257165094641065615937387980778957865 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (5133304995415016327070262208216058299736023664065489153583244867217989541622104278675511464876506307 : Int) * 15329915333722015963383616443305187974569745050863583496345200875257165094641065615937387980778957865 = (5133304995415016327070262208216058299736023664065489153583244867217989541622104278675511464876506307 : Int) * 15329915333722015963383616443305187974569745050863583496345200875257165094641065615937387980778957865 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G037082F00LogY ^ 2) * q11EdgeS005G037082F00LogH2)) = q11EdgeS005G037082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G037082F00LogY ^ 2) 1 4 q11EdgeS005G037082F00LogH2 q11EdgeS005G037082F00LogH1 q11EdgeS005G037082F00LogH2_exact hBridge32
theorem q11EdgeS005G037082F00LogH0_exact : hsum (q11EdgeS005G037082F00LogY ^ 2) 0 6 = q11EdgeS005G037082F00LogH0 := by
  have hBridge1 : q11EdgeS005G037082F00LogY = N3.frac (104774169853) (1204285797629) := by simp only [q11EdgeS005G037082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1204285797629 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1204285797629 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1450304282370916742021641 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (104774169853 : Int) * (104774169853 : Int) * (1450304282370916742021641 : Int) = (10977626668385294041609 : Int) * 1204285797629 * 1204285797629 := by decide +kernel
  have hBridge6 : (q11EdgeS005G037082F00LogY * q11EdgeS005G037082F00LogY) = N3.frac (10977626668385294041609) (1450304282370916742021641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082F00LogY ^ 2) = (q11EdgeS005G037082F00LogY * q11EdgeS005G037082F00LogY) := pow_two q11EdgeS005G037082F00LogY
  have hBridge8 : (q11EdgeS005G037082F00LogY ^ 2) = N3.frac (10977626668385294041609) (1450304282370916742021641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G037082F00LogH0 = N3.frac (22289393362695244333207578770500055601382725082513444049934763542919071976269986328689175532162573034330219496972209066084428) (22233041856880621000419381728918444807125381233590319201608584709090684014369215297038787259903902813922068616733113257156465) := by simp only [q11EdgeS005G037082F00LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G037082F00LogH1 = N3.frac (5133304995415016327070262208216058299736023664065489153583244867217989541622104278675511464876506307) (15329915333722015963383616443305187974569745050863583496345200875257165094641065615937387980778957865) := by simp only [q11EdgeS005G037082F00LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1450304282370916742021641 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (15329915333722015963383616443305187974569745050863583496345200875257165094641065615937387980778957865 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (22233041856880621000419381728918444807125381233590319201608584709090684014369215297038787259903902813922068616733113257156465 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (10977626668385294041609 : Int) * (5133304995415016327070262208216058299736023664065489153583244867217989541622104278675511464876506307 : Int) * (22233041856880621000419381728918444807125381233590319201608584709090684014369215297038787259903902813922068616733113257156465 : Int) = (56351505814623332788197041581610794257343848923124848326178833828387961900771031650388272258670220408150880239095808927963 : Int) * 1450304282370916742021641 * 15329915333722015963383616443305187974569745050863583496345200875257165094641065615937387980778957865 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G037082F00LogY ^ 2) * q11EdgeS005G037082F00LogH1) = N3.frac (56351505814623332788197041581610794257343848923124848326178833828387961900771031650388272258670220408150880239095808927963) (22233041856880621000419381728918444807125381233590319201608584709090684014369215297038787259903902813922068616733113257156465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (22233041856880621000419381728918444807125381233590319201608584709090684014369215297038787259903902813922068616733113257156465 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (22233041856880621000419381728918444807125381233590319201608584709090684014369215297038787259903902813922068616733113257156465 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 22233041856880621000419381728918444807125381233590319201608584709090684014369215297038787259903902813922068616733113257156465 + (56351505814623332788197041581610794257343848923124848326178833828387961900771031650388272258670220408150880239095808927963 : Int) * 1) * (22233041856880621000419381728918444807125381233590319201608584709090684014369215297038787259903902813922068616733113257156465 : Int) = (22289393362695244333207578770500055601382725082513444049934763542919071976269986328689175532162573034330219496972209066084428 : Int) * 1 * 22233041856880621000419381728918444807125381233590319201608584709090684014369215297038787259903902813922068616733113257156465 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G037082F00LogY ^ 2) * q11EdgeS005G037082F00LogH1)) = N3.frac (22289393362695244333207578770500055601382725082513444049934763542919071976269986328689175532162573034330219496972209066084428) (22233041856880621000419381728918444807125381233590319201608584709090684014369215297038787259903902813922068616733113257156465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (22233041856880621000419381728918444807125381233590319201608584709090684014369215297038787259903902813922068616733113257156465 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (22233041856880621000419381728918444807125381233590319201608584709090684014369215297038787259903902813922068616733113257156465 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (22289393362695244333207578770500055601382725082513444049934763542919071976269986328689175532162573034330219496972209066084428 : Int) * 22233041856880621000419381728918444807125381233590319201608584709090684014369215297038787259903902813922068616733113257156465 = (22289393362695244333207578770500055601382725082513444049934763542919071976269986328689175532162573034330219496972209066084428 : Int) * 22233041856880621000419381728918444807125381233590319201608584709090684014369215297038787259903902813922068616733113257156465 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G037082F00LogY ^ 2) * q11EdgeS005G037082F00LogH1)) = q11EdgeS005G037082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G037082F00LogY ^ 2) 0 5 q11EdgeS005G037082F00LogH1 q11EdgeS005G037082F00LogH0 q11EdgeS005G037082F00LogH1_exact hBridge32
theorem q11EdgeS005G037082F00LogP0_exact : (q11EdgeS005G037082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G037082F00LogP0 := by
  have hBridge1 : q11EdgeS005G037082F00LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G037082F00LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G037082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G037082F00LogP1_exact : (q11EdgeS005G037082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G037082F00LogP1 := by
  have hBridge1 : q11EdgeS005G037082F00LogP1 = N3.frac (10977626668385294041609) (1450304282370916742021641) := by simp only [q11EdgeS005G037082F00LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G037082F00LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G037082F00LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G037082F00LogY = N3.frac (104774169853) (1204285797629) := by simp only [q11EdgeS005G037082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1204285797629 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1204285797629 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1450304282370916742021641 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (104774169853 : Int) * (104774169853 : Int) * (1450304282370916742021641 : Int) = (10977626668385294041609 : Int) * 1204285797629 * 1204285797629 := by decide +kernel
  have hBridge8 : (q11EdgeS005G037082F00LogY * q11EdgeS005G037082F00LogY) = N3.frac (10977626668385294041609) (1450304282370916742021641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G037082F00LogY ^ 2) = (q11EdgeS005G037082F00LogY * q11EdgeS005G037082F00LogY) := pow_two q11EdgeS005G037082F00LogY
  have hBridge10 : (q11EdgeS005G037082F00LogY ^ 2) = N3.frac (10977626668385294041609) (1450304282370916742021641) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1450304282370916742021641 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1450304282370916742021641 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (10977626668385294041609 : Int) * (1450304282370916742021641 : Int) = (10977626668385294041609 : Int) * 1 * 1450304282370916742021641 := by decide +kernel
  have hBridge15 : (q11EdgeS005G037082F00LogP0 * (q11EdgeS005G037082F00LogY ^ 2)) = N3.frac (10977626668385294041609) (1450304282370916742021641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1450304282370916742021641 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1450304282370916742021641 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (10977626668385294041609 : Int) * 1450304282370916742021641 = (10977626668385294041609 : Int) * 1450304282370916742021641 := by decide +kernel
  have hBridge19 : (q11EdgeS005G037082F00LogP0 * (q11EdgeS005G037082F00LogY ^ 2)) = q11EdgeS005G037082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G037082F00LogY ^ 2) 0 q11EdgeS005G037082F00LogP0 q11EdgeS005G037082F00LogP1 q11EdgeS005G037082F00LogP0_exact hBridge19
theorem q11EdgeS005G037082F00LogP2_exact : (q11EdgeS005G037082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G037082F00LogP2 := by
  have hBridge1 : q11EdgeS005G037082F00LogP2 = N3.frac (120508287270444010516525371556123397823308881) (2103382511463419802576529787445472582427712332881) := by simp only [q11EdgeS005G037082F00LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G037082F00LogP1 = N3.frac (10977626668385294041609) (1450304282370916742021641) := by simp only [q11EdgeS005G037082F00LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G037082F00LogY = N3.frac (104774169853) (1204285797629) := by simp only [q11EdgeS005G037082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1204285797629 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1204285797629 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1450304282370916742021641 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (104774169853 : Int) * (104774169853 : Int) * (1450304282370916742021641 : Int) = (10977626668385294041609 : Int) * 1204285797629 * 1204285797629 := by decide +kernel
  have hBridge8 : (q11EdgeS005G037082F00LogY * q11EdgeS005G037082F00LogY) = N3.frac (10977626668385294041609) (1450304282370916742021641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G037082F00LogY ^ 2) = (q11EdgeS005G037082F00LogY * q11EdgeS005G037082F00LogY) := pow_two q11EdgeS005G037082F00LogY
  have hBridge10 : (q11EdgeS005G037082F00LogY ^ 2) = N3.frac (10977626668385294041609) (1450304282370916742021641) := hBridge9.trans hBridge8
  have hInt11 : (1450304282370916742021641 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1450304282370916742021641 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2103382511463419802576529787445472582427712332881 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (10977626668385294041609 : Int) * (10977626668385294041609 : Int) * (2103382511463419802576529787445472582427712332881 : Int) = (120508287270444010516525371556123397823308881 : Int) * 1450304282370916742021641 * 1450304282370916742021641 := by decide +kernel
  have hBridge15 : (q11EdgeS005G037082F00LogP1 * (q11EdgeS005G037082F00LogY ^ 2)) = N3.frac (120508287270444010516525371556123397823308881) (2103382511463419802576529787445472582427712332881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2103382511463419802576529787445472582427712332881 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2103382511463419802576529787445472582427712332881 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (120508287270444010516525371556123397823308881 : Int) * 2103382511463419802576529787445472582427712332881 = (120508287270444010516525371556123397823308881 : Int) * 2103382511463419802576529787445472582427712332881 := by decide +kernel
  have hBridge19 : (q11EdgeS005G037082F00LogP1 * (q11EdgeS005G037082F00LogY ^ 2)) = q11EdgeS005G037082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G037082F00LogY ^ 2) 1 q11EdgeS005G037082F00LogP1 q11EdgeS005G037082F00LogP2 q11EdgeS005G037082F00LogP1_exact hBridge19
theorem q11EdgeS005G037082F00LogP3_exact : (q11EdgeS005G037082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G037082F00LogP3 := by
  have hBridge1 : q11EdgeS005G037082F00LogP3 = N3.frac (1322894988101462223096889153116967830734377917586510940026073229529) (3050544663839491614417644409713268230181295025896044677623758116297877721) := by simp only [q11EdgeS005G037082F00LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G037082F00LogP2 = N3.frac (120508287270444010516525371556123397823308881) (2103382511463419802576529787445472582427712332881) := by simp only [q11EdgeS005G037082F00LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G037082F00LogY = N3.frac (104774169853) (1204285797629) := by simp only [q11EdgeS005G037082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1204285797629 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1204285797629 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1450304282370916742021641 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (104774169853 : Int) * (104774169853 : Int) * (1450304282370916742021641 : Int) = (10977626668385294041609 : Int) * 1204285797629 * 1204285797629 := by decide +kernel
  have hBridge8 : (q11EdgeS005G037082F00LogY * q11EdgeS005G037082F00LogY) = N3.frac (10977626668385294041609) (1450304282370916742021641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G037082F00LogY ^ 2) = (q11EdgeS005G037082F00LogY * q11EdgeS005G037082F00LogY) := pow_two q11EdgeS005G037082F00LogY
  have hBridge10 : (q11EdgeS005G037082F00LogY ^ 2) = N3.frac (10977626668385294041609) (1450304282370916742021641) := hBridge9.trans hBridge8
  have hInt11 : (2103382511463419802576529787445472582427712332881 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1450304282370916742021641 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3050544663839491614417644409713268230181295025896044677623758116297877721 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (120508287270444010516525371556123397823308881 : Int) * (10977626668385294041609 : Int) * (3050544663839491614417644409713268230181295025896044677623758116297877721 : Int) = (1322894988101462223096889153116967830734377917586510940026073229529 : Int) * 2103382511463419802576529787445472582427712332881 * 1450304282370916742021641 := by decide +kernel
  have hBridge15 : (q11EdgeS005G037082F00LogP2 * (q11EdgeS005G037082F00LogY ^ 2)) = N3.frac (1322894988101462223096889153116967830734377917586510940026073229529) (3050544663839491614417644409713268230181295025896044677623758116297877721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3050544663839491614417644409713268230181295025896044677623758116297877721 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3050544663839491614417644409713268230181295025896044677623758116297877721 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1322894988101462223096889153116967830734377917586510940026073229529 : Int) * 3050544663839491614417644409713268230181295025896044677623758116297877721 = (1322894988101462223096889153116967830734377917586510940026073229529 : Int) * 3050544663839491614417644409713268230181295025896044677623758116297877721 := by decide +kernel
  have hBridge19 : (q11EdgeS005G037082F00LogP2 * (q11EdgeS005G037082F00LogY ^ 2)) = q11EdgeS005G037082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G037082F00LogY ^ 2) 2 q11EdgeS005G037082F00LogP2 q11EdgeS005G037082F00LogP3 q11EdgeS005G037082F00LogP2_exact hBridge19
theorem q11EdgeS005G037082F00LogP4_exact : (q11EdgeS005G037082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G037082F00LogP4 := by
  have hBridge1 : q11EdgeS005G037082F00LogP4 = N3.frac (14522247300855857946652878260796395832167326827906874566709278018781975041815027533472161) (4424217989530163337195848901386778636239464661143891340936565909165127011440422977182507353760161) := by simp only [q11EdgeS005G037082F00LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G037082F00LogP3 = N3.frac (1322894988101462223096889153116967830734377917586510940026073229529) (3050544663839491614417644409713268230181295025896044677623758116297877721) := by simp only [q11EdgeS005G037082F00LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G037082F00LogY = N3.frac (104774169853) (1204285797629) := by simp only [q11EdgeS005G037082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1204285797629 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1204285797629 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1450304282370916742021641 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (104774169853 : Int) * (104774169853 : Int) * (1450304282370916742021641 : Int) = (10977626668385294041609 : Int) * 1204285797629 * 1204285797629 := by decide +kernel
  have hBridge8 : (q11EdgeS005G037082F00LogY * q11EdgeS005G037082F00LogY) = N3.frac (10977626668385294041609) (1450304282370916742021641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G037082F00LogY ^ 2) = (q11EdgeS005G037082F00LogY * q11EdgeS005G037082F00LogY) := pow_two q11EdgeS005G037082F00LogY
  have hBridge10 : (q11EdgeS005G037082F00LogY ^ 2) = N3.frac (10977626668385294041609) (1450304282370916742021641) := hBridge9.trans hBridge8
  have hInt11 : (3050544663839491614417644409713268230181295025896044677623758116297877721 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1450304282370916742021641 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4424217989530163337195848901386778636239464661143891340936565909165127011440422977182507353760161 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1322894988101462223096889153116967830734377917586510940026073229529 : Int) * (10977626668385294041609 : Int) * (4424217989530163337195848901386778636239464661143891340936565909165127011440422977182507353760161 : Int) = (14522247300855857946652878260796395832167326827906874566709278018781975041815027533472161 : Int) * 3050544663839491614417644409713268230181295025896044677623758116297877721 * 1450304282370916742021641 := by decide +kernel
  have hBridge15 : (q11EdgeS005G037082F00LogP3 * (q11EdgeS005G037082F00LogY ^ 2)) = N3.frac (14522247300855857946652878260796395832167326827906874566709278018781975041815027533472161) (4424217989530163337195848901386778636239464661143891340936565909165127011440422977182507353760161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4424217989530163337195848901386778636239464661143891340936565909165127011440422977182507353760161 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4424217989530163337195848901386778636239464661143891340936565909165127011440422977182507353760161 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (14522247300855857946652878260796395832167326827906874566709278018781975041815027533472161 : Int) * 4424217989530163337195848901386778636239464661143891340936565909165127011440422977182507353760161 = (14522247300855857946652878260796395832167326827906874566709278018781975041815027533472161 : Int) * 4424217989530163337195848901386778636239464661143891340936565909165127011440422977182507353760161 := by decide +kernel
  have hBridge19 : (q11EdgeS005G037082F00LogP3 * (q11EdgeS005G037082F00LogY ^ 2)) = q11EdgeS005G037082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G037082F00LogY ^ 2) 3 q11EdgeS005G037082F00LogP3 q11EdgeS005G037082F00LogP4 q11EdgeS005G037082F00LogP3_exact hBridge19
theorem q11EdgeS005G037082F00LogP5_exact : (q11EdgeS005G037082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G037082F00LogP5 := by
  have hBridge1 : q11EdgeS005G037082F00LogP5 = N3.frac (159419809254761620774988502607685041184378997313538665067520568693690042507913992749858535962552651440577147049) (6416462296358043578764612331578194749531134555148721270305507852551423957970913505638899642107908460006369009158185644201) := by simp only [q11EdgeS005G037082F00LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G037082F00LogP4 = N3.frac (14522247300855857946652878260796395832167326827906874566709278018781975041815027533472161) (4424217989530163337195848901386778636239464661143891340936565909165127011440422977182507353760161) := by simp only [q11EdgeS005G037082F00LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G037082F00LogY = N3.frac (104774169853) (1204285797629) := by simp only [q11EdgeS005G037082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1204285797629 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1204285797629 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1450304282370916742021641 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (104774169853 : Int) * (104774169853 : Int) * (1450304282370916742021641 : Int) = (10977626668385294041609 : Int) * 1204285797629 * 1204285797629 := by decide +kernel
  have hBridge8 : (q11EdgeS005G037082F00LogY * q11EdgeS005G037082F00LogY) = N3.frac (10977626668385294041609) (1450304282370916742021641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G037082F00LogY ^ 2) = (q11EdgeS005G037082F00LogY * q11EdgeS005G037082F00LogY) := pow_two q11EdgeS005G037082F00LogY
  have hBridge10 : (q11EdgeS005G037082F00LogY ^ 2) = N3.frac (10977626668385294041609) (1450304282370916742021641) := hBridge9.trans hBridge8
  have hInt11 : (4424217989530163337195848901386778636239464661143891340936565909165127011440422977182507353760161 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1450304282370916742021641 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (6416462296358043578764612331578194749531134555148721270305507852551423957970913505638899642107908460006369009158185644201 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (14522247300855857946652878260796395832167326827906874566709278018781975041815027533472161 : Int) * (10977626668385294041609 : Int) * (6416462296358043578764612331578194749531134555148721270305507852551423957970913505638899642107908460006369009158185644201 : Int) = (159419809254761620774988502607685041184378997313538665067520568693690042507913992749858535962552651440577147049 : Int) * 4424217989530163337195848901386778636239464661143891340936565909165127011440422977182507353760161 * 1450304282370916742021641 := by decide +kernel
  have hBridge15 : (q11EdgeS005G037082F00LogP4 * (q11EdgeS005G037082F00LogY ^ 2)) = N3.frac (159419809254761620774988502607685041184378997313538665067520568693690042507913992749858535962552651440577147049) (6416462296358043578764612331578194749531134555148721270305507852551423957970913505638899642107908460006369009158185644201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6416462296358043578764612331578194749531134555148721270305507852551423957970913505638899642107908460006369009158185644201 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (6416462296358043578764612331578194749531134555148721270305507852551423957970913505638899642107908460006369009158185644201 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (159419809254761620774988502607685041184378997313538665067520568693690042507913992749858535962552651440577147049 : Int) * 6416462296358043578764612331578194749531134555148721270305507852551423957970913505638899642107908460006369009158185644201 = (159419809254761620774988502607685041184378997313538665067520568693690042507913992749858535962552651440577147049 : Int) * 6416462296358043578764612331578194749531134555148721270305507852551423957970913505638899642107908460006369009158185644201 := by decide +kernel
  have hBridge19 : (q11EdgeS005G037082F00LogP4 * (q11EdgeS005G037082F00LogY ^ 2)) = q11EdgeS005G037082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G037082F00LogY ^ 2) 4 q11EdgeS005G037082F00LogP4 q11EdgeS005G037082F00LogP5 q11EdgeS005G037082F00LogP4_exact hBridge19
theorem q11EdgeS005G037082F00LogP6_exact : (q11EdgeS005G037082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G037082F00LogP6 := by
  have hBridge1 : q11EdgeS005G037082F00LogP6 = N3.frac (1750051149543967876822719580815765548800539191189463407126082081167933318749660201874998910244312354892207890906458907818071917561841) (9305822746079596897694744184842734475084974627855633774482543788695748585777075946068108830867194968502425566828870794245358982187398408668153841) := by simp only [q11EdgeS005G037082F00LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G037082F00LogP5 = N3.frac (159419809254761620774988502607685041184378997313538665067520568693690042507913992749858535962552651440577147049) (6416462296358043578764612331578194749531134555148721270305507852551423957970913505638899642107908460006369009158185644201) := by simp only [q11EdgeS005G037082F00LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G037082F00LogY = N3.frac (104774169853) (1204285797629) := by simp only [q11EdgeS005G037082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1204285797629 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1204285797629 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1450304282370916742021641 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (104774169853 : Int) * (104774169853 : Int) * (1450304282370916742021641 : Int) = (10977626668385294041609 : Int) * 1204285797629 * 1204285797629 := by decide +kernel
  have hBridge8 : (q11EdgeS005G037082F00LogY * q11EdgeS005G037082F00LogY) = N3.frac (10977626668385294041609) (1450304282370916742021641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G037082F00LogY ^ 2) = (q11EdgeS005G037082F00LogY * q11EdgeS005G037082F00LogY) := pow_two q11EdgeS005G037082F00LogY
  have hBridge10 : (q11EdgeS005G037082F00LogY ^ 2) = N3.frac (10977626668385294041609) (1450304282370916742021641) := hBridge9.trans hBridge8
  have hInt11 : (6416462296358043578764612331578194749531134555148721270305507852551423957970913505638899642107908460006369009158185644201 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1450304282370916742021641 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (9305822746079596897694744184842734475084974627855633774482543788695748585777075946068108830867194968502425566828870794245358982187398408668153841 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (159419809254761620774988502607685041184378997313538665067520568693690042507913992749858535962552651440577147049 : Int) * (10977626668385294041609 : Int) * (9305822746079596897694744184842734475084974627855633774482543788695748585777075946068108830867194968502425566828870794245358982187398408668153841 : Int) = (1750051149543967876822719580815765548800539191189463407126082081167933318749660201874998910244312354892207890906458907818071917561841 : Int) * 6416462296358043578764612331578194749531134555148721270305507852551423957970913505638899642107908460006369009158185644201 * 1450304282370916742021641 := by decide +kernel
  have hBridge15 : (q11EdgeS005G037082F00LogP5 * (q11EdgeS005G037082F00LogY ^ 2)) = N3.frac (1750051149543967876822719580815765548800539191189463407126082081167933318749660201874998910244312354892207890906458907818071917561841) (9305822746079596897694744184842734475084974627855633774482543788695748585777075946068108830867194968502425566828870794245358982187398408668153841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9305822746079596897694744184842734475084974627855633774482543788695748585777075946068108830867194968502425566828870794245358982187398408668153841 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (9305822746079596897694744184842734475084974627855633774482543788695748585777075946068108830867194968502425566828870794245358982187398408668153841 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1750051149543967876822719580815765548800539191189463407126082081167933318749660201874998910244312354892207890906458907818071917561841 : Int) * 9305822746079596897694744184842734475084974627855633774482543788695748585777075946068108830867194968502425566828870794245358982187398408668153841 = (1750051149543967876822719580815765548800539191189463407126082081167933318749660201874998910244312354892207890906458907818071917561841 : Int) * 9305822746079596897694744184842734475084974627855633774482543788695748585777075946068108830867194968502425566828870794245358982187398408668153841 := by decide +kernel
  have hBridge19 : (q11EdgeS005G037082F00LogP5 * (q11EdgeS005G037082F00LogY ^ 2)) = q11EdgeS005G037082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G037082F00LogY ^ 2) 5 q11EdgeS005G037082F00LogP5 q11EdgeS005G037082F00LogP6 q11EdgeS005G037082F00LogP5_exact hBridge19
def q11EdgeS005G037082F00LogPositive : QI := ⟨((-2094567837375 : Rat) / 1099511627776), ((-2094567837373 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G037082F00LogPositive_exact : logPos q11EdgeS005G037082F00LogArgument q11EdgeS005G037082F00LogK = q11EdgeS005G037082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G037082F00LogArgument q11EdgeS005G037082F00LogK q11EdgeS005G037082F00LogDown q11EdgeS005G037082F00LogUp q11EdgeS005G037082F00LogY q11EdgeS005G037082F00LogH0 q11EdgeS005G037082F00LogP6 q11EdgeS005G037082F00LogPositive
    q11EdgeS005G037082F00LogDown_exact q11EdgeS005G037082F00LogUp_exact q11EdgeS005G037082F00LogY_exact q11EdgeS005G037082F00LogH0_exact q11EdgeS005G037082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G037082F00LogDown = N3.frac (654529983741) (549755813888) := by simp only [q11EdgeS005G037082F00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G037082F00LogUp = N3.frac (1309059967483) (1099511627776) := by simp only [q11EdgeS005G037082F00LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G037082F00LogY = N3.frac (104774169853) (1204285797629) := by simp only [q11EdgeS005G037082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G037082F00LogH0 = N3.frac (22289393362695244333207578770500055601382725082513444049934763542919071976269986328689175532162573034330219496972209066084428) (22233041856880621000419381728918444807125381233590319201608584709090684014369215297038787259903902813922068616733113257156465) := by simp only [q11EdgeS005G037082F00LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G037082F00LogP6 = N3.frac (1750051149543967876822719580815765548800539191189463407126082081167933318749660201874998910244312354892207890906458907818071917561841) (9305822746079596897694744184842734475084974627855633774482543788695748585777075946068108830867194968502425566828870794245358982187398408668153841) := by simp only [q11EdgeS005G037082F00LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 549755813888 < (654529983741 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G037082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (1204285797629 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 1204285797629 ≤ (104774169853 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G037082F00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1204285797629 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (22233041856880621000419381728918444807125381233590319201608584709090684014369215297038787259903902813922068616733113257156465 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (26774936546332421923322903068921578360039202801505025527121908896241087325537830141297184077044214930154235969948105995111067644979021485 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (104774169853 : Int) * (22289393362695244333207578770500055601382725082513444049934763542919071976269986328689175532162573034330219496972209066084428 : Int) * (26774936546332421923322903068921578360039202801505025527121908896241087325537830141297184077044214930154235969948105995111067644979021485 : Int) = (2335352686103362363642826586407249731325217699455267027043877129015194902674843932988067564049333091508432017666538451910556360910349084 : Int) * 1204285797629 * 22233041856880621000419381728918444807125381233590319201608584709090684014369215297038787259903902813922068616733113257156465 := by decide +kernel
  have hBridge21 : (q11EdgeS005G037082F00LogY * q11EdgeS005G037082F00LogH0) = N3.frac (2335352686103362363642826586407249731325217699455267027043877129015194902674843932988067564049333091508432017666538451910556360910349084) (26774936546332421923322903068921578360039202801505025527121908896241087325537830141297184077044214930154235969948105995111067644979021485) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (26774936546332421923322903068921578360039202801505025527121908896241087325537830141297184077044214930154235969948105995111067644979021485 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (26774936546332421923322903068921578360039202801505025527121908896241087325537830141297184077044214930154235969948105995111067644979021485 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (2335352686103362363642826586407249731325217699455267027043877129015194902674843932988067564049333091508432017666538451910556360910349084 : Int) * (26774936546332421923322903068921578360039202801505025527121908896241087325537830141297184077044214930154235969948105995111067644979021485 : Int) = (4670705372206724727285653172814499462650435398910534054087754258030389805349687865976135128098666183016864035333076903821112721820698168 : Int) * 1 * 26774936546332421923322903068921578360039202801505025527121908896241087325537830141297184077044214930154235969948105995111067644979021485 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G037082F00LogY * q11EdgeS005G037082F00LogH0)) = N3.frac (4670705372206724727285653172814499462650435398910534054087754258030389805349687865976135128098666183016864035333076903821112721820698168) (26774936546332421923322903068921578360039202801505025527121908896241087325537830141297184077044214930154235969948105995111067644979021485) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1204285797629 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (9305822746079596897694744184842734475084974627855633774482543788695748585777075946068108830867194968502425566828870794245358982187398408668153841 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (11206870168356558482663108912004441899253165297260349361964022153306379219223794630493942229740478548412799105369709108593154884994990695735332955979565042989 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (104774169853 : Int) * (1750051149543967876822719580815765548800539191189463407126082081167933318749660201874998910244312354892207890906458907818071917561841 : Int) * (11206870168356558482663108912004441899253165297260349361964022153306379219223794630493942229740478548412799105369709108593154884994990695735332955979565042989 : Int) = (183360156393757593817799403329779979910253453635668080122156214558708778155654887577285404896127484398662605068020219742495536713593742565379373 : Int) * 1204285797629 * 9305822746079596897694744184842734475084974627855633774482543788695748585777075946068108830867194968502425566828870794245358982187398408668153841 := by decide +kernel
  have hBridge31 : (q11EdgeS005G037082F00LogY * q11EdgeS005G037082F00LogP6) = N3.frac (183360156393757593817799403329779979910253453635668080122156214558708778155654887577285404896127484398662605068020219742495536713593742565379373) (11206870168356558482663108912004441899253165297260349361964022153306379219223794630493942229740478548412799105369709108593154884994990695735332955979565042989) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1204285797629 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1204285797629 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1450304282370916742021641 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (104774169853 : Int) * (104774169853 : Int) * (1450304282370916742021641 : Int) = (10977626668385294041609 : Int) * 1204285797629 * 1204285797629 := by decide +kernel
  have hBridge36 : (q11EdgeS005G037082F00LogY * q11EdgeS005G037082F00LogY) = N3.frac (10977626668385294041609) (1450304282370916742021641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G037082F00LogY ^ 2) = (q11EdgeS005G037082F00LogY * q11EdgeS005G037082F00LogY) := pow_two q11EdgeS005G037082F00LogY
  have hBridge38 : (q11EdgeS005G037082F00LogY ^ 2) = N3.frac (10977626668385294041609) (1450304282370916742021641) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1450304282370916742021641 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1450304282370916742021641 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 1450304282370916742021641 - (10977626668385294041609 : Int) * 1) * (1450304282370916742021641 : Int) = (1439326655702531447980032 : Int) * 1 * 1450304282370916742021641 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G037082F00LogY ^ 2)) = N3.frac (1439326655702531447980032) (1450304282370916742021641) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (11206870168356558482663108912004441899253165297260349361964022153306379219223794630493942229740478548412799105369709108593154884994990695735332955979565042989 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (1450304282370916742021641 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (11122043254222260405891317197478195700399370837633603971675529082293475288168549406145988593003904213052510475024572381271188153731982116052198201946672201728 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (1439326655702531447980032 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (183360156393757593817799403329779979910253453635668080122156214558708778155654887577285404896127484398662605068020219742495536713593742565379373 : Int) * 1450304282370916742021641 * (11122043254222260405891317197478195700399370837633603971675529082293475288168549406145988593003904213052510475024572381271188153731982116052198201946672201728 : Int) = (183360156393757593817799403329779979910253453635668080122156214558708778155654887577285404896127484398662605068020219742495536713593742565379373 : Int) * 11206870168356558482663108912004441899253165297260349361964022153306379219223794630493942229740478548412799105369709108593154884994990695735332955979565042989 * (1439326655702531447980032 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G037082F00LogY * q11EdgeS005G037082F00LogP6) / ((1 : Rat) - (q11EdgeS005G037082F00LogY ^ 2))) = N3.frac (183360156393757593817799403329779979910253453635668080122156214558708778155654887577285404896127484398662605068020219742495536713593742565379373) (11122043254222260405891317197478195700399370837633603971675529082293475288168549406145988593003904213052510475024572381271188153731982116052198201946672201728) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (11122043254222260405891317197478195700399370837633603971675529082293475288168549406145988593003904213052510475024572381271188153731982116052198201946672201728 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (5561021627111130202945658598739097850199685418816801985837764541146737644084274703072994296501952106526255237512286190635594076865991058026099100973336100864 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (183360156393757593817799403329779979910253453635668080122156214558708778155654887577285404896127484398662605068020219742495536713593742565379373 : Int) * (5561021627111130202945658598739097850199685418816801985837764541146737644084274703072994296501952106526255237512286190635594076865991058026099100973336100864 : Int) = (183360156393757593817799403329779979910253453635668080122156214558708778155654887577285404896127484398662605068020219742495536713593742565379373 : Int) * 1 * 11122043254222260405891317197478195700399370837633603971675529082293475288168549406145988593003904213052510475024572381271188153731982116052198201946672201728 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G037082F00LogY * q11EdgeS005G037082F00LogP6) / ((1 : Rat) - (q11EdgeS005G037082F00LogY ^ 2)))) = N3.frac (183360156393757593817799403329779979910253453635668080122156214558708778155654887577285404896127484398662605068020219742495536713593742565379373) (5561021627111130202945658598739097850199685418816801985837764541146737644084274703072994296501952106526255237512286190635594076865991058026099100973336100864) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (-3 : Rat) = N3.frac (-3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-3 : Int)
  have hBridge60 : (q11EdgeS005G037082F00LogK : Rat) = (-3 : Rat) := by simp only [q11EdgeS005G037082F00LogK, Int.cast_ofNat, Int.cast_neg]
  have hBridge61 : (q11EdgeS005G037082F00LogK : Rat) = N3.frac (-3) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (-3 : Int) * 1 < (0 : Int) * 1 := by decide +kernel
  have hBridge65 : (q11EdgeS005G037082F00LogK : Rat) < (0 : Rat) := by simpa only [hBridge61, hBridge1] using N3.lt hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((1309059967483 : Int) * 549755813888 - (654529983741 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge70 : (q11EdgeS005G037082F00LogUp - q11EdgeS005G037082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1309059967482 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (654529983741 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 549755813888 * (1309059967482 : Int) = (1 : Int) * 1099511627776 * (654529983741 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G037082F00LogUp - q11EdgeS005G037082F00LogDown) / q11EdgeS005G037082F00LogDown) = N3.frac (1) (1309059967482) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (26774936546332421923322903068921578360039202801505025527121908896241087325537830141297184077044214930154235969948105995111067644979021485 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (5561021627111130202945658598739097850199685418816801985837764541146737644084274703072994296501952106526255237512286190635594076865991058026099100973336100864 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (713664442145928376044692853504850890775626295414822921515846449447164664324148586894367601384417187004202755480743394464901239864468852446682717958244799610880 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((4670705372206724727285653172814499462650435398910534054087754258030389805349687865976135128098666183016864035333076903821112721820698168 : Int) * 5561021627111130202945658598739097850199685418816801985837764541146737644084274703072994296501952106526255237512286190635594076865991058026099100973336100864 - (183360156393757593817799403329779979910253453635668080122156214558708778155654887577285404896127484398662605068020219742495536713593742565379373 : Int) * 26774936546332421923322903068921578360039202801505025527121908896241087325537830141297184077044214930154235969948105995111067644979021485) * (713664442145928376044692853504850890775626295414822921515846449447164664324148586894367601384417187004202755480743394464901239864468852446682717958244799610880 : Int) = (124493902650905218380935968587356375018140701149684887801053563894514371820063085009801921010784457351599269097860610959271600937640512660352946979086916369009 : Int) * 26774936546332421923322903068921578360039202801505025527121908896241087325537830141297184077044214930154235969948105995111067644979021485 * 5561021627111130202945658598739097850199685418816801985837764541146737644084274703072994296501952106526255237512286190635594076865991058026099100973336100864 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G037082F00LogY * q11EdgeS005G037082F00LogH0)) - ((2 : Rat) * ((q11EdgeS005G037082F00LogY * q11EdgeS005G037082F00LogP6) / ((1 : Rat) - (q11EdgeS005G037082F00LogY ^ 2))))) = N3.frac (124493902650905218380935968587356375018140701149684887801053563894514371820063085009801921010784457351599269097860610959271600937640512660352946979086916369009) (713664442145928376044692853504850890775626295414822921515846449447164664324148586894367601384417187004202755480743394464901239864468852446682717958244799610880) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (-3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (-1039720770839917964127 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G037082F00LogK : Rat) * L2.hi) = N3.frac (-1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (713664442145928376044692853504850890775626295414822921515846449447164664324148586894367601384417187004202755480743394464901239864468852446682717958244799610880 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (68060344900696599583119664526448334767878179112894336845001835770336595947661265077053794992868155193729663417887057730188487993666539425533553882431488000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((124493902650905218380935968587356375018140701149684887801053563894514371820063085009801921010784457351599269097860610959271600937640512660352946979086916369009 : Int) * 500000000000000000000 + (-1039720770839917964127 : Int) * 713664442145928376044692853504850890775626295414822921515846449447164664324148586894367601384417187004202755480743394464901239864468852446682717958244799610880) * (68060344900696599583119664526448334767878179112894336845001835770336595947661265077053794992868155193729663417887057730188487993666539425533553882431488000000000000000000000 : Int) = (-129654844776831069876214782794132285625871722264303435415222892542175099904378457139395725283818867560461425404859191391360213784882187752110984406074021148227552082263071327 : Int) * 713664442145928376044692853504850890775626295414822921515846449447164664324148586894367601384417187004202755480743394464901239864468852446682717958244799610880 * 500000000000000000000 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G037082F00LogY * q11EdgeS005G037082F00LogH0)) - ((2 : Rat) * ((q11EdgeS005G037082F00LogY * q11EdgeS005G037082F00LogP6) / ((1 : Rat) - (q11EdgeS005G037082F00LogY ^ 2))))) + ((q11EdgeS005G037082F00LogK : Rat) * L2.hi)) = N3.frac (-129654844776831069876214782794132285625871722264303435415222892542175099904378457139395725283818867560461425404859191391360213784882187752110984406074021148227552082263071327) (68060344900696599583119664526448334767878179112894336845001835770336595947661265077053794992868155193729663417887057730188487993666539425533553882431488000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (26774936546332421923322903068921578360039202801505025527121908896241087325537830141297184077044214930154235969948105995111067644979021485 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (5561021627111130202945658598739097850199685418816801985837764541146737644084274703072994296501952106526255237512286190635594076865991058026099100973336100864 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (2140993326437785128134078560514552672326878886244468764547539348341493992972445760683102804153251561012608266442230183394703719593406557340048153874734398832640 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((4670705372206724727285653172814499462650435398910534054087754258030389805349687865976135128098666183016864035333076903821112721820698168 : Int) * 5561021627111130202945658598739097850199685418816801985837764541146737644084274703072994296501952106526255237512286190635594076865991058026099100973336100864 + (183360156393757593817799403329779979910253453635668080122156214558708778155654887577285404896127484398662605068020219742495536713593742565379373 : Int) * 26774936546332421923322903068921578360039202801505025527121908896241087325537830141297184077044214930154235969948105995111067644979021485) * (2140993326437785128134078560514552672326878886244468764547539348341493992972445760683102804153251561012608266442230183394703719593406557340048153874734398832640 : Int) = (373481707952856842463231099109308830594986034033585558562460156105237175745399460788585617295787881816567825456568803083717178382123259544328308119036091224237 : Int) * 26774936546332421923322903068921578360039202801505025527121908896241087325537830141297184077044214930154235969948105995111067644979021485 * 5561021627111130202945658598739097850199685418816801985837764541146737644084274703072994296501952106526255237512286190635594076865991058026099100973336100864 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G037082F00LogY * q11EdgeS005G037082F00LogH0)) + ((2 : Rat) * ((q11EdgeS005G037082F00LogY * q11EdgeS005G037082F00LogP6) / ((1 : Rat) - (q11EdgeS005G037082F00LogY ^ 2))))) = N3.frac (373481707952856842463231099109308830594986034033585558562460156105237175745399460788585617295787881816567825456568803083717178382123259544328308119036091224237) (2140993326437785128134078560514552672326878886244468764547539348341493992972445760683102804153251561012608266442230183394703719593406557340048153874734398832640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (2140993326437785128134078560514552672326878886244468764547539348341493992972445760683102804153251561012608266442230183394703719593406557340048153874734398832640 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1309059967482 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (713664442145928376044692853504850890775626295414822921515846449447164664324148586894367601384417187004202755480743394464901239864468852446682717958244799610880 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((373481707952856842463231099109308830594986034033585558562460156105237175745399460788585617295787881816567825456568803083717178382123259544328308119036091224237 : Int) * 1309059967482 + (1 : Int) * 2140993326437785128134078560514552672326878886244468764547539348341493992972445760683102804153251561012608266442230183394703719593406557340048153874734398832640) * (713664442145928376044692853504850890775626295414822921515846449447164664324148586894367601384417187004202755480743394464901239864468852446682717958244799610880 : Int) = (124493902651497454044515126978505113787442971169334775825698869998782211220446087177918062469583454363758089836496598919351267835539841223743586609796179051919 : Int) * 2140993326437785128134078560514552672326878886244468764547539348341493992972445760683102804153251561012608266442230183394703719593406557340048153874734398832640 * 1309059967482 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G037082F00LogY * q11EdgeS005G037082F00LogH0)) + ((2 : Rat) * ((q11EdgeS005G037082F00LogY * q11EdgeS005G037082F00LogP6) / ((1 : Rat) - (q11EdgeS005G037082F00LogY ^ 2))))) + ((q11EdgeS005G037082F00LogUp - q11EdgeS005G037082F00LogDown) / q11EdgeS005G037082F00LogDown)) = N3.frac (124493902651497454044515126978505113787442971169334775825698869998782211220446087177918062469583454363758089836496598919351267835539841223743586609796179051919) (713664442145928376044692853504850890775626295414822921515846449447164664324148586894367601384417187004202755480743394464901239864468852446682717958244799610880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (-3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (-2079441541679835928251 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G037082F00LogK : Rat) * L2.lo) = N3.frac (-2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (713664442145928376044692853504850890775626295414822921515846449447164664324148586894367601384417187004202755480743394464901239864468852446682717958244799610880 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (68060344900696599583119664526448334767878179112894336845001835770336595947661265077053794992868155193729663417887057730188487993666539425533553882431488000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((124493902651497454044515126978505113787442971169334775825698869998782211220446087177918062469583454363758089836496598919351267835539841223743586609796179051919 : Int) * 1000000000000000000000 + (-2079441541679835928251 : Int) * 713664442145928376044692853504850890775626295414822921515846449447164664324148586894367601384417187004202755480743394464901239864468852446682717958244799610880) * (68060344900696599583119664526448334767878179112894336845001835770336595947661265077053794992868155193729663417887057730188487993666539425533553882431488000000000000000000000 : Int) = (-129654844776774589881849076186543849127474243342397494339232960959675375691261759683373688211468227952760894061133105774190616620314091710738175630143361926554535710166558113 : Int) * 713664442145928376044692853504850890775626295414822921515846449447164664324148586894367601384417187004202755480743394464901239864468852446682717958244799610880 * 1000000000000000000000 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G037082F00LogY * q11EdgeS005G037082F00LogH0)) + ((2 : Rat) * ((q11EdgeS005G037082F00LogY * q11EdgeS005G037082F00LogP6) / ((1 : Rat) - (q11EdgeS005G037082F00LogY ^ 2))))) + ((q11EdgeS005G037082F00LogUp - q11EdgeS005G037082F00LogDown) / q11EdgeS005G037082F00LogDown)) + ((q11EdgeS005G037082F00LogK : Rat) * L2.lo)) = N3.frac (-129654844776774589881849076186543849127474243342397494339232960959675375691261759683373688211468227952760894061133105774190616620314091710738175630143361926554535710166558113) (68060344900696599583119664526448334767878179112894336845001835770336595947661265077053794992868155193729663417887057730188487993666539425533553882431488000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (68060344900696599583119664526448334767878179112894336845001835770336595947661265077053794992868155193729663417887057730188487993666539425533553882431488000000000000000000000 : Nat) := by decide +kernel
  have hInt113 : (-2094567837375 : Int) * 68060344900696599583119664526448334767878179112894336845001835770336595947661265077053794992868155193729663417887057730188487993666539425533553882431488000000000000000000000 ≤ (-129654844776831069876214782794132285625871722264303435415222892542175099904378457139395725283818867560461425404859191391360213784882187752110984406074021148227552082263071327 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (-129654844776831069876214782794132285625871722264303435415222892542175099904378457139395725283818867560461425404859191391360213784882187752110984406074021148227552082263071327 : Int) * 1099511627776 < ((-2094567837375 : Int)+1) * 68060344900696599583119664526448334767878179112894336845001835770336595947661265077053794992868155193729663417887057730188487993666539425533553882431488000000000000000000000 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G037082F00LogY * q11EdgeS005G037082F00LogH0)) - ((2 : Rat) * ((q11EdgeS005G037082F00LogY * q11EdgeS005G037082F00LogP6) / ((1 : Rat) - (q11EdgeS005G037082F00LogY ^ 2))))) + ((q11EdgeS005G037082F00LogK : Rat) * L2.hi))) = N3.frac (-2094567837375) 1099511627776 := root129_rdn_cert (-2094567837375 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (68060344900696599583119664526448334767878179112894336845001835770336595947661265077053794992868155193729663417887057730188487993666539425533553882431488000000000000000000000 : Nat) := by decide +kernel
  have hInt117 : ((-2094567837373 : Int)-1) * 68060344900696599583119664526448334767878179112894336845001835770336595947661265077053794992868155193729663417887057730188487993666539425533553882431488000000000000000000000 < (-129654844776774589881849076186543849127474243342397494339232960959675375691261759683373688211468227952760894061133105774190616620314091710738175630143361926554535710166558113 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (-129654844776774589881849076186543849127474243342397494339232960959675375691261759683373688211468227952760894061133105774190616620314091710738175630143361926554535710166558113 : Int) * 1099511627776 ≤ (-2094567837373 : Int) * 68060344900696599583119664526448334767878179112894336845001835770336595947661265077053794992868155193729663417887057730188487993666539425533553882431488000000000000000000000 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G037082F00LogY * q11EdgeS005G037082F00LogH0)) + ((2 : Rat) * ((q11EdgeS005G037082F00LogY * q11EdgeS005G037082F00LogP6) / ((1 : Rat) - (q11EdgeS005G037082F00LogY ^ 2))))) + ((q11EdgeS005G037082F00LogUp - q11EdgeS005G037082F00LogDown) / q11EdgeS005G037082F00LogDown)) + ((q11EdgeS005G037082F00LogK : Rat) * L2.lo))) = N3.frac (-2094567837373) 1099511627776 := root129_rup_cert (-2094567837373 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G037082F00LogPositive.lo = N3.frac (-2094567837375) (1099511627776) := by simp only [q11EdgeS005G037082F00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G037082F00LogPositive.hi = N3.frac (-2094567837373) (1099511627776) := by simp only [q11EdgeS005G037082F00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (-2094567837375 : Int) * 1099511627776 = (-2094567837375 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G037082F00LogY * q11EdgeS005G037082F00LogH0)) - ((2 : Rat) * ((q11EdgeS005G037082F00LogY * q11EdgeS005G037082F00LogP6) / ((1 : Rat) - (q11EdgeS005G037082F00LogY ^ 2))))) + ((q11EdgeS005G037082F00LogK : Rat) * L2.hi))) = q11EdgeS005G037082F00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (-2094567837373 : Int) * 1099511627776 = (-2094567837373 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G037082F00LogY * q11EdgeS005G037082F00LogH0)) + ((2 : Rat) * ((q11EdgeS005G037082F00LogY * q11EdgeS005G037082F00LogP6) / ((1 : Rat) - (q11EdgeS005G037082F00LogY ^ 2))))) + ((q11EdgeS005G037082F00LogUp - q11EdgeS005G037082F00LogDown) / q11EdgeS005G037082F00LogDown)) + ((q11EdgeS005G037082F00LogK : Rat) * L2.lo))) = q11EdgeS005G037082F00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge65), abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G037082F00LogValue : QI := ⟨((-2094567837375 : Rat) / 1099511627776), ((-2094567837373 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G037082F00LogValue_exact : logI q11EdgeS005G037082F00LogArgument = q11EdgeS005G037082F00LogValue := by
  refine q11LogI082_exact q11EdgeS005G037082F00LogArgument q11EdgeS005G037082F00LogK q11EdgeS005G037082F00LogPositive q11EdgeS005G037082F00LogValue q11EdgeS005G037082F00LogK_exact q11EdgeS005G037082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G037082F00LogArgument = N3.frac (102787505814626754638598758547925726398201) (690670011401458990954349657763480025000000) := by simp only [q11EdgeS005G037082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (690670011401458990954349657763480025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 690670011401458990954349657763480025000000 < (102787505814626754638598758547925726398201 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G037082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G037082F00LogPositive.lo = N3.frac (-2094567837375) (1099511627776) := by simp only [q11EdgeS005G037082F00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G037082F00LogPositive.hi = N3.frac (-2094567837373) (1099511627776) := by simp only [q11EdgeS005G037082F00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G037082F00LogValue.lo = N3.frac (-2094567837375) (1099511627776) := by simp only [q11EdgeS005G037082F00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G037082F00LogValue.hi = N3.frac (-2094567837373) (1099511627776) := by simp only [q11EdgeS005G037082F00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (-2094567837375 : Int) * 1099511627776 = (-2094567837375 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G037082F00LogPositive.lo = q11EdgeS005G037082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (-2094567837373 : Int) * 1099511627776 = (-2094567837373 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G037082F00LogPositive.hi = q11EdgeS005G037082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G037082F00AtanMagnitude : Rat := ((99565372549833537383 : Rat) / 38827446071250000000)
def q11EdgeS005G037082F00AtanReduced : Rat := ((38827446071250000000 : Rat) / 99565372549833537383)
def q11EdgeS005G037082F00AtanRatio : Rat := ((-21910480407333537383 : Rat) / 237958191170917074766)
def q11EdgeS005G037082F00AtanDown : Rat := ((-101239750813 : Rat) / 1099511627776)
def q11EdgeS005G037082F00AtanUp : Rat := ((-25309937703 : Rat) / 274877906944)
def q11EdgeS005G037082F00AtanIndex : Nat := 2
theorem q11EdgeS005G037082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G037082F00AtanArgument = q11EdgeS005G037082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS005G037082F00AtanArgument = N3.frac (99565372549833537383) (38827446071250000000) := by simp only [q11EdgeS005G037082F00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (38827446071250000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 38827446071250000000 ≤ (99565372549833537383 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G037082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G037082F00AtanMagnitude = N3.frac (99565372549833537383) (38827446071250000000) := by simp only [q11EdgeS005G037082F00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (38827446071250000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (38827446071250000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (99565372549833537383 : Int) * 38827446071250000000 = (99565372549833537383 : Int) * 38827446071250000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G037082F00AtanArgument = q11EdgeS005G037082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G037082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS005G037082F00AtanMagnitude = q11EdgeS005G037082F00AtanReduced := by
  have hBridge1 : q11EdgeS005G037082F00AtanMagnitude = N3.frac (99565372549833537383) (38827446071250000000) := by simp only [q11EdgeS005G037082F00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (38827446071250000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 38827446071250000000 < (99565372549833537383 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G037082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (38827446071250000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (99565372549833537383 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (99565372549833537383 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 38827446071250000000 * (99565372549833537383 : Int) = (38827446071250000000 : Int) * 1 * (99565372549833537383 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G037082F00AtanMagnitude) = N3.frac (38827446071250000000) (99565372549833537383) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G037082F00AtanReduced = N3.frac (38827446071250000000) (99565372549833537383) := by simp only [q11EdgeS005G037082F00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (99565372549833537383 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (99565372549833537383 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (38827446071250000000 : Int) * 99565372549833537383 = (38827446071250000000 : Int) * 99565372549833537383 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G037082F00AtanMagnitude) = q11EdgeS005G037082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G037082F00AtanIndex_exact : atIdx q11EdgeS005G037082F00AtanReduced = q11EdgeS005G037082F00AtanIndex := by
  have hBridge1 : q11EdgeS005G037082F00AtanReduced = N3.frac (38827446071250000000) (99565372549833537383) := by simp only [q11EdgeS005G037082F00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (99565372549833537383 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 99565372549833537383 ≤ (38827446071250000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G037082F00AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (99565372549833537383 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 99565372549833537383 ≤ (38827446071250000000 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G037082F00AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (99565372549833537383 : Int) := by decide +kernel
  have hInt35 : 0 < (8 : Int) := by decide +kernel
  have hInt36 : (38827446071250000000 : Int) * 8 < (5 : Int) * 99565372549833537383 := by decide +kernel
  have hBridge37 : q11EdgeS005G037082F00AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS005G037082F00AtanIndex]
theorem q11EdgeS005G037082F00AtanRatio_exact : (q11EdgeS005G037082F00AtanReduced - (q11EdgeS005G037082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS005G037082F00AtanReduced * ((q11EdgeS005G037082F00AtanIndex : Rat) / 4)) = q11EdgeS005G037082F00AtanRatio := by
  have hBridge1 : q11EdgeS005G037082F00AtanReduced = N3.frac (38827446071250000000) (99565372549833537383) := by simp only [q11EdgeS005G037082F00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS005G037082F00AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS005G037082F00AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G037082F00AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G037082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (99565372549833537383 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (199130745099667074766 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((38827446071250000000 : Int) * 2 - (1 : Int) * 99565372549833537383) * (199130745099667074766 : Int) = (-21910480407333537383 : Int) * 99565372549833537383 * 2 := by decide +kernel
  have hBridge16 : (q11EdgeS005G037082F00AtanReduced - ((q11EdgeS005G037082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (-21910480407333537383) (199130745099667074766) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (99565372549833537383 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (99565372549833537383 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (38827446071250000000 : Int) * (1 : Int) * (99565372549833537383 : Int) = (19413723035625000000 : Int) * 99565372549833537383 * 2 := by decide +kernel
  have hBridge22 : (q11EdgeS005G037082F00AtanReduced * ((q11EdgeS005G037082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (19413723035625000000) (99565372549833537383) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (99565372549833537383 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (99565372549833537383 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 99565372549833537383 + (19413723035625000000 : Int) * 1) * (99565372549833537383 : Int) = (118979095585458537383 : Int) * 1 * 99565372549833537383 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G037082F00AtanReduced * ((q11EdgeS005G037082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (118979095585458537383) (99565372549833537383) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (199130745099667074766 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (99565372549833537383 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (237958191170917074766 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (118979095585458537383 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-21910480407333537383 : Int) * 99565372549833537383 * (237958191170917074766 : Int) = (-21910480407333537383 : Int) * 199130745099667074766 * (118979095585458537383 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G037082F00AtanReduced - ((q11EdgeS005G037082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G037082F00AtanReduced * ((q11EdgeS005G037082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-21910480407333537383) (237958191170917074766) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G037082F00AtanRatio = N3.frac (-21910480407333537383) (237958191170917074766) := by simp only [q11EdgeS005G037082F00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (237958191170917074766 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (237958191170917074766 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-21910480407333537383 : Int) * 237958191170917074766 = (-21910480407333537383 : Int) * 237958191170917074766 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G037082F00AtanReduced - ((q11EdgeS005G037082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G037082F00AtanReduced * ((q11EdgeS005G037082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G037082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G037082F00AtanDown_exact : rdn q11EdgeS005G037082F00AtanRatio = q11EdgeS005G037082F00AtanDown := by
  have hBridge1 : q11EdgeS005G037082F00AtanRatio = N3.frac (-21910480407333537383) (237958191170917074766) := by simp only [q11EdgeS005G037082F00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (237958191170917074766 : Nat) := by decide +kernel
  have hInt3 : (-101239750813 : Int) * 237958191170917074766 ≤ (-21910480407333537383 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-21910480407333537383 : Int) * 1099511627776 < ((-101239750813 : Int)+1) * 237958191170917074766 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G037082F00AtanRatio) = N3.frac (-101239750813) 1099511627776 := root129_rdn_cert (-101239750813 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G037082F00AtanDown = N3.frac (-101239750813) (1099511627776) := by simp only [q11EdgeS005G037082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-101239750813 : Int) * 1099511627776 = (-101239750813 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G037082F00AtanRatio) = q11EdgeS005G037082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G037082F00AtanUp_exact : rup q11EdgeS005G037082F00AtanRatio = q11EdgeS005G037082F00AtanUp := by
  have hBridge1 : q11EdgeS005G037082F00AtanRatio = N3.frac (-21910480407333537383) (237958191170917074766) := by simp only [q11EdgeS005G037082F00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (237958191170917074766 : Nat) := by decide +kernel
  have hInt3 : ((-101239750812 : Int)-1) * 237958191170917074766 < (-21910480407333537383 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-21910480407333537383 : Int) * 1099511627776 ≤ (-101239750812 : Int) * 237958191170917074766 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G037082F00AtanRatio) = N3.frac (-101239750812) 1099511627776 := root129_rup_cert (-101239750812 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G037082F00AtanUp = N3.frac (-25309937703) (274877906944) := by simp only [q11EdgeS005G037082F00AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-101239750812 : Int) * 274877906944 = (-25309937703 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G037082F00AtanRatio) = q11EdgeS005G037082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G037082F00AtanH0 : Rat := ((8922337530726082944272350248266771758319987592969729567505010280283651929589189672080142723937290601977947247864507936296013 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS005G037082F00AtanH1 : Rat := ((2454590799513108408743981096650849080973053706602766516437344487818048008955343948855080484273990683 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS005G037082F00AtanH2 : Rat := ((1217058648833909300317100753808874186494851280032491494718761845932912398013 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS005G037082F00AtanH3 : Rat := ((143741183408103552013300205601317289580838303719279 : Rat) / (693 * 2 ^ 160))
def q11EdgeS005G037082F00AtanH4 : Rat := ((13205938631458815914319215 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G037082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G037082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G037082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G037082F00AtanP1 : Rat := ((10249487144678334160969 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G037082F00AtanP2 : Rat := ((105051986728926431260835721399009517203018961 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G037082F00AtanP3 : Rat := ((1076728987501050421405628270766560192770930638477293022543733133209 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G037082F00AtanP4 : Rat := ((11035919915694535035020295296075160451572556274814230704347684956798046182120372525519521 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G037082F00AtanP5 : Rat := ((113112519305610742149031836054085097747679911525604509709764309242038654523588186530530279076998027818365775849 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G037082F00AtanP6 : Rat := ((1159345312525037194603062012952837812512245987494339653549749546700811160307014705654267907831890996198039259601350055345276138637681 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G037082F00AtanH6_exact : hsum (-q11EdgeS005G037082F00AtanDown ^ 2) 6 0 = q11EdgeS005G037082F00AtanH6 := by
  have hBridge1 : q11EdgeS005G037082F00AtanDown = N3.frac (-101239750813) (1099511627776) := by simp only [q11EdgeS005G037082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-101239750813 : Int) * (-101239750813 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10249487144678334160969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G037082F00AtanDown * q11EdgeS005G037082F00AtanDown) = N3.frac (10249487144678334160969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082F00AtanDown ^ 2) = (q11EdgeS005G037082F00AtanDown * q11EdgeS005G037082F00AtanDown) := pow_two q11EdgeS005G037082F00AtanDown
  have hBridge8 : (q11EdgeS005G037082F00AtanDown ^ 2) = N3.frac (10249487144678334160969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G037082F00AtanDown ^ 2)) = N3.frac (-10249487144678334160969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10249487144678334160969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G037082F00AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G037082F00AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G037082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G037082F00AtanH5_exact : hsum (-q11EdgeS005G037082F00AtanDown ^ 2) 5 1 = q11EdgeS005G037082F00AtanH5 := by
  have hBridge1 : q11EdgeS005G037082F00AtanDown = N3.frac (-101239750813) (1099511627776) := by simp only [q11EdgeS005G037082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-101239750813 : Int) * (-101239750813 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10249487144678334160969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G037082F00AtanDown * q11EdgeS005G037082F00AtanDown) = N3.frac (10249487144678334160969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082F00AtanDown ^ 2) = (q11EdgeS005G037082F00AtanDown * q11EdgeS005G037082F00AtanDown) := pow_two q11EdgeS005G037082F00AtanDown
  have hBridge8 : (q11EdgeS005G037082F00AtanDown ^ 2) = N3.frac (10249487144678334160969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G037082F00AtanDown ^ 2)) = N3.frac (-10249487144678334160969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10249487144678334160969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G037082F00AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G037082F00AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G037082F00AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G037082F00AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-10249487144678334160969 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G037082F00AtanDown ^ 2)) * q11EdgeS005G037082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G037082F00AtanDown ^ 2)) * q11EdgeS005G037082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G037082F00AtanDown ^ 2)) * q11EdgeS005G037082F00AtanH6)) = q11EdgeS005G037082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G037082F00AtanDown ^ 2) 5 0 q11EdgeS005G037082F00AtanH6 q11EdgeS005G037082F00AtanH5 q11EdgeS005G037082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_49928abdc4ebf010 : q11EdgeS005G037082F00AtanH4 = N3.frac (13205938631458815914319215) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G037082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082F00AtanH4_exact : hsum (-q11EdgeS005G037082F00AtanDown ^ 2) 4 2 = q11EdgeS005G037082F00AtanH4 := by
  have hBridge1 : q11EdgeS005G037082F00AtanDown = N3.frac (-101239750813) (1099511627776) := by simp only [q11EdgeS005G037082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-101239750813 : Int) * (-101239750813 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10249487144678334160969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G037082F00AtanDown * q11EdgeS005G037082F00AtanDown) = N3.frac (10249487144678334160969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082F00AtanDown ^ 2) = (q11EdgeS005G037082F00AtanDown * q11EdgeS005G037082F00AtanDown) := pow_two q11EdgeS005G037082F00AtanDown
  have hBridge8 : (q11EdgeS005G037082F00AtanDown ^ 2) = N3.frac (10249487144678334160969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G037082F00AtanDown ^ 2)) = N3.frac (-10249487144678334160969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10249487144678334160969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G037082F00AtanH4 = N3.frac (13205938631458815914319215) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_49928abdc4ebf010
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G037082F00AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G037082F00AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-10249487144678334160969 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-10249487144678334160969 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G037082F00AtanDown ^ 2)) * q11EdgeS005G037082F00AtanH5) = N3.frac (-10249487144678334160969) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-10249487144678334160969 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13205938631458815914319215 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G037082F00AtanDown ^ 2)) * q11EdgeS005G037082F00AtanH5)) = N3.frac (13205938631458815914319215) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13205938631458815914319215 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13205938631458815914319215 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G037082F00AtanDown ^ 2)) * q11EdgeS005G037082F00AtanH5)) = q11EdgeS005G037082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G037082F00AtanDown ^ 2) 4 1 q11EdgeS005G037082F00AtanH5 q11EdgeS005G037082F00AtanH4 q11EdgeS005G037082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_89516b01cfe629a5 : q11EdgeS005G037082F00AtanH3 = N3.frac (143741183408103552013300205601317289580838303719279) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G037082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082F00AtanH3_exact : hsum (-q11EdgeS005G037082F00AtanDown ^ 2) 3 3 = q11EdgeS005G037082F00AtanH3 := by
  have hBridge1 : q11EdgeS005G037082F00AtanDown = N3.frac (-101239750813) (1099511627776) := by simp only [q11EdgeS005G037082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-101239750813 : Int) * (-101239750813 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10249487144678334160969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G037082F00AtanDown * q11EdgeS005G037082F00AtanDown) = N3.frac (10249487144678334160969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082F00AtanDown ^ 2) = (q11EdgeS005G037082F00AtanDown * q11EdgeS005G037082F00AtanDown) := pow_two q11EdgeS005G037082F00AtanDown
  have hBridge8 : (q11EdgeS005G037082F00AtanDown ^ 2) = N3.frac (10249487144678334160969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G037082F00AtanDown ^ 2)) = N3.frac (-10249487144678334160969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10249487144678334160969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G037082F00AtanH3 = N3.frac (143741183408103552013300205601317289580838303719279) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_89516b01cfe629a5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G037082F00AtanH4 = N3.frac (13205938631458815914319215) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_49928abdc4ebf010
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-10249487144678334160969 : Int) * (13205938631458815914319215 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-135354098236548126980656119656389909299859719335 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G037082F00AtanDown ^ 2)) * q11EdgeS005G037082F00AtanH4) = N3.frac (-135354098236548126980656119656389909299859719335) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-135354098236548126980656119656389909299859719335 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143741183408103552013300205601317289580838303719279 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G037082F00AtanDown ^ 2)) * q11EdgeS005G037082F00AtanH4)) = N3.frac (143741183408103552013300205601317289580838303719279) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143741183408103552013300205601317289580838303719279 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143741183408103552013300205601317289580838303719279 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G037082F00AtanDown ^ 2)) * q11EdgeS005G037082F00AtanH4)) = q11EdgeS005G037082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G037082F00AtanDown ^ 2) 3 2 q11EdgeS005G037082F00AtanH4 q11EdgeS005G037082F00AtanH3 q11EdgeS005G037082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_692c643b32c70271 : q11EdgeS005G037082F00AtanH2 = N3.frac (1217058648833909300317100753808874186494851280032491494718761845932912398013) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G037082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082F00AtanH2_exact : hsum (-q11EdgeS005G037082F00AtanDown ^ 2) 2 4 = q11EdgeS005G037082F00AtanH2 := by
  have hBridge1 : q11EdgeS005G037082F00AtanDown = N3.frac (-101239750813) (1099511627776) := by simp only [q11EdgeS005G037082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-101239750813 : Int) * (-101239750813 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10249487144678334160969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G037082F00AtanDown * q11EdgeS005G037082F00AtanDown) = N3.frac (10249487144678334160969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082F00AtanDown ^ 2) = (q11EdgeS005G037082F00AtanDown * q11EdgeS005G037082F00AtanDown) := pow_two q11EdgeS005G037082F00AtanDown
  have hBridge8 : (q11EdgeS005G037082F00AtanDown ^ 2) = N3.frac (10249487144678334160969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G037082F00AtanDown ^ 2)) = N3.frac (-10249487144678334160969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10249487144678334160969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G037082F00AtanH2 = N3.frac (1217058648833909300317100753808874186494851280032491494718761845932912398013) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_692c643b32c70271
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G037082F00AtanH3 = N3.frac (143741183408103552013300205601317289580838303719279) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_89516b01cfe629a5
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-10249487144678334160969 : Int) * (143741183408103552013300205601317289580838303719279 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1473273411502208016824882841193668994719012100462488651902250312574621351 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G037082F00AtanDown ^ 2)) * q11EdgeS005G037082F00AtanH3) = N3.frac (-1473273411502208016824882841193668994719012100462488651902250312574621351) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1473273411502208016824882841193668994719012100462488651902250312574621351 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1217058648833909300317100753808874186494851280032491494718761845932912398013 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G037082F00AtanDown ^ 2)) * q11EdgeS005G037082F00AtanH3)) = N3.frac (1217058648833909300317100753808874186494851280032491494718761845932912398013) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1217058648833909300317100753808874186494851280032491494718761845932912398013 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1217058648833909300317100753808874186494851280032491494718761845932912398013 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G037082F00AtanDown ^ 2)) * q11EdgeS005G037082F00AtanH3)) = q11EdgeS005G037082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G037082F00AtanDown ^ 2) 2 3 q11EdgeS005G037082F00AtanH3 q11EdgeS005G037082F00AtanH2 q11EdgeS005G037082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_8f884e517bdd7889 : q11EdgeS005G037082F00AtanH1 = N3.frac (2454590799513108408743981096650849080973053706602766516437344487818048008955343948855080484273990683) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G037082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082F00AtanH1_exact : hsum (-q11EdgeS005G037082F00AtanDown ^ 2) 1 5 = q11EdgeS005G037082F00AtanH1 := by
  have hBridge1 : q11EdgeS005G037082F00AtanDown = N3.frac (-101239750813) (1099511627776) := by simp only [q11EdgeS005G037082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-101239750813 : Int) * (-101239750813 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10249487144678334160969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G037082F00AtanDown * q11EdgeS005G037082F00AtanDown) = N3.frac (10249487144678334160969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082F00AtanDown ^ 2) = (q11EdgeS005G037082F00AtanDown * q11EdgeS005G037082F00AtanDown) := pow_two q11EdgeS005G037082F00AtanDown
  have hBridge8 : (q11EdgeS005G037082F00AtanDown ^ 2) = N3.frac (10249487144678334160969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G037082F00AtanDown ^ 2)) = N3.frac (-10249487144678334160969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10249487144678334160969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G037082F00AtanH1 = N3.frac (2454590799513108408743981096650849080973053706602766516437344487818048008955343948855080484273990683) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8f884e517bdd7889
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G037082F00AtanH2 = N3.frac (1217058648833909300317100753808874186494851280032491494718761845932912398013) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_692c643b32c70271
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-10249487144678334160969 : Int) * (1217058648833909300317100753808874186494851280032491494718761845932912398013 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-12474226975542736422268973974983611393070016719167432851488569216615774321295886421440726137754597 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G037082F00AtanDown ^ 2)) * q11EdgeS005G037082F00AtanH2) = N3.frac (-12474226975542736422268973974983611393070016719167432851488569216615774321295886421440726137754597) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-12474226975542736422268973974983611393070016719167432851488569216615774321295886421440726137754597 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2454590799513108408743981096650849080973053706602766516437344487818048008955343948855080484273990683 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G037082F00AtanDown ^ 2)) * q11EdgeS005G037082F00AtanH2)) = N3.frac (2454590799513108408743981096650849080973053706602766516437344487818048008955343948855080484273990683) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2454590799513108408743981096650849080973053706602766516437344487818048008955343948855080484273990683 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2454590799513108408743981096650849080973053706602766516437344487818048008955343948855080484273990683 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G037082F00AtanDown ^ 2)) * q11EdgeS005G037082F00AtanH2)) = q11EdgeS005G037082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G037082F00AtanDown ^ 2) 1 4 q11EdgeS005G037082F00AtanH2 q11EdgeS005G037082F00AtanH1 q11EdgeS005G037082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_d6e346f4e1ff0aa4 : q11EdgeS005G037082F00AtanH0 = N3.frac (8922337530726082944272350248266771758319987592969729567505010280283651929589189672080142723937290601977947247864507936296013) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G037082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082F00AtanH0_exact : hsum (-q11EdgeS005G037082F00AtanDown ^ 2) 0 6 = q11EdgeS005G037082F00AtanH0 := by
  have hBridge1 : q11EdgeS005G037082F00AtanDown = N3.frac (-101239750813) (1099511627776) := by simp only [q11EdgeS005G037082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-101239750813 : Int) * (-101239750813 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10249487144678334160969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G037082F00AtanDown * q11EdgeS005G037082F00AtanDown) = N3.frac (10249487144678334160969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082F00AtanDown ^ 2) = (q11EdgeS005G037082F00AtanDown * q11EdgeS005G037082F00AtanDown) := pow_two q11EdgeS005G037082F00AtanDown
  have hBridge8 : (q11EdgeS005G037082F00AtanDown ^ 2) = N3.frac (10249487144678334160969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G037082F00AtanDown ^ 2)) = N3.frac (-10249487144678334160969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10249487144678334160969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G037082F00AtanH0 = N3.frac (8922337530726082944272350248266771758319987592969729567505010280283651929589189672080142723937290601977947247864507936296013) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d6e346f4e1ff0aa4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G037082F00AtanH1 = N3.frac (2454590799513108408743981096650849080973053706602766516437344487818048008955343948855080484273990683) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8f884e517bdd7889
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-10249487144678334160969 : Int) * (2454590799513108408743981096650849080973053706602766516437344487818048008955343948855080484273990683 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-25158296845055318885409682723664386232442979183529904453224390129692080699165067311578425178386983947457243021062128251827 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G037082F00AtanDown ^ 2)) * q11EdgeS005G037082F00AtanH1) = N3.frac (-25158296845055318885409682723664386232442979183529904453224390129692080699165067311578425178386983947457243021062128251827) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-25158296845055318885409682723664386232442979183529904453224390129692080699165067311578425178386983947457243021062128251827 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8922337530726082944272350248266771758319987592969729567505010280283651929589189672080142723937290601977947247864507936296013 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G037082F00AtanDown ^ 2)) * q11EdgeS005G037082F00AtanH1)) = N3.frac (8922337530726082944272350248266771758319987592969729567505010280283651929589189672080142723937290601977947247864507936296013) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8922337530726082944272350248266771758319987592969729567505010280283651929589189672080142723937290601977947247864507936296013 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8922337530726082944272350248266771758319987592969729567505010280283651929589189672080142723937290601977947247864507936296013 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G037082F00AtanDown ^ 2)) * q11EdgeS005G037082F00AtanH1)) = q11EdgeS005G037082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G037082F00AtanDown ^ 2) 0 5 q11EdgeS005G037082F00AtanH1 q11EdgeS005G037082F00AtanH0 q11EdgeS005G037082F00AtanH1_exact hBridge33
theorem q11EdgeS005G037082F00AtanP0_exact : (q11EdgeS005G037082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G037082F00AtanP0 := by
  have hBridge1 : q11EdgeS005G037082F00AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G037082F00AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G037082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_b3c546feeb9a5ba1 : q11EdgeS005G037082F00AtanP1 = N3.frac (10249487144678334160969) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G037082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082F00AtanP1_exact : (q11EdgeS005G037082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G037082F00AtanP1 := by
  have hBridge1 : q11EdgeS005G037082F00AtanP1 = N3.frac (10249487144678334160969) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b3c546feeb9a5ba1
  have hBridge2 : q11EdgeS005G037082F00AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G037082F00AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G037082F00AtanDown = N3.frac (-101239750813) (1099511627776) := by simp only [q11EdgeS005G037082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-101239750813 : Int) * (-101239750813 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10249487144678334160969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G037082F00AtanDown * q11EdgeS005G037082F00AtanDown) = N3.frac (10249487144678334160969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G037082F00AtanDown ^ 2) = (q11EdgeS005G037082F00AtanDown * q11EdgeS005G037082F00AtanDown) := pow_two q11EdgeS005G037082F00AtanDown
  have hBridge10 : (q11EdgeS005G037082F00AtanDown ^ 2) = N3.frac (10249487144678334160969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (10249487144678334160969 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10249487144678334160969 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G037082F00AtanP0 * (q11EdgeS005G037082F00AtanDown ^ 2)) = N3.frac (10249487144678334160969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10249487144678334160969 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (10249487144678334160969 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G037082F00AtanP0 * (q11EdgeS005G037082F00AtanDown ^ 2)) = q11EdgeS005G037082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G037082F00AtanDown ^ 2) 0 q11EdgeS005G037082F00AtanP0 q11EdgeS005G037082F00AtanP1 q11EdgeS005G037082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_249e07b1772b0761 : q11EdgeS005G037082F00AtanP2 = N3.frac (105051986728926431260835721399009517203018961) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G037082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082F00AtanP2_exact : (q11EdgeS005G037082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G037082F00AtanP2 := by
  have hBridge1 : q11EdgeS005G037082F00AtanP2 = N3.frac (105051986728926431260835721399009517203018961) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_249e07b1772b0761
  have hBridge2 : q11EdgeS005G037082F00AtanP1 = N3.frac (10249487144678334160969) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b3c546feeb9a5ba1
  have hBridge3 : q11EdgeS005G037082F00AtanDown = N3.frac (-101239750813) (1099511627776) := by simp only [q11EdgeS005G037082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-101239750813 : Int) * (-101239750813 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10249487144678334160969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G037082F00AtanDown * q11EdgeS005G037082F00AtanDown) = N3.frac (10249487144678334160969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G037082F00AtanDown ^ 2) = (q11EdgeS005G037082F00AtanDown * q11EdgeS005G037082F00AtanDown) := pow_two q11EdgeS005G037082F00AtanDown
  have hBridge10 : (q11EdgeS005G037082F00AtanDown ^ 2) = N3.frac (10249487144678334160969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10249487144678334160969 : Int) * (10249487144678334160969 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (105051986728926431260835721399009517203018961 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G037082F00AtanP1 * (q11EdgeS005G037082F00AtanDown ^ 2)) = N3.frac (105051986728926431260835721399009517203018961) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (105051986728926431260835721399009517203018961 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (105051986728926431260835721399009517203018961 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G037082F00AtanP1 * (q11EdgeS005G037082F00AtanDown ^ 2)) = q11EdgeS005G037082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G037082F00AtanDown ^ 2) 1 q11EdgeS005G037082F00AtanP1 q11EdgeS005G037082F00AtanP2 q11EdgeS005G037082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_1ec8a5c7ca910c9d : q11EdgeS005G037082F00AtanP3 = N3.frac (1076728987501050421405628270766560192770930638477293022543733133209) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G037082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082F00AtanP3_exact : (q11EdgeS005G037082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G037082F00AtanP3 := by
  have hBridge1 : q11EdgeS005G037082F00AtanP3 = N3.frac (1076728987501050421405628270766560192770930638477293022543733133209) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1ec8a5c7ca910c9d
  have hBridge2 : q11EdgeS005G037082F00AtanP2 = N3.frac (105051986728926431260835721399009517203018961) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_249e07b1772b0761
  have hBridge3 : q11EdgeS005G037082F00AtanDown = N3.frac (-101239750813) (1099511627776) := by simp only [q11EdgeS005G037082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-101239750813 : Int) * (-101239750813 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10249487144678334160969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G037082F00AtanDown * q11EdgeS005G037082F00AtanDown) = N3.frac (10249487144678334160969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G037082F00AtanDown ^ 2) = (q11EdgeS005G037082F00AtanDown * q11EdgeS005G037082F00AtanDown) := pow_two q11EdgeS005G037082F00AtanDown
  have hBridge10 : (q11EdgeS005G037082F00AtanDown ^ 2) = N3.frac (10249487144678334160969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (105051986728926431260835721399009517203018961 : Int) * (10249487144678334160969 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1076728987501050421405628270766560192770930638477293022543733133209 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G037082F00AtanP2 * (q11EdgeS005G037082F00AtanDown ^ 2)) = N3.frac (1076728987501050421405628270766560192770930638477293022543733133209) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1076728987501050421405628270766560192770930638477293022543733133209 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1076728987501050421405628270766560192770930638477293022543733133209 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G037082F00AtanP2 * (q11EdgeS005G037082F00AtanDown ^ 2)) = q11EdgeS005G037082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G037082F00AtanDown ^ 2) 2 q11EdgeS005G037082F00AtanP2 q11EdgeS005G037082F00AtanP3 q11EdgeS005G037082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_be67227659ea16d0 : q11EdgeS005G037082F00AtanP4 = N3.frac (11035919915694535035020295296075160451572556274814230704347684956798046182120372525519521) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G037082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082F00AtanP4_exact : (q11EdgeS005G037082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G037082F00AtanP4 := by
  have hBridge1 : q11EdgeS005G037082F00AtanP4 = N3.frac (11035919915694535035020295296075160451572556274814230704347684956798046182120372525519521) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_be67227659ea16d0
  have hBridge2 : q11EdgeS005G037082F00AtanP3 = N3.frac (1076728987501050421405628270766560192770930638477293022543733133209) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1ec8a5c7ca910c9d
  have hBridge3 : q11EdgeS005G037082F00AtanDown = N3.frac (-101239750813) (1099511627776) := by simp only [q11EdgeS005G037082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-101239750813 : Int) * (-101239750813 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10249487144678334160969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G037082F00AtanDown * q11EdgeS005G037082F00AtanDown) = N3.frac (10249487144678334160969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G037082F00AtanDown ^ 2) = (q11EdgeS005G037082F00AtanDown * q11EdgeS005G037082F00AtanDown) := pow_two q11EdgeS005G037082F00AtanDown
  have hBridge10 : (q11EdgeS005G037082F00AtanDown ^ 2) = N3.frac (10249487144678334160969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1076728987501050421405628270766560192770930638477293022543733133209 : Int) * (10249487144678334160969 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (11035919915694535035020295296075160451572556274814230704347684956798046182120372525519521 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G037082F00AtanP3 * (q11EdgeS005G037082F00AtanDown ^ 2)) = N3.frac (11035919915694535035020295296075160451572556274814230704347684956798046182120372525519521) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11035919915694535035020295296075160451572556274814230704347684956798046182120372525519521 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (11035919915694535035020295296075160451572556274814230704347684956798046182120372525519521 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G037082F00AtanP3 * (q11EdgeS005G037082F00AtanDown ^ 2)) = q11EdgeS005G037082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G037082F00AtanDown ^ 2) 3 q11EdgeS005G037082F00AtanP3 q11EdgeS005G037082F00AtanP4 q11EdgeS005G037082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_46a8e72139b0d63f : q11EdgeS005G037082F00AtanP5 = N3.frac (113112519305610742149031836054085097747679911525604509709764309242038654523588186530530279076998027818365775849) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G037082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082F00AtanP5_exact : (q11EdgeS005G037082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G037082F00AtanP5 := by
  have hBridge1 : q11EdgeS005G037082F00AtanP5 = N3.frac (113112519305610742149031836054085097747679911525604509709764309242038654523588186530530279076998027818365775849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_46a8e72139b0d63f
  have hBridge2 : q11EdgeS005G037082F00AtanP4 = N3.frac (11035919915694535035020295296075160451572556274814230704347684956798046182120372525519521) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_be67227659ea16d0
  have hBridge3 : q11EdgeS005G037082F00AtanDown = N3.frac (-101239750813) (1099511627776) := by simp only [q11EdgeS005G037082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-101239750813 : Int) * (-101239750813 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10249487144678334160969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G037082F00AtanDown * q11EdgeS005G037082F00AtanDown) = N3.frac (10249487144678334160969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G037082F00AtanDown ^ 2) = (q11EdgeS005G037082F00AtanDown * q11EdgeS005G037082F00AtanDown) := pow_two q11EdgeS005G037082F00AtanDown
  have hBridge10 : (q11EdgeS005G037082F00AtanDown ^ 2) = N3.frac (10249487144678334160969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11035919915694535035020295296075160451572556274814230704347684956798046182120372525519521 : Int) * (10249487144678334160969 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (113112519305610742149031836054085097747679911525604509709764309242038654523588186530530279076998027818365775849 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G037082F00AtanP4 * (q11EdgeS005G037082F00AtanDown ^ 2)) = N3.frac (113112519305610742149031836054085097747679911525604509709764309242038654523588186530530279076998027818365775849) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (113112519305610742149031836054085097747679911525604509709764309242038654523588186530530279076998027818365775849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (113112519305610742149031836054085097747679911525604509709764309242038654523588186530530279076998027818365775849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G037082F00AtanP4 * (q11EdgeS005G037082F00AtanDown ^ 2)) = q11EdgeS005G037082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G037082F00AtanDown ^ 2) 4 q11EdgeS005G037082F00AtanP4 q11EdgeS005G037082F00AtanP5 q11EdgeS005G037082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_cffc53e500c6b581 : q11EdgeS005G037082F00AtanP6 = N3.frac (1159345312525037194603062012952837812512245987494339653549749546700811160307014705654267907831890996198039259601350055345276138637681) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G037082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082F00AtanP6_exact : (q11EdgeS005G037082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G037082F00AtanP6 := by
  have hBridge1 : q11EdgeS005G037082F00AtanP6 = N3.frac (1159345312525037194603062012952837812512245987494339653549749546700811160307014705654267907831890996198039259601350055345276138637681) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_cffc53e500c6b581
  have hBridge2 : q11EdgeS005G037082F00AtanP5 = N3.frac (113112519305610742149031836054085097747679911525604509709764309242038654523588186530530279076998027818365775849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_46a8e72139b0d63f
  have hBridge3 : q11EdgeS005G037082F00AtanDown = N3.frac (-101239750813) (1099511627776) := by simp only [q11EdgeS005G037082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-101239750813 : Int) * (-101239750813 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10249487144678334160969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G037082F00AtanDown * q11EdgeS005G037082F00AtanDown) = N3.frac (10249487144678334160969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G037082F00AtanDown ^ 2) = (q11EdgeS005G037082F00AtanDown * q11EdgeS005G037082F00AtanDown) := pow_two q11EdgeS005G037082F00AtanDown
  have hBridge10 : (q11EdgeS005G037082F00AtanDown ^ 2) = N3.frac (10249487144678334160969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (113112519305610742149031836054085097747679911525604509709764309242038654523588186530530279076998027818365775849 : Int) * (10249487144678334160969 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (1159345312525037194603062012952837812512245987494339653549749546700811160307014705654267907831890996198039259601350055345276138637681 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G037082F00AtanP5 * (q11EdgeS005G037082F00AtanDown ^ 2)) = N3.frac (1159345312525037194603062012952837812512245987494339653549749546700811160307014705654267907831890996198039259601350055345276138637681) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1159345312525037194603062012952837812512245987494339653549749546700811160307014705654267907831890996198039259601350055345276138637681 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (1159345312525037194603062012952837812512245987494339653549749546700811160307014705654267907831890996198039259601350055345276138637681 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G037082F00AtanP5 * (q11EdgeS005G037082F00AtanDown ^ 2)) = q11EdgeS005G037082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G037082F00AtanDown ^ 2) 5 q11EdgeS005G037082F00AtanP5 q11EdgeS005G037082F00AtanP6 q11EdgeS005G037082F00AtanP5_exact hBridge19
def q11EdgeS005G037082F00AtanSeries : QI := ⟨((-14196220014634308969180449008496531711075912799327727853023544182558250486263774950089468163554428694496309855506220504074070662150210988499833678399394478910517 : Rat) / (45045 * 2 ^ 520)), ((-14196220014492876418945779595626249831694477371939554839172016296666640366550054689805360071848051299231741274241166901934171165159447265596740326684248598287307 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS005G037082F00AtanShifted : QI := ⟨((5482621386023471880916929739983564162736560199302353817189934467236482225799927509002529665168982728084912643296436066251339385152833320880932061347115897645276008691438975963 : Rat) / (4295825958251953125 * 2 ^ 520)), ((1096524277207391987999587764902126909098503661414568581671238059646772452922833536917533492086348789873927164637449048202705767143712079492352993074054784653213654698343845281 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS005G037082F00AtanPositive : QI := ⟨((3535750318484707397995005960670952782287382901371816729906318405687750977914106793604187697453628680423408200562121570679340075948234339589067761321668204175483329248085357151 : Rat) / (859165191650390625 * 2 ^ 520)), ((17678751592437025049129763827848175149460244679576372342603647179918139855105911573444021455960428906064122633355827204538320675650161746225476806292053750263252502803338757157 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G037082F00AtanValue : QI := ⟨((1318277976849 : Rat) / 1099511627776), ((1318277976851 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_44e6f21733b3c718 : q11EdgeS005G037082F00AtanSeries.lo = N3.frac (-14196220014634308969180449008496531711075912799327727853023544182558250486263774950089468163554428694496309855506220504074070662150210988499833678399394478910517) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G037082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_068d6892b5ff78f3 : q11EdgeS005G037082F00AtanSeries.hi = N3.frac (-14196220014492876418945779595626249831694477371939554839172016296666640366550054689805360071848051299231741274241166901934171165159447265596740326684248598287307) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G037082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082F00AtanSeries_exact : atser q11EdgeS005G037082F00AtanRatio = q11EdgeS005G037082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G037082F00AtanRatio q11EdgeS005G037082F00AtanDown q11EdgeS005G037082F00AtanUp q11EdgeS005G037082F00AtanH0 q11EdgeS005G037082F00AtanP6 q11EdgeS005G037082F00AtanSeries
    q11EdgeS005G037082F00AtanDown_exact q11EdgeS005G037082F00AtanUp_exact q11EdgeS005G037082F00AtanH0_exact q11EdgeS005G037082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G037082F00AtanDown = N3.frac (-101239750813) (1099511627776) := by simp only [q11EdgeS005G037082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G037082F00AtanUp = N3.frac (-25309937703) (274877906944) := by simp only [q11EdgeS005G037082F00AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G037082F00AtanH0 = N3.frac (8922337530726082944272350248266771758319987592969729567505010280283651929589189672080142723937290601977947247864507936296013) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d6e346f4e1ff0aa4
  have hBridge7 : q11EdgeS005G037082F00AtanP6 = N3.frac (1159345312525037194603062012952837812512245987494339653549749546700811160307014705654267907831890996198039259601350055345276138637681) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_cffc53e500c6b581
  have hInt8 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-101239750813 : Int) * 1 < (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge11 : q11EdgeS005G037082F00AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-101239750813 : Int) * (8922337530726082944272350248266771758319987592969729567505010280283651929589189672080142723937290601977947247864507936296013 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-903295228280186368237702104740386657960261403429507092066205502904920208309236183859986832736886350782614144295061929857469234325408569 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G037082F00AtanDown * q11EdgeS005G037082F00AtanH0) = N3.frac (-903295228280186368237702104740386657960261403429507092066205502904920208309236183859986832736886350782614144295061929857469234325408569) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G037082F00AtanDown) = N3.frac (101239750813) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-101239750813) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (101239750813 : Int) * (1159345312525037194603062012952837812512245987494339653549749546700811160307014705654267907831890996198039259601350055345276138637681 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (117371830546254373405170586638131478459943797284886060773361395006549828134451565376364625118843495549667825041231697321539514952353665732184653 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G037082F00AtanDown) * q11EdgeS005G037082F00AtanP6) = N3.frac (117371830546254373405170586638131478459943797284886060773361395006549828134451565376364625118843495549667825041231697321539514952353665732184653) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (117371830546254373405170586638131478459943797284886060773361395006549828134451565376364625118843495549667825041231697321539514952353665732184653 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (117371830546254373405170586638131478459943797284886060773361395006549828134451565376364625118843495549667825041231697321539514952353665732184653 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G037082F00AtanDown) * q11EdgeS005G037082F00AtanP6) / (13 : Rat)) = N3.frac (117371830546254373405170586638131478459943797284886060773361395006549828134451565376364625118843495549667825041231697321539514952353665732184653) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-903295228280186368237702104740386657960261403429507092066205502904920208309236183859986832736886350782614144295061929857469234325408569 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (117371830546254373405170586638131478459943797284886060773361395006549828134451565376364625118843495549667825041231697321539514952353665732184653 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-14196220014634308969180449008496531711075912799327727853023544182558250486263774950089468163554428694496309855506220504074070662150210988499833678399394478910517 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G037082F00AtanDown * q11EdgeS005G037082F00AtanH0) - (((-q11EdgeS005G037082F00AtanDown) * q11EdgeS005G037082F00AtanP6) / (13 : Rat))) = N3.frac (-14196220014634308969180449008496531711075912799327727853023544182558250486263774950089468163554428694496309855506220504074070662150210988499833678399394478910517) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-903295228280186368237702104740386657960261403429507092066205502904920208309236183859986832736886350782614144295061929857469234325408569 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (117371830546254373405170586638131478459943797284886060773361395006549828134451565376364625118843495549667825041231697321539514952353665732184653 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-14196220014633495582394763465688833878910510548182000442508359922157091091796379559780496414206370487644236270082061306046534926487772719661213867495870439265227 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G037082F00AtanDown * q11EdgeS005G037082F00AtanH0) + (((-q11EdgeS005G037082F00AtanDown) * q11EdgeS005G037082F00AtanP6) / (13 : Rat))) = N3.frac (-14196220014633495582394763465688833878910510548182000442508359922157091091796379559780496414206370487644236270082061306046534926487772719661213867495870439265227) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-25309937703 : Int) * 1099511627776 - (-101239750813 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := by decide +kernel
  have hBridge44 : (q11EdgeS005G037082F00AtanUp - q11EdgeS005G037082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-14196220014633495582394763465688833878910510548182000442508359922157091091796379559780496414206370487644236270082061306046534926487772719661213867495870439265227 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-14196220014492876418945779595626249831694477371939554839172016296666640366550054689805360071848051299231741274241166901934171165159447265596740326684248598287307 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G037082F00AtanDown * q11EdgeS005G037082F00AtanH0) + (((-q11EdgeS005G037082F00AtanDown) * q11EdgeS005G037082F00AtanP6) / (13 : Rat))) + (q11EdgeS005G037082F00AtanUp - q11EdgeS005G037082F00AtanDown)) = N3.frac (-14196220014492876418945779595626249831694477371939554839172016296666640366550054689805360071848051299231741274241166901934171165159447265596740326684248598287307) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G037082F00AtanSeries.lo = N3.frac (-14196220014634308969180449008496531711075912799327727853023544182558250486263774950089468163554428694496309855506220504074070662150210988499833678399394478910517) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_44e6f21733b3c718
  have hBridge53 : q11EdgeS005G037082F00AtanSeries.hi = N3.frac (-14196220014492876418945779595626249831694477371939554839172016296666640366550054689805360071848051299231741274241166901934171165159447265596740326684248598287307) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_068d6892b5ff78f3
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-14196220014634308969180449008496531711075912799327727853023544182558250486263774950089468163554428694496309855506220504074070662150210988499833678399394478910517 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-14196220014634308969180449008496531711075912799327727853023544182558250486263774950089468163554428694496309855506220504074070662150210988499833678399394478910517 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G037082F00AtanDown * q11EdgeS005G037082F00AtanH0) - (((-q11EdgeS005G037082F00AtanDown) * q11EdgeS005G037082F00AtanP6) / (13 : Rat))) = q11EdgeS005G037082F00AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-14196220014492876418945779595626249831694477371939554839172016296666640366550054689805360071848051299231741274241166901934171165159447265596740326684248598287307 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-14196220014492876418945779595626249831694477371939554839172016296666640366550054689805360071848051299231741274241166901934171165159447265596740326684248598287307 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G037082F00AtanDown * q11EdgeS005G037082F00AtanH0) + (((-q11EdgeS005G037082F00AtanDown) * q11EdgeS005G037082F00AtanP6) / (13 : Rat))) + (q11EdgeS005G037082F00AtanUp - q11EdgeS005G037082F00AtanDown)) = q11EdgeS005G037082F00AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_3921adeef4a3ca35 : q11EdgeS005G037082F00AtanShifted.lo = N3.frac (5482621386023471880916929739983564162736560199302353817189934467236482225799927509002529665168982728084912643296436066251339385152833320880932061347115897645276008691438975963) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G037082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9eb782ac32266051 : q11EdgeS005G037082F00AtanShifted.hi = N3.frac (1096524277207391987999587764902126909098503661414568581671238059646772452922833536917533492086348789873927164637449048202705767143712079492352993074054784653213654698343845281) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G037082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082F00AtanShifted_exact : atanS q11EdgeS005G037082F00AtanReduced = q11EdgeS005G037082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G037082F00AtanReduced q11EdgeS005G037082F00AtanRatio q11EdgeS005G037082F00AtanIndex q11EdgeS005G037082F00AtanSeries q11EdgeS005G037082F00AtanShifted
    q11EdgeS005G037082F00AtanIndex_exact q11EdgeS005G037082F00AtanRatio_exact q11EdgeS005G037082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G037082F00AtanSeries.lo = N3.frac (-14196220014634308969180449008496531711075912799327727853023544182558250486263774950089468163554428694496309855506220504074070662150210988499833678399394478910517) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_44e6f21733b3c718
  have hBridge9 : q11EdgeS005G037082F00AtanSeries.hi = N3.frac (-14196220014492876418945779595626249831694477371939554839172016296666640366550054689805360071848051299231741274241166901934171165159447265596740326684248598287307) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_068d6892b5ff78f3
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((463647609000806116214 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-14196220014634308969180449008496531711075912799327727853023544182558250486263774950089468163554428694496309855506220504074070662150210988499833678399394478910517 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (5482621386023471880916929739983564162736560199302353817189934467236482225799927509002529665168982728084912643296436066251339385152833320880932061347115897645276008691438975963 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS005G037082F00AtanSeries.lo) = N3.frac (5482621386023471880916929739983564162736560199302353817189934467236482225799927509002529665168982728084912643296436066251339385152833320880932061347115897645276008691438975963) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((463647609000806116215 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-14196220014492876418945779595626249831694477371939554839172016296666640366550054689805360071848051299231741274241166901934171165159447265596740326684248598287307 : Int) * 1000000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (1096524277207391987999587764902126909098503661414568581671238059646772452922833536917533492086348789873927164637449048202705767143712079492352993074054784653213654698343845281 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS005G037082F00AtanSeries.hi) = N3.frac (1096524277207391987999587764902126909098503661414568581671238059646772452922833536917533492086348789873927164637449048202705767143712079492352993074054784653213654698343845281) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G037082F00AtanShifted.lo = N3.frac (5482621386023471880916929739983564162736560199302353817189934467236482225799927509002529665168982728084912643296436066251339385152833320880932061347115897645276008691438975963) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3921adeef4a3ca35
  have hBridge21 : q11EdgeS005G037082F00AtanShifted.hi = N3.frac (1096524277207391987999587764902126909098503661414568581671238059646772452922833536917533492086348789873927164637449048202705767143712079492352993074054784653213654698343845281) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9eb782ac32266051
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (5482621386023471880916929739983564162736560199302353817189934467236482225799927509002529665168982728084912643296436066251339385152833320880932061347115897645276008691438975963 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (5482621386023471880916929739983564162736560199302353817189934467236482225799927509002529665168982728084912643296436066251339385152833320880932061347115897645276008691438975963 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS005G037082F00AtanSeries.lo) = q11EdgeS005G037082F00AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt27 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt28 : (1096524277207391987999587764902126909098503661414568581671238059646772452922833536917533492086348789873927164637449048202705767143712079492352993074054784653213654698343845281 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (1096524277207391987999587764902126909098503661414568581671238059646772452922833536917533492086348789873927164637449048202705767143712079492352993074054784653213654698343845281 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS005G037082F00AtanSeries.hi) = q11EdgeS005G037082F00AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G037082F00AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_8f8e3dd89ce08909 : q11EdgeS005G037082F00AtanPositive.lo = N3.frac (3535750318484707397995005960670952782287382901371816729906318405687750977914106793604187697453628680423408200562121570679340075948234339589067761321668204175483329248085357151) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G037082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bea0b484b578116b : q11EdgeS005G037082F00AtanPositive.hi = N3.frac (17678751592437025049129763827848175149460244679576372342603647179918139855105911573444021455960428906064122633355827204538320675650161746225476806292053750263252502803338757157) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G037082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082F00AtanPositive_exact : atanP q11EdgeS005G037082F00AtanMagnitude = q11EdgeS005G037082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G037082F00AtanMagnitude q11EdgeS005G037082F00AtanReduced q11EdgeS005G037082F00AtanShifted q11EdgeS005G037082F00AtanPositive
    q11EdgeS005G037082F00AtanReduced_exact q11EdgeS005G037082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G037082F00AtanMagnitude = N3.frac (99565372549833537383) (38827446071250000000) := by simp only [q11EdgeS005G037082F00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (38827446071250000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 38827446071250000000 < (99565372549833537383 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G037082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G037082F00AtanShifted.lo = N3.frac (5482621386023471880916929739983564162736560199302353817189934467236482225799927509002529665168982728084912643296436066251339385152833320880932061347115897645276008691438975963) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3921adeef4a3ca35
  have hBridge24 : q11EdgeS005G037082F00AtanShifted.hi = N3.frac (1096524277207391987999587764902126909098503661414568581671238059646772452922833536917533492086348789873927164637449048202705767143712079492352993074054784653213654698343845281) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9eb782ac32266051
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) - (1096524277207391987999587764902126909098503661414568581671238059646772452922833536917533492086348789873927164637449048202705767143712079492352993074054784653213654698343845281 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (3535750318484707397995005960670952782287382901371816729906318405687750977914106793604187697453628680423408200562121570679340075948234339589067761321668204175483329248085357151 : Int) * 100000000000000000000 * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G037082F00AtanShifted.hi) = N3.frac (3535750318484707397995005960670952782287382901371816729906318405687750977914106793604187697453628680423408200562121570679340075948234339589067761321668204175483329248085357151) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (5482621386023471880916929739983564162736560199302353817189934467236482225799927509002529665168982728084912643296436066251339385152833320880932061347115897645276008691438975963 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (17678751592437025049129763827848175149460244679576372342603647179918139855105911573444021455960428906064122633355827204538320675650161746225476806292053750263252502803338757157 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G037082F00AtanShifted.lo) = N3.frac (17678751592437025049129763827848175149460244679576372342603647179918139855105911573444021455960428906064122633355827204538320675650161746225476806292053750263252502803338757157) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G037082F00AtanPositive.lo = N3.frac (3535750318484707397995005960670952782287382901371816729906318405687750977914106793604187697453628680423408200562121570679340075948234339589067761321668204175483329248085357151) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8f8e3dd89ce08909
  have hBridge46 : q11EdgeS005G037082F00AtanPositive.hi = N3.frac (17678751592437025049129763827848175149460244679576372342603647179918139855105911573444021455960428906064122633355827204538320675650161746225476806292053750263252502803338757157) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bea0b484b578116b
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (3535750318484707397995005960670952782287382901371816729906318405687750977914106793604187697453628680423408200562121570679340075948234339589067761321668204175483329248085357151 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (3535750318484707397995005960670952782287382901371816729906318405687750977914106793604187697453628680423408200562121570679340075948234339589067761321668204175483329248085357151 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G037082F00AtanShifted.hi) = q11EdgeS005G037082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (17678751592437025049129763827848175149460244679576372342603647179918139855105911573444021455960428906064122633355827204538320675650161746225476806292053750263252502803338757157 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (17678751592437025049129763827848175149460244679576372342603647179918139855105911573444021455960428906064122633355827204538320675650161746225476806292053750263252502803338757157 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G037082F00AtanShifted.lo) = q11EdgeS005G037082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G037082F00AtanValue_exact : atanI q11EdgeS005G037082F00AtanArgument = q11EdgeS005G037082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G037082F00AtanArgument q11EdgeS005G037082F00AtanMagnitude q11EdgeS005G037082F00AtanPositive q11EdgeS005G037082F00AtanValue
    q11EdgeS005G037082F00AtanMagnitude_exact q11EdgeS005G037082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G037082F00AtanArgument = N3.frac (99565372549833537383) (38827446071250000000) := by simp only [q11EdgeS005G037082F00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (38827446071250000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 38827446071250000000 ≤ (99565372549833537383 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G037082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G037082F00AtanPositive.lo = N3.frac (3535750318484707397995005960670952782287382901371816729906318405687750977914106793604187697453628680423408200562121570679340075948234339589067761321668204175483329248085357151) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8f8e3dd89ce08909
  have hBridge10 : q11EdgeS005G037082F00AtanPositive.hi = N3.frac (17678751592437025049129763827848175149460244679576372342603647179918139855105911573444021455960428906064122633355827204538320675650161746225476806292053750263252502803338757157) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bea0b484b578116b
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1318277976849 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (3535750318484707397995005960670952782287382901371816729906318405687750977914106793604187697453628680423408200562121570679340075948234339589067761321668204175483329248085357151 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 958859356415652975885530061007199105658983741983481790926248108567296442764253256110784815286752404864435828224437575616040135788685299774582431972073091514081172486331826176 rfl
  have hInt13 : (3535750318484707397995005960670952782287382901371816729906318405687750977914106793604187697453628680423408200562121570679340075948234339589067761321668204175483329248085357151 : Int) * 1099511627776 < ((1318277976849 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1990138242237981234809352536864784970572989077296715277919249084950510494416718050383553210889654650312797985506081292356163690633502850827161238533195746885918827513668173823 rfl
  have hBridge14 : (rdn q11EdgeS005G037082F00AtanPositive.lo) = N3.frac (1318277976849) 1099511627776 := root129_rdn_cert (1318277976849 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1318277976851 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (17678751592437025049129763827848175149460244679576372342603647179918139855105911573444021455960428906064122633355827204538320675650161746225476806292053750263252502803338757157 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 4879586665570679753035281421679218015816370590491437271148572538392137781467409819239514444135923313958381221167048995231623083511847028015750049526192673405000089241839992831 rfl
  have hInt17 : (17678751592437025049129763827848175149460244679576372342603647179918139855105911573444021455960428906064122633355827204538320675650161746225476806292053750263252502803338757157 : Int) * 1099511627776 ≤ (1318277976851 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 9865401327697491300439131567680702365343493505909548073078913429196896904437446713232175686746111961927787847485545344629396048599093724992968303000151518594999910758160007168 rfl
  have hBridge18 : (rup q11EdgeS005G037082F00AtanPositive.hi) = N3.frac (1318277976851) 1099511627776 := root129_rup_cert (1318277976851 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G037082F00AtanValue.lo = N3.frac (1318277976849) (1099511627776) := by simp only [q11EdgeS005G037082F00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G037082F00AtanValue.hi = N3.frac (1318277976851) (1099511627776) := by simp only [q11EdgeS005G037082F00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1318277976849 : Int) * 1099511627776 = (1318277976849 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G037082F00AtanPositive.lo) = q11EdgeS005G037082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1318277976851 : Int) * 1099511627776 = (1318277976851 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G037082F00AtanPositive.hi) = q11EdgeS005G037082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G037082F00 : EV := ⟨⟨((-293408487281 : Rat) / 549755813888), ((-18338030455 : Rat) / 34359738368)⟩, ⟨((-2094567837375 : Rat) / 2199023255552), ((-2094567837373 : Rat) / 2199023255552)⟩, ⟨((1318277976849 : Rat) / 1099511627776), ((1318277976851 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G037082F00AtU_exact : edge q11EdgeS005G037082F00U q11EdgeS005G037082Y = q11EdgeS005G037082F00 := by
  refine q11Edge082_exact q11EdgeS005G037082F00U q11EdgeS005G037082Y q11EdgeS005G037082F00LogArgument q11EdgeS005G037082F00AtanArgument q11EdgeS005G037082F00LogValue q11EdgeS005G037082F00AtanValue q11EdgeS005G037082F00
    q11EdgeS005G037082F00LogArgument_exact q11EdgeS005G037082F00AtanArgument_exact q11EdgeS005G037082F00LogValue_exact q11EdgeS005G037082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G037082F00U = N3.frac (298696117649500612149) (831065587905948005000) := by simp only [q11EdgeS005G037082F00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 831065587905948005000 ≤ (298696117649500612149 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G037082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (166213117581189601 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 166213117581189601 ≤ (23296467642750000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G037082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G037082F00LogValue.lo = N3.frac (-2094567837375) (1099511627776) := by simp only [q11EdgeS005G037082F00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G037082F00LogValue.hi = N3.frac (-2094567837373) (1099511627776) := by simp only [q11EdgeS005G037082F00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (-2094567837375 : Int) * (2199023255552 : Int) = (-2094567837375 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082F00LogValue.lo) = N3.frac (-2094567837375) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (-2094567837373 : Int) * (2199023255552 : Int) = (-2094567837373 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082F00LogValue.hi) = N3.frac (-2094567837373) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G037082F00AtanValue.lo = N3.frac (1318277976849) (1099511627776) := by simp only [q11EdgeS005G037082F00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G037082F00AtanValue.hi = N3.frac (1318277976851) (1099511627776) := by simp only [q11EdgeS005G037082F00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((-2094567837375 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-4293591092927 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082F00LogValue.lo) - (1 : Rat)) = N3.frac (-4293591092927) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (831065587905948005000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (1827532554694174620339939573760000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (298696117649500612149 : Int) * (-4293591092927 : Int) * (1827532554694174620339939573760000 : Int) = (-1282478990231771107632580444170123 : Int) * 831065587905948005000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G037082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082F00LogValue.lo) - (1 : Rat))) = N3.frac (-1282478990231771107632580444170123) (1827532554694174620339939573760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (166213117581189601 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (11422078466838591377124622336 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (23296467642750000 : Int) * (1318277976849 : Int) * (11422078466838591377124622336 : Int) = (1919451264488291381418421875 : Int) * 166213117581189601 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G037082Y * q11EdgeS005G037082F00AtanValue.lo) = N3.frac (1919451264488291381418421875) (11422078466838591377124622336) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1827532554694174620339939573760000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (11422078466838591377124622336 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (1827532554694174620339939573760000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-1282478990231771107632580444170123 : Int) * 11422078466838591377124622336 + (1919451264488291381418421875 : Int) * 1827532554694174620339939573760000) * (1827532554694174620339939573760000 : Int) = (-975366787913644486605632944170123 : Int) * 1827532554694174620339939573760000 * 11422078466838591377124622336 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G037082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G037082Y * q11EdgeS005G037082F00AtanValue.lo)) = N3.frac (-975366787913644486605632944170123) (1827532554694174620339939573760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((-2094567837373 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-4293591092925 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082F00LogValue.hi) - (1 : Rat)) = N3.frac (-4293591092925) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (831065587905948005000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (73101302187766984813597582950400 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (298696117649500612149 : Int) * (-4293591092925 : Int) * (73101302187766984813597582950400 : Int) = (-51299159609246948615891257717833 : Int) * 831065587905948005000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G037082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082F00LogValue.hi) - (1 : Rat))) = N3.frac (-51299159609246948615891257717833) (73101302187766984813597582950400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (166213117581189601 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (11422078466838591377124622336 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (23296467642750000 : Int) * (1318277976851 : Int) * (11422078466838591377124622336 : Int) = (1919451264491203439873765625 : Int) * 166213117581189601 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G037082Y * q11EdgeS005G037082F00AtanValue.hi) = N3.frac (1919451264491203439873765625) (11422078466838591377124622336) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (73101302187766984813597582950400 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (11422078466838591377124622336 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (5623177091366691139507506380800 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-51299159609246948615891257717833 : Int) * 11422078466838591377124622336 + (1919451264491203439873765625 : Int) * 73101302187766984813597582950400) * (5623177091366691139507506380800 : Int) = (-3001128578192557430823012132141 : Int) * 73101302187766984813597582950400 * 11422078466838591377124622336 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G037082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G037082Y * q11EdgeS005G037082F00AtanValue.hi)) = N3.frac (-3001128578192557430823012132141) (5623177091366691139507506380800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1827532554694174620339939573760000 : Nat) := by decide +kernel
  have hInt79 : (-586816974562 : Int) * 1827532554694174620339939573760000 ≤ (-975366787913644486605632944170123 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (-975366787913644486605632944170123 : Int) * 1099511627776 < ((-586816974562 : Int)+1) * 1827532554694174620339939573760000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G037082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G037082Y * q11EdgeS005G037082F00AtanValue.lo))) = N3.frac (-586816974562) 1099511627776 := root129_rdn_cert (-586816974562 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5623177091366691139507506380800 : Nat) := by decide +kernel
  have hInt83 : ((-586816974560 : Int)-1) * 5623177091366691139507506380800 < (-3001128578192557430823012132141 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (-3001128578192557430823012132141 : Int) * 1099511627776 ≤ (-586816974560 : Int) * 5623177091366691139507506380800 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G037082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G037082Y * q11EdgeS005G037082F00AtanValue.hi))) = N3.frac (-586816974560) 1099511627776 := root129_rup_cert (-586816974560 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G037082F00.g.lo = N3.frac (-293408487281) (549755813888) := by simp only [q11EdgeS005G037082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (-586816974562 : Int) * 549755813888 = (-293408487281 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G037082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G037082Y * q11EdgeS005G037082F00AtanValue.lo))) = q11EdgeS005G037082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G037082F00.g.hi = N3.frac (-18338030455) (34359738368) := by simp only [q11EdgeS005G037082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (-586816974560 : Int) * 34359738368 = (-18338030455 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G037082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G037082Y * q11EdgeS005G037082F00AtanValue.hi))) = q11EdgeS005G037082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G037082F00.l.lo = N3.frac (-2094567837375) (2199023255552) := by simp only [q11EdgeS005G037082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (-2094567837375 : Int) * 2199023255552 = (-2094567837375 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082F00LogValue.lo) = q11EdgeS005G037082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G037082F00.l.hi = N3.frac (-2094567837373) (2199023255552) := by simp only [q11EdgeS005G037082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (-2094567837373 : Int) * 2199023255552 = (-2094567837373 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082F00LogValue.hi) = q11EdgeS005G037082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G037082F00.a.lo = N3.frac (1318277976849) (1099511627776) := by simp only [q11EdgeS005G037082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1318277976849 : Int) * 1099511627776 = (1318277976849 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G037082F00AtanValue.lo = q11EdgeS005G037082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G037082F00.a.hi = N3.frac (1318277976851) (1099511627776) := by simp only [q11EdgeS005G037082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (1318277976851 : Int) * 1099511627776 = (1318277976851 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G037082F00AtanValue.hi = q11EdgeS005G037082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G037082F00_exact : edge (q11EdgeS005G037082X + frequencyEdge 0) q11EdgeS005G037082Y = q11EdgeS005G037082F00 := by
  rw [q11EdgeS005G037082F00U_exact]
  exact q11EdgeS005G037082F00AtU_exact

end Li2Lean.P0.Q11Data
end
