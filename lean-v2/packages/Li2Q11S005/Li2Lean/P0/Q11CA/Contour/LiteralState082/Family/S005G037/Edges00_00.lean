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

def q11EdgeS005G037082P00U : Rat := ((-324603073279960391601 : Rat) / 831065587905948005000)
def q11EdgeS005G037082P00LogArgument : Rat := ((118935290298537779483002863111385271343201 : Rat) / 690670011401458990954349657763480025000000)
def q11EdgeS005G037082P00AtanArgument : Rat := ((-36067008142217821289 : Rat) / 12942482023750000000)
theorem q11EdgeS005G037082P00U_exact : q11EdgeS005G037082X - pinnedEdge 0 = q11EdgeS005G037082P00U := by
  have hBridge1 : q11EdgeS005G037082X = N3.frac (-116836676303473390351) (831065587905948005000) := by simp only [q11EdgeS005G037082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (831065587905948005000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (831065587905948005000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((-116836676303473390351 : Int) * 32 - (8 : Int) * 831065587905948005000) * (831065587905948005000 : Int) = (-324603073279960391601 : Int) * 831065587905948005000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G037082X - pinnedEdge 0) = N3.frac (-324603073279960391601) (831065587905948005000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G037082P00U = N3.frac (-324603073279960391601) (831065587905948005000) := by simp only [q11EdgeS005G037082P00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (831065587905948005000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (831065587905948005000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-324603073279960391601 : Int) * 831065587905948005000 = (-324603073279960391601 : Int) * 831065587905948005000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G037082X - pinnedEdge 0) = q11EdgeS005G037082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G037082P00LogArgument_exact : q11EdgeS005G037082P00U ^ 2 + q11EdgeS005G037082Y ^ 2 = q11EdgeS005G037082P00LogArgument := by
  have hBridge1 : q11EdgeS005G037082P00U = N3.frac (-324603073279960391601) (831065587905948005000) := by simp only [q11EdgeS005G037082P00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (831065587905948005000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (831065587905948005000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (690670011401458990954349657763480025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-324603073279960391601 : Int) * (-324603073279960391601 : Int) * (690670011401458990954349657763480025000000 : Int) = (105367155182795335942313800611385271343201 : Int) * 831065587905948005000 * 831065587905948005000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G037082P00U * q11EdgeS005G037082P00U) = N3.frac (105367155182795335942313800611385271343201) (690670011401458990954349657763480025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082P00U ^ 2) = (q11EdgeS005G037082P00U * q11EdgeS005G037082P00U) := pow_two q11EdgeS005G037082P00U
  have hBridge8 : (q11EdgeS005G037082P00U ^ 2) = N3.frac (105367155182795335942313800611385271343201) (690670011401458990954349657763480025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((105367155182795335942313800611385271343201 : Int) * 27626800456058359638173986310539201 + (542725404629697741627562500000000 : Int) * 690670011401458990954349657763480025000000) * (690670011401458990954349657763480025000000 : Int) = (118935290298537779483002863111385271343201 : Int) * 690670011401458990954349657763480025000000 * 27626800456058359638173986310539201 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G037082P00U ^ 2) + (q11EdgeS005G037082Y ^ 2)) = N3.frac (118935290298537779483002863111385271343201) (690670011401458990954349657763480025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G037082P00LogArgument = N3.frac (118935290298537779483002863111385271343201) (690670011401458990954349657763480025000000) := by simp only [q11EdgeS005G037082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (690670011401458990954349657763480025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (690670011401458990954349657763480025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (118935290298537779483002863111385271343201 : Int) * 690670011401458990954349657763480025000000 = (118935290298537779483002863111385271343201 : Int) * 690670011401458990954349657763480025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G037082P00U ^ 2) + (q11EdgeS005G037082Y ^ 2)) = q11EdgeS005G037082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G037082P00AtanArgument_exact : q11EdgeS005G037082P00U / q11EdgeS005G037082Y = q11EdgeS005G037082P00AtanArgument := by
  have hBridge1 : q11EdgeS005G037082P00U = N3.frac (-324603073279960391601) (831065587905948005000) := by simp only [q11EdgeS005G037082P00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G037082Y = N3.frac (23296467642750000) (166213117581189601) := by simp only [q11EdgeS005G037082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (831065587905948005000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (166213117581189601 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (12942482023750000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (23296467642750000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-324603073279960391601 : Int) * 166213117581189601 * (12942482023750000000 : Int) = (-36067008142217821289 : Int) * 831065587905948005000 * (23296467642750000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G037082P00U / q11EdgeS005G037082Y) = N3.frac (-36067008142217821289) (12942482023750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G037082P00AtanArgument = N3.frac (-36067008142217821289) (12942482023750000000) := by simp only [q11EdgeS005G037082P00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (12942482023750000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (12942482023750000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-36067008142217821289 : Int) * 12942482023750000000 = (-36067008142217821289 : Int) * 12942482023750000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G037082P00U / q11EdgeS005G037082Y) = q11EdgeS005G037082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G037082P00LogK : Int := -2
def q11EdgeS005G037082P00LogDown : Rat := ((378677899655 : Rat) / 549755813888)
def q11EdgeS005G037082P00LogUp : Rat := ((757355799311 : Rat) / 1099511627776)
def q11EdgeS005G037082P00LogY : Rat := ((-171077914233 : Rat) / 928433713543)
theorem q11EdgeS005G037082P00LogK_exact : logRed q11EdgeS005G037082P00LogArgument = q11EdgeS005G037082P00LogK := by
  have hBridge1 : q11EdgeS005G037082P00LogArgument = N3.frac (118935290298537779483002863111385271343201) (690670011401458990954349657763480025000000) := by simp only [q11EdgeS005G037082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (690670011401458990954349657763480025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (303658522757727931092949274039769971896801 : Int) * 118935290298537779483002863111385271343201 + (-52290839271466333812982031506893257778521 : Int) * 690670011401458990954349657763480025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G037082P00LogArgument.num = (118935290298537779483002863111385271343201 : Int) ∧ q11EdgeS005G037082P00LogArgument.den = (690670011401458990954349657763480025000000 : Nat) := N3.canonical hInt2 (303658522757727931092949274039769971896801) (-52290839271466333812982031506893257778521) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 136 ≤ 118935290298537779483002863111385271343201 := by decide +kernel
  have hInt6 : (118935290298537779483002863111385271343201 : Nat) < 2 ^ (136 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 118935290298537779483002863111385271343201 = 136 := N3.log2 hInt5 hInt6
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
  have hInt22 : (118935290298537779483002863111385271343201 : Int) * 4 * (172667502850364747738587414440870006250000 : Int) = (118935290298537779483002863111385271343201 : Int) * 690670011401458990954349657763480025000000 * (1 : Int) := by decide +kernel
  have hBridge23 : (q11EdgeS005G037082P00LogArgument / pow2z (-2 : Int)) = N3.frac (118935290298537779483002863111385271343201) (172667502850364747738587414440870006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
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
  have hInt42 : (118935290298537779483002863111385271343201 : Int) * 3 ≤ (4 : Int) * 172667502850364747738587414440870006250000 := by decide +kernel
  have hBridge43 : (q11EdgeS005G037082P00LogArgument / pow2z (-2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge23, hBridge31] using N3.le hInt40 hInt41 hInt42
  have hInt44 : 0 < (3 : Int) := by decide +kernel
  have hInt45 : 0 < (172667502850364747738587414440870006250000 : Int) := by decide +kernel
  have hInt46 : (2 : Int) * 172667502850364747738587414440870006250000 ≤ (118935290298537779483002863111385271343201 : Int) * 3 := by decide +kernel
  have hBridge47 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G037082P00LogArgument / pow2z (-2 : Int)) := by simpa only [hBridge39, hBridge23] using N3.le hInt44 hInt45 hInt46
  have hInt48 : (136 : Int) - 138 = -2 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G037082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G037082P00LogArgument.den : Int) = -2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 118935290298537779483002863111385271343201 : Int) - (Nat.log2 690670011401458990954349657763480025000000 : Int)) = -2
    rw [hBridge7, hBridge10]
    exact hInt48
  exact root129_logRed_middle q11EdgeS005G037082P00LogArgument (-2) he hBridge43 hBridge47
theorem q11EdgeS005G037082P00LogDown_exact : rdn (q11EdgeS005G037082P00LogArgument / pow2z q11EdgeS005G037082P00LogK) = q11EdgeS005G037082P00LogDown := by
  have hInt1 : (-2 : Int) < 0 := by decide +kernel
  have hInt2 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge3 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge3]
  have hBridge6 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge5
  have hBridge7 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS005G037082P00LogK = pow2z (-2 : Int) := by simp only [q11EdgeS005G037082P00LogK]
  have hBridge9 : pow2z q11EdgeS005G037082P00LogK = N3.frac (1) (4) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS005G037082P00LogArgument = N3.frac (118935290298537779483002863111385271343201) (690670011401458990954349657763480025000000) := by simp only [q11EdgeS005G037082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (690670011401458990954349657763480025000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (172667502850364747738587414440870006250000 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (118935290298537779483002863111385271343201 : Int) * 4 * (172667502850364747738587414440870006250000 : Int) = (118935290298537779483002863111385271343201 : Int) * 690670011401458990954349657763480025000000 * (1 : Int) := by decide +kernel
  have hBridge16 : (q11EdgeS005G037082P00LogArgument / pow2z q11EdgeS005G037082P00LogK) = N3.frac (118935290298537779483002863111385271343201) (172667502850364747738587414440870006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (172667502850364747738587414440870006250000 : Nat) := by decide +kernel
  have hInt18 : (757355799310 : Int) * 172667502850364747738587414440870006250000 ≤ (118935290298537779483002863111385271343201 : Int) * 1099511627776 := by decide +kernel
  have hInt19 : (118935290298537779483002863111385271343201 : Int) * 1099511627776 < ((757355799310 : Int)+1) * 172667502850364747738587414440870006250000 := by decide +kernel
  have hBridge20 : (rdn (q11EdgeS005G037082P00LogArgument / pow2z q11EdgeS005G037082P00LogK)) = N3.frac (757355799310) 1099511627776 := root129_rdn_cert (757355799310 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G037082P00LogDown = N3.frac (378677899655) (549755813888) := by simp only [q11EdgeS005G037082P00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (757355799310 : Int) * 549755813888 = (378677899655 : Int) * 1099511627776 := by decide +kernel
  have hBridge25 : (rdn (q11EdgeS005G037082P00LogArgument / pow2z q11EdgeS005G037082P00LogK)) = q11EdgeS005G037082P00LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS005G037082P00LogUp_exact : rup (q11EdgeS005G037082P00LogArgument / pow2z q11EdgeS005G037082P00LogK) = q11EdgeS005G037082P00LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge8 : ((1 : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hInt9 : (-2 : Int) < 0 := by decide +kernel
  have hInt10 : (-(-2 : Int)).toNat = 2 := by decide +kernel
  have hInt11 : (2 : Nat) ^ 2 = 4 := by decide +kernel
  have hBridge12 : (2 : Rat) ^ 2 = 4 := by exact_mod_cast hInt11
  have hBridge13 : pow2z (-2 : Int) = ((1 : Rat) / (4 : Rat)) := by rw [root129_pow2z_neg _ hInt9, hInt10, hBridge12]
  have hBridge14 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge13.trans hBridge8
  have hBridge15 : pow2z q11EdgeS005G037082P00LogK = pow2z (-2 : Int) := by simp only [q11EdgeS005G037082P00LogK]
  have hBridge16 : pow2z q11EdgeS005G037082P00LogK = N3.frac (1) (4) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS005G037082P00LogArgument = N3.frac (118935290298537779483002863111385271343201) (690670011401458990954349657763480025000000) := by simp only [q11EdgeS005G037082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt18 : (690670011401458990954349657763480025000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (172667502850364747738587414440870006250000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (118935290298537779483002863111385271343201 : Int) * 4 * (172667502850364747738587414440870006250000 : Int) = (118935290298537779483002863111385271343201 : Int) * 690670011401458990954349657763480025000000 * (1 : Int) := by decide +kernel
  have hBridge23 : (q11EdgeS005G037082P00LogArgument / pow2z q11EdgeS005G037082P00LogK) = N3.frac (118935290298537779483002863111385271343201) (172667502850364747738587414440870006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (172667502850364747738587414440870006250000 : Nat) := by decide +kernel
  have hInt25 : ((757355799311 : Int)-1) * 172667502850364747738587414440870006250000 < (118935290298537779483002863111385271343201 : Int) * 1099511627776 := by decide +kernel
  have hInt26 : (118935290298537779483002863111385271343201 : Int) * 1099511627776 ≤ (757355799311 : Int) * 172667502850364747738587414440870006250000 := by decide +kernel
  have hBridge27 : (rup (q11EdgeS005G037082P00LogArgument / pow2z q11EdgeS005G037082P00LogK)) = N3.frac (757355799311) 1099511627776 := root129_rup_cert (757355799311 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS005G037082P00LogUp = N3.frac (757355799311) (1099511627776) := by simp only [q11EdgeS005G037082P00LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt29 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (757355799311 : Int) * 1099511627776 = (757355799311 : Int) * 1099511627776 := by decide +kernel
  have hBridge32 : (rup (q11EdgeS005G037082P00LogArgument / pow2z q11EdgeS005G037082P00LogK)) = q11EdgeS005G037082P00LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS005G037082P00LogY_exact : logCoordinate q11EdgeS005G037082P00LogDown = q11EdgeS005G037082P00LogY := by
  have hBridge1 : q11EdgeS005G037082P00LogDown = N3.frac (378677899655) (549755813888) := by simp only [q11EdgeS005G037082P00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((378677899655 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-171077914233 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G037082P00LogDown - (1 : Rat)) = N3.frac (-171077914233) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((378677899655 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (928433713543 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G037082P00LogDown + (1 : Rat)) = N3.frac (928433713543) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (928433713543 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (928433713543 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-171077914233 : Int) * 549755813888 * (928433713543 : Int) = (-171077914233 : Int) * 549755813888 * (928433713543 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G037082P00LogDown - (1 : Rat)) / (q11EdgeS005G037082P00LogDown + (1 : Rat))) = N3.frac (-171077914233) (928433713543) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G037082P00LogDown = ((q11EdgeS005G037082P00LogDown - (1 : Rat)) / (q11EdgeS005G037082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G037082P00LogDown = N3.frac (-171077914233) (928433713543) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G037082P00LogY = N3.frac (-171077914233) (928433713543) := by simp only [q11EdgeS005G037082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (928433713543 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (928433713543 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-171077914233 : Int) * 928433713543 = (-171077914233 : Int) * 928433713543 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G037082P00LogDown = q11EdgeS005G037082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G037082P00LogH0 : Rat := ((26476517702870053454128414808551416122133069709936521861587215172369944353884024157692660460469858867437260483014600122964 : Rat) / 26174097292930509952073350738079094918552721573915902360173159736109077198320464357884484352733389541148420281791863658695)
def q11EdgeS005G037082P00LogH1 : Rat := ((30998769799907896828377908017124789473622907041908111082676960983231287819525286845957603984005463 : Rat) / 91094291531942705455126591839680866818532209045413704126560930115241491837389306214692777515544165)
def q11EdgeS005G037082P00LogH2 : Rat := ((7220781267698888405157372889856777968620941197593422981142578913880881824 : Rat) / 35226387102555870220295127300941261795671007394849849622147324676247782695)
def q11EdgeS005G037082P00LogH3 : Rat := ((1199302511594759726324391933809751329446464705713 : Rat) / 8173278439938161313908592555302801522141740864811)
def q11EdgeS005G037082P00LogH4 : Rat := ((9745289639520522533545940 : Rat) / 85336926883881292779672051)
def q11EdgeS005G037082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G037082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G037082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G037082P00LogP1 : Rat := ((29267652738313703978289 : Rat) / 861989160443245381612849)
def q11EdgeS005G037082P00LogP2 : Rat := ((856595496810521654842281496996558345383367521 : Rat) / 743025312721651028537144777754800138376521896801)
def q11EdgeS005G037082P00LogP3 : Rat := ((25070539537853651793686894067695467060289300843543788186189491751569 : Rat) / 640479765501015822187184132744386578103109225360906356766314994113596049)
def q11EdgeS005G037082P00LogP4 : Rat := ((733755845156064414553675194351049313181141148600594771416302981964618061655996146157685441 : Rat) / 552086615345107305788646011149581011021407327547961843191278364334796920226601855846622894033601)
def q11EdgeS005G037082P00LogP5 : Rat := ((21475311270735574827634503726831002182892904656991207494475689612839185259785242924189340355447305682353955390449 : Rat) / 475892678053281999128606377055983543973685846798470952003148358838346858151281170143354260958788900748153096032579339249)
def q11EdgeS005G037082P00LogP6 : Rat := ((628531952719083196458645210830644774375778580040516012237346453719561836243987212950529392355613713068660173893065245451580687613961761 : Rat) / 410214330016236217362475812785607149524876899036431761280819456053109516023467247892826630555758637031060185885541520404495635228621474348410401)
theorem q11EdgeS005G037082P00LogH6_exact : hsum (q11EdgeS005G037082P00LogY ^ 2) 6 0 = q11EdgeS005G037082P00LogH6 := by
  have hBridge1 : q11EdgeS005G037082P00LogY = N3.frac (-171077914233) (928433713543) := by simp only [q11EdgeS005G037082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (928433713543 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (928433713543 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (861989160443245381612849 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-171077914233 : Int) * (-171077914233 : Int) * (861989160443245381612849 : Int) = (29267652738313703978289 : Int) * 928433713543 * 928433713543 := by decide +kernel
  have hBridge6 : (q11EdgeS005G037082P00LogY * q11EdgeS005G037082P00LogY) = N3.frac (29267652738313703978289) (861989160443245381612849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082P00LogY ^ 2) = (q11EdgeS005G037082P00LogY * q11EdgeS005G037082P00LogY) := pow_two q11EdgeS005G037082P00LogY
  have hBridge8 : (q11EdgeS005G037082P00LogY ^ 2) = N3.frac (29267652738313703978289) (861989160443245381612849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G037082P00LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G037082P00LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G037082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G037082P00LogH5_exact : hsum (q11EdgeS005G037082P00LogY ^ 2) 5 1 = q11EdgeS005G037082P00LogH5 := by
  have hBridge1 : q11EdgeS005G037082P00LogY = N3.frac (-171077914233) (928433713543) := by simp only [q11EdgeS005G037082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (928433713543 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (928433713543 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (861989160443245381612849 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-171077914233 : Int) * (-171077914233 : Int) * (861989160443245381612849 : Int) = (29267652738313703978289 : Int) * 928433713543 * 928433713543 := by decide +kernel
  have hBridge6 : (q11EdgeS005G037082P00LogY * q11EdgeS005G037082P00LogY) = N3.frac (29267652738313703978289) (861989160443245381612849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082P00LogY ^ 2) = (q11EdgeS005G037082P00LogY * q11EdgeS005G037082P00LogY) := pow_two q11EdgeS005G037082P00LogY
  have hBridge8 : (q11EdgeS005G037082P00LogY ^ 2) = N3.frac (29267652738313703978289) (861989160443245381612849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G037082P00LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G037082P00LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G037082P00LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G037082P00LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (861989160443245381612849 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (29267652738313703978289 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 861989160443245381612849 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G037082P00LogY ^ 2) * q11EdgeS005G037082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G037082P00LogY ^ 2) * q11EdgeS005G037082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G037082P00LogY ^ 2) * q11EdgeS005G037082P00LogH6)) = q11EdgeS005G037082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G037082P00LogY ^ 2) 5 0 q11EdgeS005G037082P00LogH6 q11EdgeS005G037082P00LogH5 q11EdgeS005G037082P00LogH6_exact hBridge32
theorem q11EdgeS005G037082P00LogH4_exact : hsum (q11EdgeS005G037082P00LogY ^ 2) 4 2 = q11EdgeS005G037082P00LogH4 := by
  have hBridge1 : q11EdgeS005G037082P00LogY = N3.frac (-171077914233) (928433713543) := by simp only [q11EdgeS005G037082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (928433713543 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (928433713543 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (861989160443245381612849 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-171077914233 : Int) * (-171077914233 : Int) * (861989160443245381612849 : Int) = (29267652738313703978289 : Int) * 928433713543 * 928433713543 := by decide +kernel
  have hBridge6 : (q11EdgeS005G037082P00LogY * q11EdgeS005G037082P00LogY) = N3.frac (29267652738313703978289) (861989160443245381612849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082P00LogY ^ 2) = (q11EdgeS005G037082P00LogY * q11EdgeS005G037082P00LogY) := pow_two q11EdgeS005G037082P00LogY
  have hBridge8 : (q11EdgeS005G037082P00LogY ^ 2) = N3.frac (29267652738313703978289) (861989160443245381612849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G037082P00LogH4 = N3.frac (9745289639520522533545940) (85336926883881292779672051) := by simp only [q11EdgeS005G037082P00LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G037082P00LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G037082P00LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (861989160443245381612849 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (9481880764875699197741339 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (29267652738313703978289 : Int) * (1 : Int) * (9481880764875699197741339 : Int) = (29267652738313703978289 : Int) * 861989160443245381612849 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G037082P00LogY ^ 2) * q11EdgeS005G037082P00LogH5) = N3.frac (29267652738313703978289) (9481880764875699197741339) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (9481880764875699197741339 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (85336926883881292779672051 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 9481880764875699197741339 + (29267652738313703978289 : Int) * 9) * (85336926883881292779672051 : Int) = (9745289639520522533545940 : Int) * 9 * 9481880764875699197741339 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G037082P00LogY ^ 2) * q11EdgeS005G037082P00LogH5)) = N3.frac (9745289639520522533545940) (85336926883881292779672051) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (85336926883881292779672051 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (85336926883881292779672051 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (9745289639520522533545940 : Int) * 85336926883881292779672051 = (9745289639520522533545940 : Int) * 85336926883881292779672051 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G037082P00LogY ^ 2) * q11EdgeS005G037082P00LogH5)) = q11EdgeS005G037082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G037082P00LogY ^ 2) 4 1 q11EdgeS005G037082P00LogH5 q11EdgeS005G037082P00LogH4 q11EdgeS005G037082P00LogH5_exact hBridge32
theorem q11EdgeS005G037082P00LogH3_exact : hsum (q11EdgeS005G037082P00LogY ^ 2) 3 3 = q11EdgeS005G037082P00LogH3 := by
  have hBridge1 : q11EdgeS005G037082P00LogY = N3.frac (-171077914233) (928433713543) := by simp only [q11EdgeS005G037082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (928433713543 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (928433713543 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (861989160443245381612849 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-171077914233 : Int) * (-171077914233 : Int) * (861989160443245381612849 : Int) = (29267652738313703978289 : Int) * 928433713543 * 928433713543 := by decide +kernel
  have hBridge6 : (q11EdgeS005G037082P00LogY * q11EdgeS005G037082P00LogY) = N3.frac (29267652738313703978289) (861989160443245381612849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082P00LogY ^ 2) = (q11EdgeS005G037082P00LogY * q11EdgeS005G037082P00LogY) := pow_two q11EdgeS005G037082P00LogY
  have hBridge8 : (q11EdgeS005G037082P00LogY ^ 2) = N3.frac (29267652738313703978289) (861989160443245381612849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G037082P00LogH3 = N3.frac (1199302511594759726324391933809751329446464705713) (8173278439938161313908592555302801522141740864811) := by simp only [q11EdgeS005G037082P00LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G037082P00LogH4 = N3.frac (9745289639520522533545940) (85336926883881292779672051) := by simp only [q11EdgeS005G037082P00LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (861989160443245381612849 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (85336926883881292779672051 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (8173278439938161313908592555302801522141740864811 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (29267652738313703978289 : Int) * (9745289639520522533545940 : Int) * (8173278439938161313908592555302801522141740864811 : Int) = (31691305889308110051735854480779683426216010740 : Int) * 861989160443245381612849 * 85336926883881292779672051 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G037082P00LogY ^ 2) * q11EdgeS005G037082P00LogH4) = N3.frac (31691305889308110051735854480779683426216010740) (8173278439938161313908592555302801522141740864811) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (8173278439938161313908592555302801522141740864811 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (8173278439938161313908592555302801522141740864811 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 8173278439938161313908592555302801522141740864811 + (31691305889308110051735854480779683426216010740 : Int) * 7) * (8173278439938161313908592555302801522141740864811 : Int) = (1199302511594759726324391933809751329446464705713 : Int) * 7 * 8173278439938161313908592555302801522141740864811 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G037082P00LogY ^ 2) * q11EdgeS005G037082P00LogH4)) = N3.frac (1199302511594759726324391933809751329446464705713) (8173278439938161313908592555302801522141740864811) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8173278439938161313908592555302801522141740864811 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8173278439938161313908592555302801522141740864811 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1199302511594759726324391933809751329446464705713 : Int) * 8173278439938161313908592555302801522141740864811 = (1199302511594759726324391933809751329446464705713 : Int) * 8173278439938161313908592555302801522141740864811 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G037082P00LogY ^ 2) * q11EdgeS005G037082P00LogH4)) = q11EdgeS005G037082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G037082P00LogY ^ 2) 3 2 q11EdgeS005G037082P00LogH4 q11EdgeS005G037082P00LogH3 q11EdgeS005G037082P00LogH4_exact hBridge32
theorem q11EdgeS005G037082P00LogH2_exact : hsum (q11EdgeS005G037082P00LogY ^ 2) 2 4 = q11EdgeS005G037082P00LogH2 := by
  have hBridge1 : q11EdgeS005G037082P00LogY = N3.frac (-171077914233) (928433713543) := by simp only [q11EdgeS005G037082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (928433713543 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (928433713543 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (861989160443245381612849 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-171077914233 : Int) * (-171077914233 : Int) * (861989160443245381612849 : Int) = (29267652738313703978289 : Int) * 928433713543 * 928433713543 := by decide +kernel
  have hBridge6 : (q11EdgeS005G037082P00LogY * q11EdgeS005G037082P00LogY) = N3.frac (29267652738313703978289) (861989160443245381612849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082P00LogY ^ 2) = (q11EdgeS005G037082P00LogY * q11EdgeS005G037082P00LogY) := pow_two q11EdgeS005G037082P00LogY
  have hBridge8 : (q11EdgeS005G037082P00LogY ^ 2) = N3.frac (29267652738313703978289) (861989160443245381612849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G037082P00LogH2 = N3.frac (7220781267698888405157372889856777968620941197593422981142578913880881824) (35226387102555870220295127300941261795671007394849849622147324676247782695) := by simp only [q11EdgeS005G037082P00LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G037082P00LogH3 = N3.frac (1199302511594759726324391933809751329446464705713) (8173278439938161313908592555302801522141740864811) := by simp only [q11EdgeS005G037082P00LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (861989160443245381612849 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (8173278439938161313908592555302801522141740864811 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (7045277420511174044059025460188252359134201478969969924429464935249556539 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (29267652738313703978289 : Int) * (1199302511594759726324391933809751329446464705713 : Int) * (7045277420511174044059025460188252359134201478969969924429464935249556539 : Int) = (35100769437542872219669485933705121897347943724690611342622795726265057 : Int) * 861989160443245381612849 * 8173278439938161313908592555302801522141740864811 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G037082P00LogY ^ 2) * q11EdgeS005G037082P00LogH3) = N3.frac (35100769437542872219669485933705121897347943724690611342622795726265057) (7045277420511174044059025460188252359134201478969969924429464935249556539) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (7045277420511174044059025460188252359134201478969969924429464935249556539 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (35226387102555870220295127300941261795671007394849849622147324676247782695 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 7045277420511174044059025460188252359134201478969969924429464935249556539 + (35100769437542872219669485933705121897347943724690611342622795726265057 : Int) * 5) * (35226387102555870220295127300941261795671007394849849622147324676247782695 : Int) = (7220781267698888405157372889856777968620941197593422981142578913880881824 : Int) * 5 * 7045277420511174044059025460188252359134201478969969924429464935249556539 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G037082P00LogY ^ 2) * q11EdgeS005G037082P00LogH3)) = N3.frac (7220781267698888405157372889856777968620941197593422981142578913880881824) (35226387102555870220295127300941261795671007394849849622147324676247782695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (35226387102555870220295127300941261795671007394849849622147324676247782695 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (35226387102555870220295127300941261795671007394849849622147324676247782695 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (7220781267698888405157372889856777968620941197593422981142578913880881824 : Int) * 35226387102555870220295127300941261795671007394849849622147324676247782695 = (7220781267698888405157372889856777968620941197593422981142578913880881824 : Int) * 35226387102555870220295127300941261795671007394849849622147324676247782695 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G037082P00LogY ^ 2) * q11EdgeS005G037082P00LogH3)) = q11EdgeS005G037082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G037082P00LogY ^ 2) 2 3 q11EdgeS005G037082P00LogH3 q11EdgeS005G037082P00LogH2 q11EdgeS005G037082P00LogH3_exact hBridge32
theorem q11EdgeS005G037082P00LogH1_exact : hsum (q11EdgeS005G037082P00LogY ^ 2) 1 5 = q11EdgeS005G037082P00LogH1 := by
  have hBridge1 : q11EdgeS005G037082P00LogY = N3.frac (-171077914233) (928433713543) := by simp only [q11EdgeS005G037082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (928433713543 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (928433713543 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (861989160443245381612849 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-171077914233 : Int) * (-171077914233 : Int) * (861989160443245381612849 : Int) = (29267652738313703978289 : Int) * 928433713543 * 928433713543 := by decide +kernel
  have hBridge6 : (q11EdgeS005G037082P00LogY * q11EdgeS005G037082P00LogY) = N3.frac (29267652738313703978289) (861989160443245381612849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082P00LogY ^ 2) = (q11EdgeS005G037082P00LogY * q11EdgeS005G037082P00LogY) := pow_two q11EdgeS005G037082P00LogY
  have hBridge8 : (q11EdgeS005G037082P00LogY ^ 2) = N3.frac (29267652738313703978289) (861989160443245381612849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G037082P00LogH1 = N3.frac (30998769799907896828377908017124789473622907041908111082676960983231287819525286845957603984005463) (91094291531942705455126591839680866818532209045413704126560930115241491837389306214692777515544165) := by simp only [q11EdgeS005G037082P00LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G037082P00LogH2 = N3.frac (7220781267698888405157372889856777968620941197593422981142578913880881824) (35226387102555870220295127300941261795671007394849849622147324676247782695) := by simp only [q11EdgeS005G037082P00LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (861989160443245381612849 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (35226387102555870220295127300941261795671007394849849622147324676247782695 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (30364763843980901818375530613226955606177403015137901375520310038413830612463102071564259171848055 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (29267652738313703978289 : Int) * (7220781267698888405157372889856777968620941197593422981142578913880881824 : Int) * (30364763843980901818375530613226955606177403015137901375520310038413830612463102071564259171848055 : Int) = (211335318642331670000792467965944622481834675590069902385550314939152402354061591464448270719136 : Int) * 861989160443245381612849 * 35226387102555870220295127300941261795671007394849849622147324676247782695 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G037082P00LogY ^ 2) * q11EdgeS005G037082P00LogH2) = N3.frac (211335318642331670000792467965944622481834675590069902385550314939152402354061591464448270719136) (30364763843980901818375530613226955606177403015137901375520310038413830612463102071564259171848055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (30364763843980901818375530613226955606177403015137901375520310038413830612463102071564259171848055 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (91094291531942705455126591839680866818532209045413704126560930115241491837389306214692777515544165 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 30364763843980901818375530613226955606177403015137901375520310038413830612463102071564259171848055 + (211335318642331670000792467965944622481834675590069902385550314939152402354061591464448270719136 : Int) * 3) * (91094291531942705455126591839680866818532209045413704126560930115241491837389306214692777515544165 : Int) = (30998769799907896828377908017124789473622907041908111082676960983231287819525286845957603984005463 : Int) * 3 * 30364763843980901818375530613226955606177403015137901375520310038413830612463102071564259171848055 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G037082P00LogY ^ 2) * q11EdgeS005G037082P00LogH2)) = N3.frac (30998769799907896828377908017124789473622907041908111082676960983231287819525286845957603984005463) (91094291531942705455126591839680866818532209045413704126560930115241491837389306214692777515544165) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (91094291531942705455126591839680866818532209045413704126560930115241491837389306214692777515544165 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (91094291531942705455126591839680866818532209045413704126560930115241491837389306214692777515544165 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (30998769799907896828377908017124789473622907041908111082676960983231287819525286845957603984005463 : Int) * 91094291531942705455126591839680866818532209045413704126560930115241491837389306214692777515544165 = (30998769799907896828377908017124789473622907041908111082676960983231287819525286845957603984005463 : Int) * 91094291531942705455126591839680866818532209045413704126560930115241491837389306214692777515544165 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G037082P00LogY ^ 2) * q11EdgeS005G037082P00LogH2)) = q11EdgeS005G037082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G037082P00LogY ^ 2) 1 4 q11EdgeS005G037082P00LogH2 q11EdgeS005G037082P00LogH1 q11EdgeS005G037082P00LogH2_exact hBridge32
theorem q11EdgeS005G037082P00LogH0_exact : hsum (q11EdgeS005G037082P00LogY ^ 2) 0 6 = q11EdgeS005G037082P00LogH0 := by
  have hBridge1 : q11EdgeS005G037082P00LogY = N3.frac (-171077914233) (928433713543) := by simp only [q11EdgeS005G037082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (928433713543 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (928433713543 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (861989160443245381612849 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-171077914233 : Int) * (-171077914233 : Int) * (861989160443245381612849 : Int) = (29267652738313703978289 : Int) * 928433713543 * 928433713543 := by decide +kernel
  have hBridge6 : (q11EdgeS005G037082P00LogY * q11EdgeS005G037082P00LogY) = N3.frac (29267652738313703978289) (861989160443245381612849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082P00LogY ^ 2) = (q11EdgeS005G037082P00LogY * q11EdgeS005G037082P00LogY) := pow_two q11EdgeS005G037082P00LogY
  have hBridge8 : (q11EdgeS005G037082P00LogY ^ 2) = N3.frac (29267652738313703978289) (861989160443245381612849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G037082P00LogH0 = N3.frac (26476517702870053454128414808551416122133069709936521861587215172369944353884024157692660460469858867437260483014600122964) (26174097292930509952073350738079094918552721573915902360173159736109077198320464357884484352733389541148420281791863658695) := by simp only [q11EdgeS005G037082P00LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G037082P00LogH1 = N3.frac (30998769799907896828377908017124789473622907041908111082676960983231287819525286845957603984005463) (91094291531942705455126591839680866818532209045413704126560930115241491837389306214692777515544165) := by simp only [q11EdgeS005G037082P00LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (861989160443245381612849 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (91094291531942705455126591839680866818532209045413704126560930115241491837389306214692777515544165 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (26174097292930509952073350738079094918552721573915902360173159736109077198320464357884484352733389541148420281791863658695 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (29267652738313703978289 : Int) * (30998769799907896828377908017124789473622907041908111082676960983231287819525286845957603984005463 : Int) * (26174097292930509952073350738079094918552721573915902360173159736109077198320464357884484352733389541148420281791863658695 : Int) = (302420409939543502055064070472321203580348136020619501414055436260867155563559799808176107736469326288840201222736464269 : Int) * 861989160443245381612849 * 91094291531942705455126591839680866818532209045413704126560930115241491837389306214692777515544165 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G037082P00LogY ^ 2) * q11EdgeS005G037082P00LogH1) = N3.frac (302420409939543502055064070472321203580348136020619501414055436260867155563559799808176107736469326288840201222736464269) (26174097292930509952073350738079094918552721573915902360173159736109077198320464357884484352733389541148420281791863658695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (26174097292930509952073350738079094918552721573915902360173159736109077198320464357884484352733389541148420281791863658695 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (26174097292930509952073350738079094918552721573915902360173159736109077198320464357884484352733389541148420281791863658695 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 26174097292930509952073350738079094918552721573915902360173159736109077198320464357884484352733389541148420281791863658695 + (302420409939543502055064070472321203580348136020619501414055436260867155563559799808176107736469326288840201222736464269 : Int) * 1) * (26174097292930509952073350738079094918552721573915902360173159736109077198320464357884484352733389541148420281791863658695 : Int) = (26476517702870053454128414808551416122133069709936521861587215172369944353884024157692660460469858867437260483014600122964 : Int) * 1 * 26174097292930509952073350738079094918552721573915902360173159736109077198320464357884484352733389541148420281791863658695 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G037082P00LogY ^ 2) * q11EdgeS005G037082P00LogH1)) = N3.frac (26476517702870053454128414808551416122133069709936521861587215172369944353884024157692660460469858867437260483014600122964) (26174097292930509952073350738079094918552721573915902360173159736109077198320464357884484352733389541148420281791863658695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (26174097292930509952073350738079094918552721573915902360173159736109077198320464357884484352733389541148420281791863658695 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (26174097292930509952073350738079094918552721573915902360173159736109077198320464357884484352733389541148420281791863658695 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (26476517702870053454128414808551416122133069709936521861587215172369944353884024157692660460469858867437260483014600122964 : Int) * 26174097292930509952073350738079094918552721573915902360173159736109077198320464357884484352733389541148420281791863658695 = (26476517702870053454128414808551416122133069709936521861587215172369944353884024157692660460469858867437260483014600122964 : Int) * 26174097292930509952073350738079094918552721573915902360173159736109077198320464357884484352733389541148420281791863658695 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G037082P00LogY ^ 2) * q11EdgeS005G037082P00LogH1)) = q11EdgeS005G037082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G037082P00LogY ^ 2) 0 5 q11EdgeS005G037082P00LogH1 q11EdgeS005G037082P00LogH0 q11EdgeS005G037082P00LogH1_exact hBridge32
theorem q11EdgeS005G037082P00LogP0_exact : (q11EdgeS005G037082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G037082P00LogP0 := by
  have hBridge1 : q11EdgeS005G037082P00LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G037082P00LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G037082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G037082P00LogP1_exact : (q11EdgeS005G037082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G037082P00LogP1 := by
  have hBridge1 : q11EdgeS005G037082P00LogP1 = N3.frac (29267652738313703978289) (861989160443245381612849) := by simp only [q11EdgeS005G037082P00LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G037082P00LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G037082P00LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G037082P00LogY = N3.frac (-171077914233) (928433713543) := by simp only [q11EdgeS005G037082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (928433713543 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (928433713543 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (861989160443245381612849 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-171077914233 : Int) * (-171077914233 : Int) * (861989160443245381612849 : Int) = (29267652738313703978289 : Int) * 928433713543 * 928433713543 := by decide +kernel
  have hBridge8 : (q11EdgeS005G037082P00LogY * q11EdgeS005G037082P00LogY) = N3.frac (29267652738313703978289) (861989160443245381612849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G037082P00LogY ^ 2) = (q11EdgeS005G037082P00LogY * q11EdgeS005G037082P00LogY) := pow_two q11EdgeS005G037082P00LogY
  have hBridge10 : (q11EdgeS005G037082P00LogY ^ 2) = N3.frac (29267652738313703978289) (861989160443245381612849) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (861989160443245381612849 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (861989160443245381612849 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (29267652738313703978289 : Int) * (861989160443245381612849 : Int) = (29267652738313703978289 : Int) * 1 * 861989160443245381612849 := by decide +kernel
  have hBridge15 : (q11EdgeS005G037082P00LogP0 * (q11EdgeS005G037082P00LogY ^ 2)) = N3.frac (29267652738313703978289) (861989160443245381612849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (861989160443245381612849 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (861989160443245381612849 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (29267652738313703978289 : Int) * 861989160443245381612849 = (29267652738313703978289 : Int) * 861989160443245381612849 := by decide +kernel
  have hBridge19 : (q11EdgeS005G037082P00LogP0 * (q11EdgeS005G037082P00LogY ^ 2)) = q11EdgeS005G037082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G037082P00LogY ^ 2) 0 q11EdgeS005G037082P00LogP0 q11EdgeS005G037082P00LogP1 q11EdgeS005G037082P00LogP0_exact hBridge19
theorem q11EdgeS005G037082P00LogP2_exact : (q11EdgeS005G037082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G037082P00LogP2 := by
  have hBridge1 : q11EdgeS005G037082P00LogP2 = N3.frac (856595496810521654842281496996558345383367521) (743025312721651028537144777754800138376521896801) := by simp only [q11EdgeS005G037082P00LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G037082P00LogP1 = N3.frac (29267652738313703978289) (861989160443245381612849) := by simp only [q11EdgeS005G037082P00LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G037082P00LogY = N3.frac (-171077914233) (928433713543) := by simp only [q11EdgeS005G037082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (928433713543 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (928433713543 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (861989160443245381612849 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-171077914233 : Int) * (-171077914233 : Int) * (861989160443245381612849 : Int) = (29267652738313703978289 : Int) * 928433713543 * 928433713543 := by decide +kernel
  have hBridge8 : (q11EdgeS005G037082P00LogY * q11EdgeS005G037082P00LogY) = N3.frac (29267652738313703978289) (861989160443245381612849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G037082P00LogY ^ 2) = (q11EdgeS005G037082P00LogY * q11EdgeS005G037082P00LogY) := pow_two q11EdgeS005G037082P00LogY
  have hBridge10 : (q11EdgeS005G037082P00LogY ^ 2) = N3.frac (29267652738313703978289) (861989160443245381612849) := hBridge9.trans hBridge8
  have hInt11 : (861989160443245381612849 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (861989160443245381612849 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (743025312721651028537144777754800138376521896801 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (29267652738313703978289 : Int) * (29267652738313703978289 : Int) * (743025312721651028537144777754800138376521896801 : Int) = (856595496810521654842281496996558345383367521 : Int) * 861989160443245381612849 * 861989160443245381612849 := by decide +kernel
  have hBridge15 : (q11EdgeS005G037082P00LogP1 * (q11EdgeS005G037082P00LogY ^ 2)) = N3.frac (856595496810521654842281496996558345383367521) (743025312721651028537144777754800138376521896801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (743025312721651028537144777754800138376521896801 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (743025312721651028537144777754800138376521896801 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (856595496810521654842281496996558345383367521 : Int) * 743025312721651028537144777754800138376521896801 = (856595496810521654842281496996558345383367521 : Int) * 743025312721651028537144777754800138376521896801 := by decide +kernel
  have hBridge19 : (q11EdgeS005G037082P00LogP1 * (q11EdgeS005G037082P00LogY ^ 2)) = q11EdgeS005G037082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G037082P00LogY ^ 2) 1 q11EdgeS005G037082P00LogP1 q11EdgeS005G037082P00LogP2 q11EdgeS005G037082P00LogP1_exact hBridge19
theorem q11EdgeS005G037082P00LogP3_exact : (q11EdgeS005G037082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G037082P00LogP3 := by
  have hBridge1 : q11EdgeS005G037082P00LogP3 = N3.frac (25070539537853651793686894067695467060289300843543788186189491751569) (640479765501015822187184132744386578103109225360906356766314994113596049) := by simp only [q11EdgeS005G037082P00LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G037082P00LogP2 = N3.frac (856595496810521654842281496996558345383367521) (743025312721651028537144777754800138376521896801) := by simp only [q11EdgeS005G037082P00LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G037082P00LogY = N3.frac (-171077914233) (928433713543) := by simp only [q11EdgeS005G037082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (928433713543 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (928433713543 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (861989160443245381612849 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-171077914233 : Int) * (-171077914233 : Int) * (861989160443245381612849 : Int) = (29267652738313703978289 : Int) * 928433713543 * 928433713543 := by decide +kernel
  have hBridge8 : (q11EdgeS005G037082P00LogY * q11EdgeS005G037082P00LogY) = N3.frac (29267652738313703978289) (861989160443245381612849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G037082P00LogY ^ 2) = (q11EdgeS005G037082P00LogY * q11EdgeS005G037082P00LogY) := pow_two q11EdgeS005G037082P00LogY
  have hBridge10 : (q11EdgeS005G037082P00LogY ^ 2) = N3.frac (29267652738313703978289) (861989160443245381612849) := hBridge9.trans hBridge8
  have hInt11 : (743025312721651028537144777754800138376521896801 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (861989160443245381612849 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (640479765501015822187184132744386578103109225360906356766314994113596049 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (856595496810521654842281496996558345383367521 : Int) * (29267652738313703978289 : Int) * (640479765501015822187184132744386578103109225360906356766314994113596049 : Int) = (25070539537853651793686894067695467060289300843543788186189491751569 : Int) * 743025312721651028537144777754800138376521896801 * 861989160443245381612849 := by decide +kernel
  have hBridge15 : (q11EdgeS005G037082P00LogP2 * (q11EdgeS005G037082P00LogY ^ 2)) = N3.frac (25070539537853651793686894067695467060289300843543788186189491751569) (640479765501015822187184132744386578103109225360906356766314994113596049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (640479765501015822187184132744386578103109225360906356766314994113596049 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (640479765501015822187184132744386578103109225360906356766314994113596049 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (25070539537853651793686894067695467060289300843543788186189491751569 : Int) * 640479765501015822187184132744386578103109225360906356766314994113596049 = (25070539537853651793686894067695467060289300843543788186189491751569 : Int) * 640479765501015822187184132744386578103109225360906356766314994113596049 := by decide +kernel
  have hBridge19 : (q11EdgeS005G037082P00LogP2 * (q11EdgeS005G037082P00LogY ^ 2)) = q11EdgeS005G037082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G037082P00LogY ^ 2) 2 q11EdgeS005G037082P00LogP2 q11EdgeS005G037082P00LogP3 q11EdgeS005G037082P00LogP2_exact hBridge19
theorem q11EdgeS005G037082P00LogP4_exact : (q11EdgeS005G037082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G037082P00LogP4 := by
  have hBridge1 : q11EdgeS005G037082P00LogP4 = N3.frac (733755845156064414553675194351049313181141148600594771416302981964618061655996146157685441) (552086615345107305788646011149581011021407327547961843191278364334796920226601855846622894033601) := by simp only [q11EdgeS005G037082P00LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G037082P00LogP3 = N3.frac (25070539537853651793686894067695467060289300843543788186189491751569) (640479765501015822187184132744386578103109225360906356766314994113596049) := by simp only [q11EdgeS005G037082P00LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G037082P00LogY = N3.frac (-171077914233) (928433713543) := by simp only [q11EdgeS005G037082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (928433713543 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (928433713543 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (861989160443245381612849 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-171077914233 : Int) * (-171077914233 : Int) * (861989160443245381612849 : Int) = (29267652738313703978289 : Int) * 928433713543 * 928433713543 := by decide +kernel
  have hBridge8 : (q11EdgeS005G037082P00LogY * q11EdgeS005G037082P00LogY) = N3.frac (29267652738313703978289) (861989160443245381612849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G037082P00LogY ^ 2) = (q11EdgeS005G037082P00LogY * q11EdgeS005G037082P00LogY) := pow_two q11EdgeS005G037082P00LogY
  have hBridge10 : (q11EdgeS005G037082P00LogY ^ 2) = N3.frac (29267652738313703978289) (861989160443245381612849) := hBridge9.trans hBridge8
  have hInt11 : (640479765501015822187184132744386578103109225360906356766314994113596049 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (861989160443245381612849 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (552086615345107305788646011149581011021407327547961843191278364334796920226601855846622894033601 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (25070539537853651793686894067695467060289300843543788186189491751569 : Int) * (29267652738313703978289 : Int) * (552086615345107305788646011149581011021407327547961843191278364334796920226601855846622894033601 : Int) = (733755845156064414553675194351049313181141148600594771416302981964618061655996146157685441 : Int) * 640479765501015822187184132744386578103109225360906356766314994113596049 * 861989160443245381612849 := by decide +kernel
  have hBridge15 : (q11EdgeS005G037082P00LogP3 * (q11EdgeS005G037082P00LogY ^ 2)) = N3.frac (733755845156064414553675194351049313181141148600594771416302981964618061655996146157685441) (552086615345107305788646011149581011021407327547961843191278364334796920226601855846622894033601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (552086615345107305788646011149581011021407327547961843191278364334796920226601855846622894033601 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (552086615345107305788646011149581011021407327547961843191278364334796920226601855846622894033601 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (733755845156064414553675194351049313181141148600594771416302981964618061655996146157685441 : Int) * 552086615345107305788646011149581011021407327547961843191278364334796920226601855846622894033601 = (733755845156064414553675194351049313181141148600594771416302981964618061655996146157685441 : Int) * 552086615345107305788646011149581011021407327547961843191278364334796920226601855846622894033601 := by decide +kernel
  have hBridge19 : (q11EdgeS005G037082P00LogP3 * (q11EdgeS005G037082P00LogY ^ 2)) = q11EdgeS005G037082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G037082P00LogY ^ 2) 3 q11EdgeS005G037082P00LogP3 q11EdgeS005G037082P00LogP4 q11EdgeS005G037082P00LogP3_exact hBridge19
theorem q11EdgeS005G037082P00LogP5_exact : (q11EdgeS005G037082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G037082P00LogP5 := by
  have hBridge1 : q11EdgeS005G037082P00LogP5 = N3.frac (21475311270735574827634503726831002182892904656991207494475689612839185259785242924189340355447305682353955390449) (475892678053281999128606377055983543973685846798470952003148358838346858151281170143354260958788900748153096032579339249) := by simp only [q11EdgeS005G037082P00LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G037082P00LogP4 = N3.frac (733755845156064414553675194351049313181141148600594771416302981964618061655996146157685441) (552086615345107305788646011149581011021407327547961843191278364334796920226601855846622894033601) := by simp only [q11EdgeS005G037082P00LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G037082P00LogY = N3.frac (-171077914233) (928433713543) := by simp only [q11EdgeS005G037082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (928433713543 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (928433713543 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (861989160443245381612849 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-171077914233 : Int) * (-171077914233 : Int) * (861989160443245381612849 : Int) = (29267652738313703978289 : Int) * 928433713543 * 928433713543 := by decide +kernel
  have hBridge8 : (q11EdgeS005G037082P00LogY * q11EdgeS005G037082P00LogY) = N3.frac (29267652738313703978289) (861989160443245381612849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G037082P00LogY ^ 2) = (q11EdgeS005G037082P00LogY * q11EdgeS005G037082P00LogY) := pow_two q11EdgeS005G037082P00LogY
  have hBridge10 : (q11EdgeS005G037082P00LogY ^ 2) = N3.frac (29267652738313703978289) (861989160443245381612849) := hBridge9.trans hBridge8
  have hInt11 : (552086615345107305788646011149581011021407327547961843191278364334796920226601855846622894033601 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (861989160443245381612849 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (475892678053281999128606377055983543973685846798470952003148358838346858151281170143354260958788900748153096032579339249 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (733755845156064414553675194351049313181141148600594771416302981964618061655996146157685441 : Int) * (29267652738313703978289 : Int) * (475892678053281999128606377055983543973685846798470952003148358838346858151281170143354260958788900748153096032579339249 : Int) = (21475311270735574827634503726831002182892904656991207494475689612839185259785242924189340355447305682353955390449 : Int) * 552086615345107305788646011149581011021407327547961843191278364334796920226601855846622894033601 * 861989160443245381612849 := by decide +kernel
  have hBridge15 : (q11EdgeS005G037082P00LogP4 * (q11EdgeS005G037082P00LogY ^ 2)) = N3.frac (21475311270735574827634503726831002182892904656991207494475689612839185259785242924189340355447305682353955390449) (475892678053281999128606377055983543973685846798470952003148358838346858151281170143354260958788900748153096032579339249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (475892678053281999128606377055983543973685846798470952003148358838346858151281170143354260958788900748153096032579339249 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (475892678053281999128606377055983543973685846798470952003148358838346858151281170143354260958788900748153096032579339249 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (21475311270735574827634503726831002182892904656991207494475689612839185259785242924189340355447305682353955390449 : Int) * 475892678053281999128606377055983543973685846798470952003148358838346858151281170143354260958788900748153096032579339249 = (21475311270735574827634503726831002182892904656991207494475689612839185259785242924189340355447305682353955390449 : Int) * 475892678053281999128606377055983543973685846798470952003148358838346858151281170143354260958788900748153096032579339249 := by decide +kernel
  have hBridge19 : (q11EdgeS005G037082P00LogP4 * (q11EdgeS005G037082P00LogY ^ 2)) = q11EdgeS005G037082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G037082P00LogY ^ 2) 4 q11EdgeS005G037082P00LogP4 q11EdgeS005G037082P00LogP5 q11EdgeS005G037082P00LogP4_exact hBridge19
theorem q11EdgeS005G037082P00LogP6_exact : (q11EdgeS005G037082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G037082P00LogP6 := by
  have hBridge1 : q11EdgeS005G037082P00LogP6 = N3.frac (628531952719083196458645210830644774375778580040516012237346453719561836243987212950529392355613713068660173893065245451580687613961761) (410214330016236217362475812785607149524876899036431761280819456053109516023467247892826630555758637031060185885541520404495635228621474348410401) := by simp only [q11EdgeS005G037082P00LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G037082P00LogP5 = N3.frac (21475311270735574827634503726831002182892904656991207494475689612839185259785242924189340355447305682353955390449) (475892678053281999128606377055983543973685846798470952003148358838346858151281170143354260958788900748153096032579339249) := by simp only [q11EdgeS005G037082P00LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G037082P00LogY = N3.frac (-171077914233) (928433713543) := by simp only [q11EdgeS005G037082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (928433713543 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (928433713543 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (861989160443245381612849 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-171077914233 : Int) * (-171077914233 : Int) * (861989160443245381612849 : Int) = (29267652738313703978289 : Int) * 928433713543 * 928433713543 := by decide +kernel
  have hBridge8 : (q11EdgeS005G037082P00LogY * q11EdgeS005G037082P00LogY) = N3.frac (29267652738313703978289) (861989160443245381612849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G037082P00LogY ^ 2) = (q11EdgeS005G037082P00LogY * q11EdgeS005G037082P00LogY) := pow_two q11EdgeS005G037082P00LogY
  have hBridge10 : (q11EdgeS005G037082P00LogY ^ 2) = N3.frac (29267652738313703978289) (861989160443245381612849) := hBridge9.trans hBridge8
  have hInt11 : (475892678053281999128606377055983543973685846798470952003148358838346858151281170143354260958788900748153096032579339249 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (861989160443245381612849 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (410214330016236217362475812785607149524876899036431761280819456053109516023467247892826630555758637031060185885541520404495635228621474348410401 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (21475311270735574827634503726831002182892904656991207494475689612839185259785242924189340355447305682353955390449 : Int) * (29267652738313703978289 : Int) * (410214330016236217362475812785607149524876899036431761280819456053109516023467247892826630555758637031060185885541520404495635228621474348410401 : Int) = (628531952719083196458645210830644774375778580040516012237346453719561836243987212950529392355613713068660173893065245451580687613961761 : Int) * 475892678053281999128606377055983543973685846798470952003148358838346858151281170143354260958788900748153096032579339249 * 861989160443245381612849 := by decide +kernel
  have hBridge15 : (q11EdgeS005G037082P00LogP5 * (q11EdgeS005G037082P00LogY ^ 2)) = N3.frac (628531952719083196458645210830644774375778580040516012237346453719561836243987212950529392355613713068660173893065245451580687613961761) (410214330016236217362475812785607149524876899036431761280819456053109516023467247892826630555758637031060185885541520404495635228621474348410401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (410214330016236217362475812785607149524876899036431761280819456053109516023467247892826630555758637031060185885541520404495635228621474348410401 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (410214330016236217362475812785607149524876899036431761280819456053109516023467247892826630555758637031060185885541520404495635228621474348410401 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (628531952719083196458645210830644774375778580040516012237346453719561836243987212950529392355613713068660173893065245451580687613961761 : Int) * 410214330016236217362475812785607149524876899036431761280819456053109516023467247892826630555758637031060185885541520404495635228621474348410401 = (628531952719083196458645210830644774375778580040516012237346453719561836243987212950529392355613713068660173893065245451580687613961761 : Int) * 410214330016236217362475812785607149524876899036431761280819456053109516023467247892826630555758637031060185885541520404495635228621474348410401 := by decide +kernel
  have hBridge19 : (q11EdgeS005G037082P00LogP5 * (q11EdgeS005G037082P00LogY ^ 2)) = q11EdgeS005G037082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G037082P00LogY ^ 2) 5 q11EdgeS005G037082P00LogP5 q11EdgeS005G037082P00LogP6 q11EdgeS005G037082P00LogP5_exact hBridge19
def q11EdgeS005G037082P00LogPositive : QI := ⟨((-1934131763899 : Rat) / 1099511627776), ((-1934131762611 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G037082P00LogPositive_exact : logPos q11EdgeS005G037082P00LogArgument q11EdgeS005G037082P00LogK = q11EdgeS005G037082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G037082P00LogArgument q11EdgeS005G037082P00LogK q11EdgeS005G037082P00LogDown q11EdgeS005G037082P00LogUp q11EdgeS005G037082P00LogY q11EdgeS005G037082P00LogH0 q11EdgeS005G037082P00LogP6 q11EdgeS005G037082P00LogPositive
    q11EdgeS005G037082P00LogDown_exact q11EdgeS005G037082P00LogUp_exact q11EdgeS005G037082P00LogY_exact q11EdgeS005G037082P00LogH0_exact q11EdgeS005G037082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G037082P00LogDown = N3.frac (378677899655) (549755813888) := by simp only [q11EdgeS005G037082P00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G037082P00LogUp = N3.frac (757355799311) (1099511627776) := by simp only [q11EdgeS005G037082P00LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G037082P00LogY = N3.frac (-171077914233) (928433713543) := by simp only [q11EdgeS005G037082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G037082P00LogH0 = N3.frac (26476517702870053454128414808551416122133069709936521861587215172369944353884024157692660460469858867437260483014600122964) (26174097292930509952073350738079094918552721573915902360173159736109077198320464357884484352733389541148420281791863658695) := by simp only [q11EdgeS005G037082P00LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G037082P00LogP6 = N3.frac (628531952719083196458645210830644774375778580040516012237346453719561836243987212950529392355613713068660173893065245451580687613961761) (410214330016236217362475812785607149524876899036431761280819456053109516023467247892826630555758637031060185885541520404495635228621474348410401) := by simp only [q11EdgeS005G037082P00LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 549755813888 < (378677899655 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G037082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (928433713543 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-171077914233 : Int) * 1 < (0 : Int) * 928433713543 := by decide +kernel
  have hBridge16 : q11EdgeS005G037082P00LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G037082P00LogY) = N3.frac (171077914233) (928433713543) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-171077914233) (928433713543))
  have hInt18 : (928433713543 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (26174097292930509952073350738079094918552721573915902360173159736109077198320464357884484352733389541148420281791863658695 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (24300914348311256835848179978081894033688284417900072992637364998311876452947535006362864779029937554298024647152118482844945551206385 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-171077914233 : Int) * (26476517702870053454128414808551416122133069709936521861587215172369944353884024157692660460469858867437260483014600122964 : Int) * (24300914348311256835848179978081894033688284417900072992637364998311876452947535006362864779029937554298024647152118482844945551206385 : Int) = (-4529547424760109182769506348385606282312974752849530474910947094508021651520753685278645033429852802205046165421651913123226445746612 : Int) * 928433713543 * 26174097292930509952073350738079094918552721573915902360173159736109077198320464357884484352733389541148420281791863658695 := by decide +kernel
  have hBridge22 : (q11EdgeS005G037082P00LogY * q11EdgeS005G037082P00LogH0) = N3.frac (-4529547424760109182769506348385606282312974752849530474910947094508021651520753685278645033429852802205046165421651913123226445746612) (24300914348311256835848179978081894033688284417900072992637364998311876452947535006362864779029937554298024647152118482844945551206385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (24300914348311256835848179978081894033688284417900072992637364998311876452947535006362864779029937554298024647152118482844945551206385 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (24300914348311256835848179978081894033688284417900072992637364998311876452947535006362864779029937554298024647152118482844945551206385 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-4529547424760109182769506348385606282312974752849530474910947094508021651520753685278645033429852802205046165421651913123226445746612 : Int) * (24300914348311256835848179978081894033688284417900072992637364998311876452947535006362864779029937554298024647152118482844945551206385 : Int) = (-9059094849520218365539012696771212564625949505699060949821894189016043303041507370557290066859705604410092330843303826246452891493224 : Int) * 1 * 24300914348311256835848179978081894033688284417900072992637364998311876452947535006362864779029937554298024647152118482844945551206385 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G037082P00LogY * q11EdgeS005G037082P00LogH0)) = N3.frac (-9059094849520218365539012696771212564625949505699060949821894189016043303041507370557290066859705604410092330843303826246452891493224) (24300914348311256835848179978081894033688284417900072992637364998311876452947535006362864779029937554298024647152118482844945551206385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (928433713543 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (410214330016236217362475812785607149524876899036431761280819456053109516023467247892826630555758637031060185885541520404495635228621474348410401 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (380856813765527922769734751765058485135312327432328618573863289641513757794139159295771170277967105302343444616049187740660190087243769229970384819435760743 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (171077914233 : Int) * (628531952719083196458645210830644774375778580040516012237346453719561836243987212950529392355613713068660173893065245451580687613961761 : Int) * (380856813765527922769734751765058485135312327432328618573863289641513757794139159295771170277967105302343444616049187740660190087243769229970384819435760743 : Int) = (107527935499975326226143594709861249398749084028769924006603935048941903655288835279099374257359288640438916469500681774838614229900515561699644313 : Int) * 928433713543 * 410214330016236217362475812785607149524876899036431761280819456053109516023467247892826630555758637031060185885541520404495635228621474348410401 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G037082P00LogY) * q11EdgeS005G037082P00LogP6) = N3.frac (107527935499975326226143594709861249398749084028769924006603935048941903655288835279099374257359288640438916469500681774838614229900515561699644313) (380856813765527922769734751765058485135312327432328618573863289641513757794139159295771170277967105302343444616049187740660190087243769229970384819435760743) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (928433713543 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (928433713543 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (861989160443245381612849 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-171077914233 : Int) * (-171077914233 : Int) * (861989160443245381612849 : Int) = (29267652738313703978289 : Int) * 928433713543 * 928433713543 := by decide +kernel
  have hBridge37 : (q11EdgeS005G037082P00LogY * q11EdgeS005G037082P00LogY) = N3.frac (29267652738313703978289) (861989160443245381612849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G037082P00LogY ^ 2) = (q11EdgeS005G037082P00LogY * q11EdgeS005G037082P00LogY) := pow_two q11EdgeS005G037082P00LogY
  have hBridge39 : (q11EdgeS005G037082P00LogY ^ 2) = N3.frac (29267652738313703978289) (861989160443245381612849) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (861989160443245381612849 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (861989160443245381612849 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 861989160443245381612849 - (29267652738313703978289 : Int) * 1) * (861989160443245381612849 : Int) = (832721507704931677634560 : Int) * 1 * 861989160443245381612849 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G037082P00LogY ^ 2)) = N3.frac (832721507704931677634560) (861989160443245381612849) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (380856813765527922769734751765058485135312327432328618573863289641513757794139159295771170277967105302343444616049187740660190087243769229970384819435760743 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (861989160443245381612849 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (367925346086075582127642775685311711568184197456621637560354391259059179913188100231920747539363624566806785433408683782487770600817419783307090911475793920 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (832721507704931677634560 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (107527935499975326226143594709861249398749084028769924006603935048941903655288835279099374257359288640438916469500681774838614229900515561699644313 : Int) * 861989160443245381612849 * (367925346086075582127642775685311711568184197456621637560354391259059179913188100231920747539363624566806785433408683782487770600817419783307090911475793920 : Int) = (107527935499975326226143594709861249398749084028769924006603935048941903655288835279099374257359288640438916469500681774838614229900515561699644313 : Int) * 380856813765527922769734751765058485135312327432328618573863289641513757794139159295771170277967105302343444616049187740660190087243769229970384819435760743 * (832721507704931677634560 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G037082P00LogY) * q11EdgeS005G037082P00LogP6) / ((1 : Rat) - (q11EdgeS005G037082P00LogY ^ 2))) = N3.frac (107527935499975326226143594709861249398749084028769924006603935048941903655288835279099374257359288640438916469500681774838614229900515561699644313) (367925346086075582127642775685311711568184197456621637560354391259059179913188100231920747539363624566806785433408683782487770600817419783307090911475793920) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (367925346086075582127642775685311711568184197456621637560354391259059179913188100231920747539363624566806785433408683782487770600817419783307090911475793920 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (183962673043037791063821387842655855784092098728310818780177195629529589956594050115960373769681812283403392716704341891243885300408709891653545455737896960 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (107527935499975326226143594709861249398749084028769924006603935048941903655288835279099374257359288640438916469500681774838614229900515561699644313 : Int) * (183962673043037791063821387842655855784092098728310818780177195629529589956594050115960373769681812283403392716704341891243885300408709891653545455737896960 : Int) = (107527935499975326226143594709861249398749084028769924006603935048941903655288835279099374257359288640438916469500681774838614229900515561699644313 : Int) * 1 * 367925346086075582127642775685311711568184197456621637560354391259059179913188100231920747539363624566806785433408683782487770600817419783307090911475793920 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G037082P00LogY) * q11EdgeS005G037082P00LogP6) / ((1 : Rat) - (q11EdgeS005G037082P00LogY ^ 2)))) = N3.frac (107527935499975326226143594709861249398749084028769924006603935048941903655288835279099374257359288640438916469500681774838614229900515561699644313) (183962673043037791063821387842655855784092098728310818780177195629529589956594050115960373769681812283403392716704341891243885300408709891653545455737896960) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (-2 : Rat) = N3.frac (-2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-2 : Int)
  have hBridge61 : (q11EdgeS005G037082P00LogK : Rat) = (-2 : Rat) := by simp only [q11EdgeS005G037082P00LogK, Int.cast_ofNat, Int.cast_neg]
  have hBridge62 : (q11EdgeS005G037082P00LogK : Rat) = N3.frac (-2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (-2 : Int) * 1 < (0 : Int) * 1 := by decide +kernel
  have hBridge66 : (q11EdgeS005G037082P00LogK : Rat) < (0 : Rat) := by simpa only [hBridge62, hBridge1] using N3.lt hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((757355799311 : Int) * 549755813888 - (378677899655 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge71 : (q11EdgeS005G037082P00LogUp - q11EdgeS005G037082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (757355799310 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (378677899655 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 549755813888 * (757355799310 : Int) = (1 : Int) * 1099511627776 * (378677899655 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G037082P00LogUp - q11EdgeS005G037082P00LogDown) / q11EdgeS005G037082P00LogDown) = N3.frac (1) (757355799310) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (24300914348311256835848179978081894033688284417900072992637364998311876452947535006362864779029937554298024647152118482844945551206385 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (183962673043037791063821387842655855784092098728310818780177195629529589956594050115960373769681812283403392716704341891243885300408709891653545455737896960 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (183962673043037791063821387842655855784092098728310818780177195629529589956594050115960373769681812283403392716704341891243885300408709891653545455737896960 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-9059094849520218365539012696771212564625949505699060949821894189016043303041507370557290066859705604410092330843303826246452891493224 : Int) * 183962673043037791063821387842655855784092098728310818780177195629529589956594050115960373769681812283403392716704341891243885300408709891653545455737896960 - (107527935499975326226143594709861249398749084028769924006603935048941903655288835279099374257359288640438916469500681774838614229900515561699644313 : Int) * 24300914348311256835848179978081894033688284417900072992637364998311876452947535006362864779029937554298024647152118482844945551206385) * (183962673043037791063821387842655855784092098728310818780177195629529589956594050115960373769681812283403392716704341891243885300408709891653545455737896960 : Int) = (-68579119394204820904008171005094714312845929572021895214218485112890655637892787866759412042957325502344800567880537504877859821430436935839920791541355417 : Int) * 24300914348311256835848179978081894033688284417900072992637364998311876452947535006362864779029937554298024647152118482844945551206385 * 183962673043037791063821387842655855784092098728310818780177195629529589956594050115960373769681812283403392716704341891243885300408709891653545455737896960 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G037082P00LogY * q11EdgeS005G037082P00LogH0)) - ((2 : Rat) * (((-q11EdgeS005G037082P00LogY) * q11EdgeS005G037082P00LogP6) / ((1 : Rat) - (q11EdgeS005G037082P00LogY ^ 2))))) = N3.frac (-68579119394204820904008171005094714312845929572021895214218485112890655637892787866759412042957325502344800567880537504877859821430436935839920791541355417) (183962673043037791063821387842655855784092098728310818780177195629529589956594050115960373769681812283403392716704341891243885300408709891653545455737896960) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (-2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G037082P00LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (183962673043037791063821387842655855784092098728310818780177195629529589956594050115960373769681812283403392716704341891243885300408709891653545455737896960 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (17544047645858553987867487701669297769936761734801370504396171153023680682811169635387456299751454571094836494131502331852329759636755932965616746496000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-68579119394204820904008171005094714312845929572021895214218485112890655637892787866759412042957325502344800567880537504877859821430436935839920791541355417 : Int) * 250000000000000000000 + (-346573590279972654709 : Int) * 183962673043037791063821387842655855784092098728310818780177195629529589956594050115960373769681812283403392716704341891243885300408709891653545455737896960) * (17544047645858553987867487701669297769936761734801370504396171153023680682811169635387456299751454571094836494131502331852329759636755932965616746496000000000000000000000 : Int) = (-30861428803473493545487831889585351887644807538172571760695097226277414885627812523282629522948991909674498785856958020968718726435391471137157041084548486962214915614281 : Int) * 183962673043037791063821387842655855784092098728310818780177195629529589956594050115960373769681812283403392716704341891243885300408709891653545455737896960 * 250000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G037082P00LogY * q11EdgeS005G037082P00LogH0)) - ((2 : Rat) * (((-q11EdgeS005G037082P00LogY) * q11EdgeS005G037082P00LogP6) / ((1 : Rat) - (q11EdgeS005G037082P00LogY ^ 2))))) + ((q11EdgeS005G037082P00LogK : Rat) * L2.hi)) = N3.frac (-30861428803473493545487831889585351887644807538172571760695097226277414885627812523282629522948991909674498785856958020968718726435391471137157041084548486962214915614281) (17544047645858553987867487701669297769936761734801370504396171153023680682811169635387456299751454571094836494131502331852329759636755932965616746496000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (24300914348311256835848179978081894033688284417900072992637364998311876452947535006362864779029937554298024647152118482844945551206385 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (183962673043037791063821387842655855784092098728310818780177195629529589956594050115960373769681812283403392716704341891243885300408709891653545455737896960 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (16723879367548890096711035258423259616735645338937347161834290511775417268781277283269124888152892025763944792427667444658535027309882717423049586885263360 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-9059094849520218365539012696771212564625949505699060949821894189016043303041507370557290066859705604410092330843303826246452891493224 : Int) * 183962673043037791063821387842655855784092098728310818780177195629529589956594050115960373769681812283403392716704341891243885300408709891653545455737896960 + (107527935499975326226143594709861249398749084028769924006603935048941903655288835279099374257359288640438916469500681774838614229900515561699644313 : Int) * 24300914348311256835848179978081894033688284417900072992637364998311876452947535006362864779029937554298024647152118482844945551206385) * (16723879367548890096711035258423259616735645338937347161834290511775417268781277283269124888152892025763944792427667444658535027309882717423049586885263360 : Int) = (-6234465379922631809459774413891593172102130070411247923334421554516616867273543686925612862250779726147838480636609505988772388341200770548989969831096981 : Int) * 24300914348311256835848179978081894033688284417900072992637364998311876452947535006362864779029937554298024647152118482844945551206385 * 183962673043037791063821387842655855784092098728310818780177195629529589956594050115960373769681812283403392716704341891243885300408709891653545455737896960 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G037082P00LogY * q11EdgeS005G037082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G037082P00LogY) * q11EdgeS005G037082P00LogP6) / ((1 : Rat) - (q11EdgeS005G037082P00LogY ^ 2))))) = N3.frac (-6234465379922631809459774413891593172102130070411247923334421554516616867273543686925612862250779726147838480636609505988772388341200770548989969831096981) (16723879367548890096711035258423259616735645338937347161834290511775417268781277283269124888152892025763944792427667444658535027309882717423049586885263360) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (16723879367548890096711035258423259616735645338937347161834290511775417268781277283269124888152892025763944792427667444658535027309882717423049586885263360 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (757355799310 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (36792534608607558212764277568531171156818419745662163756035439125905917991318810023192074753936362456680678543340868378248777060081741978330709091147579392 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-6234465379922631809459774413891593172102130070411247923334421554516616867273543686925612862250779726147838480636609505988772388341200770548989969831096981 : Int) * 757355799310 + (1 : Int) * 16723879367548890096711035258423259616735645338937347161834290511775417268781277283269124888152892025763944792427667444658535027309882717423049586885263360) * (36792534608607558212764277568531171156818419745662163756035439125905917991318810023192074753936362456680678543340868378248777060081741978330709091147579392 : Int) = (-13715823835781209730099582139215527088447762817975265889187898027413204517360753677107451298246310350306135957054064815966550901921987764999739711934095995 : Int) * 16723879367548890096711035258423259616735645338937347161834290511775417268781277283269124888152892025763944792427667444658535027309882717423049586885263360 * 757355799310 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G037082P00LogY * q11EdgeS005G037082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G037082P00LogY) * q11EdgeS005G037082P00LogP6) / ((1 : Rat) - (q11EdgeS005G037082P00LogY ^ 2))))) + ((q11EdgeS005G037082P00LogUp - q11EdgeS005G037082P00LogDown) / q11EdgeS005G037082P00LogDown)) = N3.frac (-13715823835781209730099582139215527088447762817975265889187898027413204517360753677107451298246310350306135957054064815966550901921987764999739711934095995) (36792534608607558212764277568531171156818419745662163756035439125905917991318810023192074753936362456680678543340868378248777060081741978330709091147579392) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (-2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G037082P00LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (36792534608607558212764277568531171156818419745662163756035439125905917991318810023192074753936362456680678543340868378248777060081741978330709091147579392 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (17544047645858553987867487701669297769936761734801370504396171153023680682811169635387456299751454571094836494131502331852329759636755932965616746496000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-13715823835781209730099582139215527088447762817975265889187898027413204517360753677107451298246310350306135957054064815966550901921987764999739711934095995 : Int) * 500000000000000000000 + (-693147180559945309417 : Int) * 36792534608607558212764277568531171156818419745662163756035439125905917991318810023192074753936362456680678543340868378248777060081741978330709091147579392) * (17544047645858553987867487701669297769936761734801370504396171153023680682811169635387456299751454571094836494131502331852329759636755932965616746496000000000000000000000 : Int) = (-30861428782941002600255613561576399322190824397434000834043411590397778627631313092389569341174951510977023206580913456758598325314833038117165166154005268179474600090039 : Int) * 36792534608607558212764277568531171156818419745662163756035439125905917991318810023192074753936362456680678543340868378248777060081741978330709091147579392 * 500000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G037082P00LogY * q11EdgeS005G037082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G037082P00LogY) * q11EdgeS005G037082P00LogP6) / ((1 : Rat) - (q11EdgeS005G037082P00LogY ^ 2))))) + ((q11EdgeS005G037082P00LogUp - q11EdgeS005G037082P00LogDown) / q11EdgeS005G037082P00LogDown)) + ((q11EdgeS005G037082P00LogK : Rat) * L2.lo)) = N3.frac (-30861428782941002600255613561576399322190824397434000834043411590397778627631313092389569341174951510977023206580913456758598325314833038117165166154005268179474600090039) (17544047645858553987867487701669297769936761734801370504396171153023680682811169635387456299751454571094836494131502331852329759636755932965616746496000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (17544047645858553987867487701669297769936761734801370504396171153023680682811169635387456299751454571094836494131502331852329759636755932965616746496000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (-1934131763899 : Int) * 17544047645858553987867487701669297769936761734801370504396171153023680682811169635387456299751454571094836494131502331852329759636755932965616746496000000000000000000000 ≤ (-30861428803473493545487831889585351887644807538172571760695097226277414885627812523282629522948991909674498785856958020968718726435391471137157041084548486962214915614281 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (-30861428803473493545487831889585351887644807538172571760695097226277414885627812523282629522948991909674498785856958020968718726435391471137157041084548486962214915614281 : Int) * 1099511627776 < ((-1934131763899 : Int)+1) * 17544047645858553987867487701669297769936761734801370504396171153023680682811169635387456299751454571094836494131502331852329759636755932965616746496000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G037082P00LogY * q11EdgeS005G037082P00LogH0)) - ((2 : Rat) * (((-q11EdgeS005G037082P00LogY) * q11EdgeS005G037082P00LogP6) / ((1 : Rat) - (q11EdgeS005G037082P00LogY ^ 2))))) + ((q11EdgeS005G037082P00LogK : Rat) * L2.hi))) = N3.frac (-1934131763899) 1099511627776 := root129_rdn_cert (-1934131763899 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (17544047645858553987867487701669297769936761734801370504396171153023680682811169635387456299751454571094836494131502331852329759636755932965616746496000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((-1934131762611 : Int)-1) * 17544047645858553987867487701669297769936761734801370504396171153023680682811169635387456299751454571094836494131502331852329759636755932965616746496000000000000000000000 < (-30861428782941002600255613561576399322190824397434000834043411590397778627631313092389569341174951510977023206580913456758598325314833038117165166154005268179474600090039 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (-30861428782941002600255613561576399322190824397434000834043411590397778627631313092389569341174951510977023206580913456758598325314833038117165166154005268179474600090039 : Int) * 1099511627776 ≤ (-1934131762611 : Int) * 17544047645858553987867487701669297769936761734801370504396171153023680682811169635387456299751454571094836494131502331852329759636755932965616746496000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G037082P00LogY * q11EdgeS005G037082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G037082P00LogY) * q11EdgeS005G037082P00LogP6) / ((1 : Rat) - (q11EdgeS005G037082P00LogY ^ 2))))) + ((q11EdgeS005G037082P00LogUp - q11EdgeS005G037082P00LogDown) / q11EdgeS005G037082P00LogDown)) + ((q11EdgeS005G037082P00LogK : Rat) * L2.lo))) = N3.frac (-1934131762611) 1099511627776 := root129_rup_cert (-1934131762611 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G037082P00LogPositive.lo = N3.frac (-1934131763899) (1099511627776) := by simp only [q11EdgeS005G037082P00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G037082P00LogPositive.hi = N3.frac (-1934131762611) (1099511627776) := by simp only [q11EdgeS005G037082P00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (-1934131763899 : Int) * 1099511627776 = (-1934131763899 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G037082P00LogY * q11EdgeS005G037082P00LogH0)) - ((2 : Rat) * (((-q11EdgeS005G037082P00LogY) * q11EdgeS005G037082P00LogP6) / ((1 : Rat) - (q11EdgeS005G037082P00LogY ^ 2))))) + ((q11EdgeS005G037082P00LogK : Rat) * L2.hi))) = q11EdgeS005G037082P00LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (-1934131762611 : Int) * 1099511627776 = (-1934131762611 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G037082P00LogY * q11EdgeS005G037082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G037082P00LogY) * q11EdgeS005G037082P00LogP6) / ((1 : Rat) - (q11EdgeS005G037082P00LogY ^ 2))))) + ((q11EdgeS005G037082P00LogUp - q11EdgeS005G037082P00LogDown) / q11EdgeS005G037082P00LogDown)) + ((q11EdgeS005G037082P00LogK : Rat) * L2.lo))) = q11EdgeS005G037082P00LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge66), abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G037082P00LogValue : QI := ⟨((-1934131763899 : Rat) / 1099511627776), ((-1934131762611 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G037082P00LogValue_exact : logI q11EdgeS005G037082P00LogArgument = q11EdgeS005G037082P00LogValue := by
  refine q11LogI082_exact q11EdgeS005G037082P00LogArgument q11EdgeS005G037082P00LogK q11EdgeS005G037082P00LogPositive q11EdgeS005G037082P00LogValue q11EdgeS005G037082P00LogK_exact q11EdgeS005G037082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G037082P00LogArgument = N3.frac (118935290298537779483002863111385271343201) (690670011401458990954349657763480025000000) := by simp only [q11EdgeS005G037082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (690670011401458990954349657763480025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 690670011401458990954349657763480025000000 < (118935290298537779483002863111385271343201 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G037082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G037082P00LogPositive.lo = N3.frac (-1934131763899) (1099511627776) := by simp only [q11EdgeS005G037082P00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G037082P00LogPositive.hi = N3.frac (-1934131762611) (1099511627776) := by simp only [q11EdgeS005G037082P00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G037082P00LogValue.lo = N3.frac (-1934131763899) (1099511627776) := by simp only [q11EdgeS005G037082P00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G037082P00LogValue.hi = N3.frac (-1934131762611) (1099511627776) := by simp only [q11EdgeS005G037082P00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (-1934131763899 : Int) * 1099511627776 = (-1934131763899 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G037082P00LogPositive.lo = q11EdgeS005G037082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (-1934131762611 : Int) * 1099511627776 = (-1934131762611 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G037082P00LogPositive.hi = q11EdgeS005G037082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G037082P00AtanMagnitude : Rat := ((36067008142217821289 : Rat) / 12942482023750000000)
def q11EdgeS005G037082P00AtanReduced : Rat := ((12942482023750000000 : Rat) / 36067008142217821289)
def q11EdgeS005G037082P00AtanRatio : Rat := ((15702919952782178711 : Rat) / 157210514592621285156)
def q11EdgeS005G037082P00AtanDown : Rat := ((109824353179 : Rat) / 1099511627776)
def q11EdgeS005G037082P00AtanUp : Rat := ((27456088295 : Rat) / 274877906944)
def q11EdgeS005G037082P00AtanIndex : Nat := 1
theorem q11EdgeS005G037082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G037082P00AtanArgument = q11EdgeS005G037082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS005G037082P00AtanArgument = N3.frac (-36067008142217821289) (12942482023750000000) := by simp only [q11EdgeS005G037082P00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (12942482023750000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-36067008142217821289 : Int) * 1 < (0 : Int) * 12942482023750000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G037082P00AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G037082P00AtanArgument) = N3.frac (36067008142217821289) (12942482023750000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-36067008142217821289) (12942482023750000000))
  have hBridge8 : q11EdgeS005G037082P00AtanMagnitude = N3.frac (36067008142217821289) (12942482023750000000) := by simp only [q11EdgeS005G037082P00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (12942482023750000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (12942482023750000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (36067008142217821289 : Int) * 12942482023750000000 = (36067008142217821289 : Int) * 12942482023750000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G037082P00AtanArgument) = q11EdgeS005G037082P00AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G037082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS005G037082P00AtanMagnitude = q11EdgeS005G037082P00AtanReduced := by
  have hBridge1 : q11EdgeS005G037082P00AtanMagnitude = N3.frac (36067008142217821289) (12942482023750000000) := by simp only [q11EdgeS005G037082P00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (12942482023750000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 12942482023750000000 < (36067008142217821289 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G037082P00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (12942482023750000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (36067008142217821289 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (36067008142217821289 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 12942482023750000000 * (36067008142217821289 : Int) = (12942482023750000000 : Int) * 1 * (36067008142217821289 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G037082P00AtanMagnitude) = N3.frac (12942482023750000000) (36067008142217821289) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G037082P00AtanReduced = N3.frac (12942482023750000000) (36067008142217821289) := by simp only [q11EdgeS005G037082P00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (36067008142217821289 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (36067008142217821289 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (12942482023750000000 : Int) * 36067008142217821289 = (12942482023750000000 : Int) * 36067008142217821289 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G037082P00AtanMagnitude) = q11EdgeS005G037082P00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G037082P00AtanIndex_exact : atIdx q11EdgeS005G037082P00AtanReduced = q11EdgeS005G037082P00AtanIndex := by
  have hBridge1 : q11EdgeS005G037082P00AtanReduced = N3.frac (12942482023750000000) (36067008142217821289) := by simp only [q11EdgeS005G037082P00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (36067008142217821289 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 36067008142217821289 ≤ (12942482023750000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G037082P00AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (36067008142217821289 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (12942482023750000000 : Int) * 8 < (3 : Int) * 36067008142217821289 := by decide +kernel
  have hBridge25 : q11EdgeS005G037082P00AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G037082P00AtanIndex]
theorem q11EdgeS005G037082P00AtanRatio_exact : (q11EdgeS005G037082P00AtanReduced - (q11EdgeS005G037082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS005G037082P00AtanReduced * ((q11EdgeS005G037082P00AtanIndex : Rat) / 4)) = q11EdgeS005G037082P00AtanRatio := by
  have hBridge1 : q11EdgeS005G037082P00AtanReduced = N3.frac (12942482023750000000) (36067008142217821289) := by simp only [q11EdgeS005G037082P00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G037082P00AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G037082P00AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G037082P00AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G037082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (36067008142217821289 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (144268032568871285156 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((12942482023750000000 : Int) * 4 - (1 : Int) * 36067008142217821289) * (144268032568871285156 : Int) = (15702919952782178711 : Int) * 36067008142217821289 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G037082P00AtanReduced - ((q11EdgeS005G037082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (15702919952782178711) (144268032568871285156) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (36067008142217821289 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (36067008142217821289 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (12942482023750000000 : Int) * (1 : Int) * (36067008142217821289 : Int) = (3235620505937500000 : Int) * 36067008142217821289 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G037082P00AtanReduced * ((q11EdgeS005G037082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (3235620505937500000) (36067008142217821289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (36067008142217821289 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (36067008142217821289 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 36067008142217821289 + (3235620505937500000 : Int) * 1) * (36067008142217821289 : Int) = (39302628648155321289 : Int) * 1 * 36067008142217821289 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G037082P00AtanReduced * ((q11EdgeS005G037082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (39302628648155321289) (36067008142217821289) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (144268032568871285156 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (36067008142217821289 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (157210514592621285156 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (39302628648155321289 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (15702919952782178711 : Int) * 36067008142217821289 * (157210514592621285156 : Int) = (15702919952782178711 : Int) * 144268032568871285156 * (39302628648155321289 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G037082P00AtanReduced - ((q11EdgeS005G037082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G037082P00AtanReduced * ((q11EdgeS005G037082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (15702919952782178711) (157210514592621285156) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G037082P00AtanRatio = N3.frac (15702919952782178711) (157210514592621285156) := by simp only [q11EdgeS005G037082P00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (157210514592621285156 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (157210514592621285156 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (15702919952782178711 : Int) * 157210514592621285156 = (15702919952782178711 : Int) * 157210514592621285156 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G037082P00AtanReduced - ((q11EdgeS005G037082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G037082P00AtanReduced * ((q11EdgeS005G037082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G037082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G037082P00AtanDown_exact : rdn q11EdgeS005G037082P00AtanRatio = q11EdgeS005G037082P00AtanDown := by
  have hBridge1 : q11EdgeS005G037082P00AtanRatio = N3.frac (15702919952782178711) (157210514592621285156) := by simp only [q11EdgeS005G037082P00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (157210514592621285156 : Nat) := by decide +kernel
  have hInt3 : (109824353179 : Int) * 157210514592621285156 ≤ (15702919952782178711 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (15702919952782178711 : Int) * 1099511627776 < ((109824353179 : Int)+1) * 157210514592621285156 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G037082P00AtanRatio) = N3.frac (109824353179) 1099511627776 := root129_rdn_cert (109824353179 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G037082P00AtanDown = N3.frac (109824353179) (1099511627776) := by simp only [q11EdgeS005G037082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (109824353179 : Int) * 1099511627776 = (109824353179 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G037082P00AtanRatio) = q11EdgeS005G037082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G037082P00AtanUp_exact : rup q11EdgeS005G037082P00AtanRatio = q11EdgeS005G037082P00AtanUp := by
  have hBridge1 : q11EdgeS005G037082P00AtanRatio = N3.frac (15702919952782178711) (157210514592621285156) := by simp only [q11EdgeS005G037082P00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (157210514592621285156 : Nat) := by decide +kernel
  have hInt3 : ((109824353180 : Int)-1) * 157210514592621285156 < (15702919952782178711 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (15702919952782178711 : Int) * 1099511627776 ≤ (109824353180 : Int) * 157210514592621285156 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G037082P00AtanRatio) = N3.frac (109824353180) 1099511627776 := root129_rup_cert (109824353180 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G037082P00AtanUp = N3.frac (27456088295) (274877906944) := by simp only [q11EdgeS005G037082P00AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (109824353180 : Int) * 274877906944 = (27456088295 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G037082P00AtanRatio) = q11EdgeS005G037082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G037082P00AtanH0 : Rat := ((8917916463874413010308683162070302510196569875125417943065155670968094502197324917195108314443421487187857089512299420780893 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS005G037082P00AtanH1 : Rat := ((2452401195036318893939828013685628582992260140735583034212484513354390748964988465617804153518594267 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS005G037082P00AtanH2 : Rat := ((1215766442653129157009311993595605777115553958629054801643758131130295541293 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS005G037082P00AtanH3 : Rat := ((143575065201592878686341856971455972609086443746895 : Rat) / (693 * 2 ^ 160))
def q11EdgeS005G037082P00AtanH4 : Rat := ((13189631518800249375113567 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G037082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G037082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G037082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G037082P00AtanP1 : Rat := ((12061388551185727406041 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G037082P00AtanP2 : Rat := ((145477093782674140418694185942536718483293681 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G037082P00AtanP3 : Rat := ((1754655753410118242676443757385910985031063960191344626166136526921 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G037082P00AtanP4 : Rat := ((21163584815452967041349676133985237687872720011050150532468313453145574073330698094529761 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G037082P00AtanP5 : Rat := ((255262219595152522261818102571034429587522260046064311810159286968807216871072147298798307928439024922205686201 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G037082P00AtanP6 : Rat := ((3078816812975229677013141285932264315700851337326637394015450687135459545294666338593976249554616657186284273564876698669372157740241 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G037082P00AtanH6_exact : hsum (-q11EdgeS005G037082P00AtanDown ^ 2) 6 0 = q11EdgeS005G037082P00AtanH6 := by
  have hBridge1 : q11EdgeS005G037082P00AtanDown = N3.frac (109824353179) (1099511627776) := by simp only [q11EdgeS005G037082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (109824353179 : Int) * (109824353179 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12061388551185727406041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G037082P00AtanDown * q11EdgeS005G037082P00AtanDown) = N3.frac (12061388551185727406041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082P00AtanDown ^ 2) = (q11EdgeS005G037082P00AtanDown * q11EdgeS005G037082P00AtanDown) := pow_two q11EdgeS005G037082P00AtanDown
  have hBridge8 : (q11EdgeS005G037082P00AtanDown ^ 2) = N3.frac (12061388551185727406041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G037082P00AtanDown ^ 2)) = N3.frac (-12061388551185727406041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12061388551185727406041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G037082P00AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G037082P00AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G037082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G037082P00AtanH5_exact : hsum (-q11EdgeS005G037082P00AtanDown ^ 2) 5 1 = q11EdgeS005G037082P00AtanH5 := by
  have hBridge1 : q11EdgeS005G037082P00AtanDown = N3.frac (109824353179) (1099511627776) := by simp only [q11EdgeS005G037082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (109824353179 : Int) * (109824353179 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12061388551185727406041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G037082P00AtanDown * q11EdgeS005G037082P00AtanDown) = N3.frac (12061388551185727406041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082P00AtanDown ^ 2) = (q11EdgeS005G037082P00AtanDown * q11EdgeS005G037082P00AtanDown) := pow_two q11EdgeS005G037082P00AtanDown
  have hBridge8 : (q11EdgeS005G037082P00AtanDown ^ 2) = N3.frac (12061388551185727406041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G037082P00AtanDown ^ 2)) = N3.frac (-12061388551185727406041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12061388551185727406041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G037082P00AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G037082P00AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G037082P00AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G037082P00AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-12061388551185727406041 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G037082P00AtanDown ^ 2)) * q11EdgeS005G037082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G037082P00AtanDown ^ 2)) * q11EdgeS005G037082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G037082P00AtanDown ^ 2)) * q11EdgeS005G037082P00AtanH6)) = q11EdgeS005G037082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G037082P00AtanDown ^ 2) 5 0 q11EdgeS005G037082P00AtanH6 q11EdgeS005G037082P00AtanH5 q11EdgeS005G037082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_336920c9b7b16b0e : q11EdgeS005G037082P00AtanH4 = N3.frac (13189631518800249375113567) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G037082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082P00AtanH4_exact : hsum (-q11EdgeS005G037082P00AtanDown ^ 2) 4 2 = q11EdgeS005G037082P00AtanH4 := by
  have hBridge1 : q11EdgeS005G037082P00AtanDown = N3.frac (109824353179) (1099511627776) := by simp only [q11EdgeS005G037082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (109824353179 : Int) * (109824353179 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12061388551185727406041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G037082P00AtanDown * q11EdgeS005G037082P00AtanDown) = N3.frac (12061388551185727406041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082P00AtanDown ^ 2) = (q11EdgeS005G037082P00AtanDown * q11EdgeS005G037082P00AtanDown) := pow_two q11EdgeS005G037082P00AtanDown
  have hBridge8 : (q11EdgeS005G037082P00AtanDown ^ 2) = N3.frac (12061388551185727406041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G037082P00AtanDown ^ 2)) = N3.frac (-12061388551185727406041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12061388551185727406041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G037082P00AtanH4 = N3.frac (13189631518800249375113567) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_336920c9b7b16b0e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G037082P00AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G037082P00AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-12061388551185727406041 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-12061388551185727406041 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G037082P00AtanDown ^ 2)) * q11EdgeS005G037082P00AtanH5) = N3.frac (-12061388551185727406041) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-12061388551185727406041 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13189631518800249375113567 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G037082P00AtanDown ^ 2)) * q11EdgeS005G037082P00AtanH5)) = N3.frac (13189631518800249375113567) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13189631518800249375113567 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13189631518800249375113567 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G037082P00AtanDown ^ 2)) * q11EdgeS005G037082P00AtanH5)) = q11EdgeS005G037082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G037082P00AtanDown ^ 2) 4 1 q11EdgeS005G037082P00AtanH5 q11EdgeS005G037082P00AtanH4 q11EdgeS005G037082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_3ecc7f87f423622f : q11EdgeS005G037082P00AtanH3 = N3.frac (143575065201592878686341856971455972609086443746895) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G037082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082P00AtanH3_exact : hsum (-q11EdgeS005G037082P00AtanDown ^ 2) 3 3 = q11EdgeS005G037082P00AtanH3 := by
  have hBridge1 : q11EdgeS005G037082P00AtanDown = N3.frac (109824353179) (1099511627776) := by simp only [q11EdgeS005G037082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (109824353179 : Int) * (109824353179 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12061388551185727406041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G037082P00AtanDown * q11EdgeS005G037082P00AtanDown) = N3.frac (12061388551185727406041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082P00AtanDown ^ 2) = (q11EdgeS005G037082P00AtanDown * q11EdgeS005G037082P00AtanDown) := pow_two q11EdgeS005G037082P00AtanDown
  have hBridge8 : (q11EdgeS005G037082P00AtanDown ^ 2) = N3.frac (12061388551185727406041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G037082P00AtanDown ^ 2)) = N3.frac (-12061388551185727406041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12061388551185727406041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G037082P00AtanH3 = N3.frac (143575065201592878686341856971455972609086443746895) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3ecc7f87f423622f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G037082P00AtanH4 = N3.frac (13189631518800249375113567) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_336920c9b7b16b0e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-12061388551185727406041 : Int) * (13189631518800249375113567 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-159085270595215745117563066779435190978696858247 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G037082P00AtanDown ^ 2)) * q11EdgeS005G037082P00AtanH4) = N3.frac (-159085270595215745117563066779435190978696858247) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-159085270595215745117563066779435190978696858247 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143575065201592878686341856971455972609086443746895 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G037082P00AtanDown ^ 2)) * q11EdgeS005G037082P00AtanH4)) = N3.frac (143575065201592878686341856971455972609086443746895) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143575065201592878686341856971455972609086443746895 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143575065201592878686341856971455972609086443746895 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G037082P00AtanDown ^ 2)) * q11EdgeS005G037082P00AtanH4)) = q11EdgeS005G037082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G037082P00AtanDown ^ 2) 3 2 q11EdgeS005G037082P00AtanH4 q11EdgeS005G037082P00AtanH3 q11EdgeS005G037082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_c4cce2932cbc4f76 : q11EdgeS005G037082P00AtanH2 = N3.frac (1215766442653129157009311993595605777115553958629054801643758131130295541293) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G037082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082P00AtanH2_exact : hsum (-q11EdgeS005G037082P00AtanDown ^ 2) 2 4 = q11EdgeS005G037082P00AtanH2 := by
  have hBridge1 : q11EdgeS005G037082P00AtanDown = N3.frac (109824353179) (1099511627776) := by simp only [q11EdgeS005G037082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (109824353179 : Int) * (109824353179 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12061388551185727406041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G037082P00AtanDown * q11EdgeS005G037082P00AtanDown) = N3.frac (12061388551185727406041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082P00AtanDown ^ 2) = (q11EdgeS005G037082P00AtanDown * q11EdgeS005G037082P00AtanDown) := pow_two q11EdgeS005G037082P00AtanDown
  have hBridge8 : (q11EdgeS005G037082P00AtanDown ^ 2) = N3.frac (12061388551185727406041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G037082P00AtanDown ^ 2)) = N3.frac (-12061388551185727406041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12061388551185727406041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G037082P00AtanH2 = N3.frac (1215766442653129157009311993595605777115553958629054801643758131130295541293) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c4cce2932cbc4f76
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G037082P00AtanH3 = N3.frac (143575065201592878686341856971455972609086443746895) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3ecc7f87f423622f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-12061388551185727406041 : Int) * (143575065201592878686341856971455972609086443746895 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1731714647658236678382634883847350870578476381149827266902993273097992695 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G037082P00AtanDown ^ 2)) * q11EdgeS005G037082P00AtanH3) = N3.frac (-1731714647658236678382634883847350870578476381149827266902993273097992695) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1731714647658236678382634883847350870578476381149827266902993273097992695 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1215766442653129157009311993595605777115553958629054801643758131130295541293 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G037082P00AtanDown ^ 2)) * q11EdgeS005G037082P00AtanH3)) = N3.frac (1215766442653129157009311993595605777115553958629054801643758131130295541293) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1215766442653129157009311993595605777115553958629054801643758131130295541293 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1215766442653129157009311993595605777115553958629054801643758131130295541293 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G037082P00AtanDown ^ 2)) * q11EdgeS005G037082P00AtanH3)) = q11EdgeS005G037082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G037082P00AtanDown ^ 2) 2 3 q11EdgeS005G037082P00AtanH3 q11EdgeS005G037082P00AtanH2 q11EdgeS005G037082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_1924d82b7c4d51d5 : q11EdgeS005G037082P00AtanH1 = N3.frac (2452401195036318893939828013685628582992260140735583034212484513354390748964988465617804153518594267) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G037082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082P00AtanH1_exact : hsum (-q11EdgeS005G037082P00AtanDown ^ 2) 1 5 = q11EdgeS005G037082P00AtanH1 := by
  have hBridge1 : q11EdgeS005G037082P00AtanDown = N3.frac (109824353179) (1099511627776) := by simp only [q11EdgeS005G037082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (109824353179 : Int) * (109824353179 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12061388551185727406041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G037082P00AtanDown * q11EdgeS005G037082P00AtanDown) = N3.frac (12061388551185727406041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082P00AtanDown ^ 2) = (q11EdgeS005G037082P00AtanDown * q11EdgeS005G037082P00AtanDown) := pow_two q11EdgeS005G037082P00AtanDown
  have hBridge8 : (q11EdgeS005G037082P00AtanDown ^ 2) = N3.frac (12061388551185727406041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G037082P00AtanDown ^ 2)) = N3.frac (-12061388551185727406041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12061388551185727406041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G037082P00AtanH1 = N3.frac (2452401195036318893939828013685628582992260140735583034212484513354390748964988465617804153518594267) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1924d82b7c4d51d5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G037082P00AtanH2 = N3.frac (1215766442653129157009311993595605777115553958629054801643758131130295541293) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c4cce2932cbc4f76
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-12061388551185727406041 : Int) * (1215766442653129157009311993595605777115553958629054801643758131130295541293 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-14663831452332251226422056940204109373863582586350915076348543680273034311651369658717056893151013 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G037082P00AtanDown ^ 2)) * q11EdgeS005G037082P00AtanH2) = N3.frac (-14663831452332251226422056940204109373863582586350915076348543680273034311651369658717056893151013) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-14663831452332251226422056940204109373863582586350915076348543680273034311651369658717056893151013 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2452401195036318893939828013685628582992260140735583034212484513354390748964988465617804153518594267 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G037082P00AtanDown ^ 2)) * q11EdgeS005G037082P00AtanH2)) = N3.frac (2452401195036318893939828013685628582992260140735583034212484513354390748964988465617804153518594267) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2452401195036318893939828013685628582992260140735583034212484513354390748964988465617804153518594267 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2452401195036318893939828013685628582992260140735583034212484513354390748964988465617804153518594267 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G037082P00AtanDown ^ 2)) * q11EdgeS005G037082P00AtanH2)) = q11EdgeS005G037082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G037082P00AtanDown ^ 2) 1 4 q11EdgeS005G037082P00AtanH2 q11EdgeS005G037082P00AtanH1 q11EdgeS005G037082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_0c664e72f5171c75 : q11EdgeS005G037082P00AtanH0 = N3.frac (8917916463874413010308683162070302510196569875125417943065155670968094502197324917195108314443421487187857089512299420780893) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G037082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082P00AtanH0_exact : hsum (-q11EdgeS005G037082P00AtanDown ^ 2) 0 6 = q11EdgeS005G037082P00AtanH0 := by
  have hBridge1 : q11EdgeS005G037082P00AtanDown = N3.frac (109824353179) (1099511627776) := by simp only [q11EdgeS005G037082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (109824353179 : Int) * (109824353179 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12061388551185727406041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G037082P00AtanDown * q11EdgeS005G037082P00AtanDown) = N3.frac (12061388551185727406041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082P00AtanDown ^ 2) = (q11EdgeS005G037082P00AtanDown * q11EdgeS005G037082P00AtanDown) := pow_two q11EdgeS005G037082P00AtanDown
  have hBridge8 : (q11EdgeS005G037082P00AtanDown ^ 2) = N3.frac (12061388551185727406041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G037082P00AtanDown ^ 2)) = N3.frac (-12061388551185727406041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12061388551185727406041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G037082P00AtanH0 = N3.frac (8917916463874413010308683162070302510196569875125417943065155670968094502197324917195108314443421487187857089512299420780893) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0c664e72f5171c75
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G037082P00AtanH1 = N3.frac (2452401195036318893939828013685628582992260140735583034212484513354390748964988465617804153518594267) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1924d82b7c4d51d5
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-12061388551185727406041 : Int) * (2452401195036318893939828013685628582992260140735583034212484513354390748964988465617804153518594267 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-29579363696725252849076768920133634355860697027841528893078999445249508091029822196612834672256098737547401373270643766947 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G037082P00AtanDown ^ 2)) * q11EdgeS005G037082P00AtanH1) = N3.frac (-29579363696725252849076768920133634355860697027841528893078999445249508091029822196612834672256098737547401373270643766947) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-29579363696725252849076768920133634355860697027841528893078999445249508091029822196612834672256098737547401373270643766947 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8917916463874413010308683162070302510196569875125417943065155670968094502197324917195108314443421487187857089512299420780893 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G037082P00AtanDown ^ 2)) * q11EdgeS005G037082P00AtanH1)) = N3.frac (8917916463874413010308683162070302510196569875125417943065155670968094502197324917195108314443421487187857089512299420780893) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8917916463874413010308683162070302510196569875125417943065155670968094502197324917195108314443421487187857089512299420780893 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8917916463874413010308683162070302510196569875125417943065155670968094502197324917195108314443421487187857089512299420780893 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G037082P00AtanDown ^ 2)) * q11EdgeS005G037082P00AtanH1)) = q11EdgeS005G037082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G037082P00AtanDown ^ 2) 0 5 q11EdgeS005G037082P00AtanH1 q11EdgeS005G037082P00AtanH0 q11EdgeS005G037082P00AtanH1_exact hBridge33
theorem q11EdgeS005G037082P00AtanP0_exact : (q11EdgeS005G037082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G037082P00AtanP0 := by
  have hBridge1 : q11EdgeS005G037082P00AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G037082P00AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G037082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_63968f78058f84ec : q11EdgeS005G037082P00AtanP1 = N3.frac (12061388551185727406041) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G037082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082P00AtanP1_exact : (q11EdgeS005G037082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G037082P00AtanP1 := by
  have hBridge1 : q11EdgeS005G037082P00AtanP1 = N3.frac (12061388551185727406041) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_63968f78058f84ec
  have hBridge2 : q11EdgeS005G037082P00AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G037082P00AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G037082P00AtanDown = N3.frac (109824353179) (1099511627776) := by simp only [q11EdgeS005G037082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (109824353179 : Int) * (109824353179 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12061388551185727406041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G037082P00AtanDown * q11EdgeS005G037082P00AtanDown) = N3.frac (12061388551185727406041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G037082P00AtanDown ^ 2) = (q11EdgeS005G037082P00AtanDown * q11EdgeS005G037082P00AtanDown) := pow_two q11EdgeS005G037082P00AtanDown
  have hBridge10 : (q11EdgeS005G037082P00AtanDown ^ 2) = N3.frac (12061388551185727406041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (12061388551185727406041 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12061388551185727406041 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G037082P00AtanP0 * (q11EdgeS005G037082P00AtanDown ^ 2)) = N3.frac (12061388551185727406041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12061388551185727406041 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (12061388551185727406041 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G037082P00AtanP0 * (q11EdgeS005G037082P00AtanDown ^ 2)) = q11EdgeS005G037082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G037082P00AtanDown ^ 2) 0 q11EdgeS005G037082P00AtanP0 q11EdgeS005G037082P00AtanP1 q11EdgeS005G037082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_67275bb2097babb3 : q11EdgeS005G037082P00AtanP2 = N3.frac (145477093782674140418694185942536718483293681) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G037082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082P00AtanP2_exact : (q11EdgeS005G037082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G037082P00AtanP2 := by
  have hBridge1 : q11EdgeS005G037082P00AtanP2 = N3.frac (145477093782674140418694185942536718483293681) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_67275bb2097babb3
  have hBridge2 : q11EdgeS005G037082P00AtanP1 = N3.frac (12061388551185727406041) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_63968f78058f84ec
  have hBridge3 : q11EdgeS005G037082P00AtanDown = N3.frac (109824353179) (1099511627776) := by simp only [q11EdgeS005G037082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (109824353179 : Int) * (109824353179 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12061388551185727406041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G037082P00AtanDown * q11EdgeS005G037082P00AtanDown) = N3.frac (12061388551185727406041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G037082P00AtanDown ^ 2) = (q11EdgeS005G037082P00AtanDown * q11EdgeS005G037082P00AtanDown) := pow_two q11EdgeS005G037082P00AtanDown
  have hBridge10 : (q11EdgeS005G037082P00AtanDown ^ 2) = N3.frac (12061388551185727406041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12061388551185727406041 : Int) * (12061388551185727406041 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (145477093782674140418694185942536718483293681 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G037082P00AtanP1 * (q11EdgeS005G037082P00AtanDown ^ 2)) = N3.frac (145477093782674140418694185942536718483293681) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (145477093782674140418694185942536718483293681 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (145477093782674140418694185942536718483293681 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G037082P00AtanP1 * (q11EdgeS005G037082P00AtanDown ^ 2)) = q11EdgeS005G037082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G037082P00AtanDown ^ 2) 1 q11EdgeS005G037082P00AtanP1 q11EdgeS005G037082P00AtanP2 q11EdgeS005G037082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_48c87eb6e819286c : q11EdgeS005G037082P00AtanP3 = N3.frac (1754655753410118242676443757385910985031063960191344626166136526921) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G037082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082P00AtanP3_exact : (q11EdgeS005G037082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G037082P00AtanP3 := by
  have hBridge1 : q11EdgeS005G037082P00AtanP3 = N3.frac (1754655753410118242676443757385910985031063960191344626166136526921) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_48c87eb6e819286c
  have hBridge2 : q11EdgeS005G037082P00AtanP2 = N3.frac (145477093782674140418694185942536718483293681) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_67275bb2097babb3
  have hBridge3 : q11EdgeS005G037082P00AtanDown = N3.frac (109824353179) (1099511627776) := by simp only [q11EdgeS005G037082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (109824353179 : Int) * (109824353179 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12061388551185727406041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G037082P00AtanDown * q11EdgeS005G037082P00AtanDown) = N3.frac (12061388551185727406041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G037082P00AtanDown ^ 2) = (q11EdgeS005G037082P00AtanDown * q11EdgeS005G037082P00AtanDown) := pow_two q11EdgeS005G037082P00AtanDown
  have hBridge10 : (q11EdgeS005G037082P00AtanDown ^ 2) = N3.frac (12061388551185727406041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (145477093782674140418694185942536718483293681 : Int) * (12061388551185727406041 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1754655753410118242676443757385910985031063960191344626166136526921 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G037082P00AtanP2 * (q11EdgeS005G037082P00AtanDown ^ 2)) = N3.frac (1754655753410118242676443757385910985031063960191344626166136526921) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1754655753410118242676443757385910985031063960191344626166136526921 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1754655753410118242676443757385910985031063960191344626166136526921 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G037082P00AtanP2 * (q11EdgeS005G037082P00AtanDown ^ 2)) = q11EdgeS005G037082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G037082P00AtanDown ^ 2) 2 q11EdgeS005G037082P00AtanP2 q11EdgeS005G037082P00AtanP3 q11EdgeS005G037082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_62fdf46fe299bdba : q11EdgeS005G037082P00AtanP4 = N3.frac (21163584815452967041349676133985237687872720011050150532468313453145574073330698094529761) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G037082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082P00AtanP4_exact : (q11EdgeS005G037082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G037082P00AtanP4 := by
  have hBridge1 : q11EdgeS005G037082P00AtanP4 = N3.frac (21163584815452967041349676133985237687872720011050150532468313453145574073330698094529761) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_62fdf46fe299bdba
  have hBridge2 : q11EdgeS005G037082P00AtanP3 = N3.frac (1754655753410118242676443757385910985031063960191344626166136526921) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_48c87eb6e819286c
  have hBridge3 : q11EdgeS005G037082P00AtanDown = N3.frac (109824353179) (1099511627776) := by simp only [q11EdgeS005G037082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (109824353179 : Int) * (109824353179 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12061388551185727406041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G037082P00AtanDown * q11EdgeS005G037082P00AtanDown) = N3.frac (12061388551185727406041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G037082P00AtanDown ^ 2) = (q11EdgeS005G037082P00AtanDown * q11EdgeS005G037082P00AtanDown) := pow_two q11EdgeS005G037082P00AtanDown
  have hBridge10 : (q11EdgeS005G037082P00AtanDown ^ 2) = N3.frac (12061388551185727406041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1754655753410118242676443757385910985031063960191344626166136526921 : Int) * (12061388551185727406041 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (21163584815452967041349676133985237687872720011050150532468313453145574073330698094529761 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G037082P00AtanP3 * (q11EdgeS005G037082P00AtanDown ^ 2)) = N3.frac (21163584815452967041349676133985237687872720011050150532468313453145574073330698094529761) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (21163584815452967041349676133985237687872720011050150532468313453145574073330698094529761 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (21163584815452967041349676133985237687872720011050150532468313453145574073330698094529761 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G037082P00AtanP3 * (q11EdgeS005G037082P00AtanDown ^ 2)) = q11EdgeS005G037082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G037082P00AtanDown ^ 2) 3 q11EdgeS005G037082P00AtanP3 q11EdgeS005G037082P00AtanP4 q11EdgeS005G037082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_94101c4a924e73ad : q11EdgeS005G037082P00AtanP5 = N3.frac (255262219595152522261818102571034429587522260046064311810159286968807216871072147298798307928439024922205686201) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G037082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082P00AtanP5_exact : (q11EdgeS005G037082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G037082P00AtanP5 := by
  have hBridge1 : q11EdgeS005G037082P00AtanP5 = N3.frac (255262219595152522261818102571034429587522260046064311810159286968807216871072147298798307928439024922205686201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_94101c4a924e73ad
  have hBridge2 : q11EdgeS005G037082P00AtanP4 = N3.frac (21163584815452967041349676133985237687872720011050150532468313453145574073330698094529761) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_62fdf46fe299bdba
  have hBridge3 : q11EdgeS005G037082P00AtanDown = N3.frac (109824353179) (1099511627776) := by simp only [q11EdgeS005G037082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (109824353179 : Int) * (109824353179 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12061388551185727406041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G037082P00AtanDown * q11EdgeS005G037082P00AtanDown) = N3.frac (12061388551185727406041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G037082P00AtanDown ^ 2) = (q11EdgeS005G037082P00AtanDown * q11EdgeS005G037082P00AtanDown) := pow_two q11EdgeS005G037082P00AtanDown
  have hBridge10 : (q11EdgeS005G037082P00AtanDown ^ 2) = N3.frac (12061388551185727406041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (21163584815452967041349676133985237687872720011050150532468313453145574073330698094529761 : Int) * (12061388551185727406041 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (255262219595152522261818102571034429587522260046064311810159286968807216871072147298798307928439024922205686201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G037082P00AtanP4 * (q11EdgeS005G037082P00AtanDown ^ 2)) = N3.frac (255262219595152522261818102571034429587522260046064311810159286968807216871072147298798307928439024922205686201) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (255262219595152522261818102571034429587522260046064311810159286968807216871072147298798307928439024922205686201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (255262219595152522261818102571034429587522260046064311810159286968807216871072147298798307928439024922205686201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G037082P00AtanP4 * (q11EdgeS005G037082P00AtanDown ^ 2)) = q11EdgeS005G037082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G037082P00AtanDown ^ 2) 4 q11EdgeS005G037082P00AtanP4 q11EdgeS005G037082P00AtanP5 q11EdgeS005G037082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_c53e314db09ca996 : q11EdgeS005G037082P00AtanP6 = N3.frac (3078816812975229677013141285932264315700851337326637394015450687135459545294666338593976249554616657186284273564876698669372157740241) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G037082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082P00AtanP6_exact : (q11EdgeS005G037082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G037082P00AtanP6 := by
  have hBridge1 : q11EdgeS005G037082P00AtanP6 = N3.frac (3078816812975229677013141285932264315700851337326637394015450687135459545294666338593976249554616657186284273564876698669372157740241) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_c53e314db09ca996
  have hBridge2 : q11EdgeS005G037082P00AtanP5 = N3.frac (255262219595152522261818102571034429587522260046064311810159286968807216871072147298798307928439024922205686201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_94101c4a924e73ad
  have hBridge3 : q11EdgeS005G037082P00AtanDown = N3.frac (109824353179) (1099511627776) := by simp only [q11EdgeS005G037082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (109824353179 : Int) * (109824353179 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12061388551185727406041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G037082P00AtanDown * q11EdgeS005G037082P00AtanDown) = N3.frac (12061388551185727406041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G037082P00AtanDown ^ 2) = (q11EdgeS005G037082P00AtanDown * q11EdgeS005G037082P00AtanDown) := pow_two q11EdgeS005G037082P00AtanDown
  have hBridge10 : (q11EdgeS005G037082P00AtanDown ^ 2) = N3.frac (12061388551185727406041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (255262219595152522261818102571034429587522260046064311810159286968807216871072147298798307928439024922205686201 : Int) * (12061388551185727406041 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (3078816812975229677013141285932264315700851337326637394015450687135459545294666338593976249554616657186284273564876698669372157740241 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G037082P00AtanP5 * (q11EdgeS005G037082P00AtanDown ^ 2)) = N3.frac (3078816812975229677013141285932264315700851337326637394015450687135459545294666338593976249554616657186284273564876698669372157740241) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3078816812975229677013141285932264315700851337326637394015450687135459545294666338593976249554616657186284273564876698669372157740241 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (3078816812975229677013141285932264315700851337326637394015450687135459545294666338593976249554616657186284273564876698669372157740241 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G037082P00AtanP5 * (q11EdgeS005G037082P00AtanDown ^ 2)) = q11EdgeS005G037082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G037082P00AtanDown ^ 2) 5 q11EdgeS005G037082P00AtanP5 q11EdgeS005G037082P00AtanP6 q11EdgeS005G037082P00AtanP5_exact hBridge19
def q11EdgeS005G037082P00AtanSeries : QI := ⟨((15392354586555932324064013018949323502859185619396860495812117096846151946334326988613150311903121288476142702737479827717839433339183149612710422332594891686301 : Rat) / (45045 * 2 ^ 520)), ((15392354586698894721933735418271728198027243222597223552880078760516157281368772341568840827973751800874814955322551096997714144197943674799492808080260045307491 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS005G037082P00AtanShifted : QI := ⟨((5080136770234133535745963895782931748422362286724314646792927976561044549370399312699450673216154650321375929995132317033491407701656065173420115988549507059667658014692347149 : Rat) / (4295825958251953125 * 2 ^ 520)), ((5080136770247767492481474455811292879115742387422307392625358184458703901405980802212342758173923846761742002802317155300705898897848785628309846985359694384356321221209879283 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G037082P00AtanPositive : QI := ⟨((18081236208212729437491494172054105577813690426509619165262424142213913252778720850396263189525963504724934823195535939109523316561883309778793924993255249759128598510936132877 : Rat) / (4295825958251953125 * 2 ^ 520)), ((18081236208226363394300729672048807563774442592154411513000653670593577531535439769747100447913256983827659346657130953756168653101339001932988751650620140848860853480085385971 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G037082P00AtanValue : QI := ⟨((-1348290650667 : Rat) / 1099511627776), ((-1348290650665 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_f33eab7f5dedf03e : q11EdgeS005G037082P00AtanSeries.lo = N3.frac (15392354586555932324064013018949323502859185619396860495812117096846151946334326988613150311903121288476142702737479827717839433339183149612710422332594891686301) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G037082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f8c1f7210d643ec0 : q11EdgeS005G037082P00AtanSeries.hi = N3.frac (15392354586698894721933735418271728198027243222597223552880078760516157281368772341568840827973751800874814955322551096997714144197943674799492808080260045307491) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G037082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082P00AtanSeries_exact : atser q11EdgeS005G037082P00AtanRatio = q11EdgeS005G037082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G037082P00AtanRatio q11EdgeS005G037082P00AtanDown q11EdgeS005G037082P00AtanUp q11EdgeS005G037082P00AtanH0 q11EdgeS005G037082P00AtanP6 q11EdgeS005G037082P00AtanSeries
    q11EdgeS005G037082P00AtanDown_exact q11EdgeS005G037082P00AtanUp_exact q11EdgeS005G037082P00AtanH0_exact q11EdgeS005G037082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G037082P00AtanDown = N3.frac (109824353179) (1099511627776) := by simp only [q11EdgeS005G037082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G037082P00AtanUp = N3.frac (27456088295) (274877906944) := by simp only [q11EdgeS005G037082P00AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G037082P00AtanH0 = N3.frac (8917916463874413010308683162070302510196569875125417943065155670968094502197324917195108314443421487187857089512299420780893) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0c664e72f5171c75
  have hBridge7 : q11EdgeS005G037082P00AtanP6 = N3.frac (3078816812975229677013141285932264315700851337326637394015450687135459545294666338593976249554616657186284273564876698669372157740241) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_c53e314db09ca996
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1099511627776 ≤ (109824353179 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G037082P00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (109824353179 : Int) * (8917916463874413010308683162070302510196569875125417943065155670968094502197324917195108314443421487187857089512299420780893 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (979404407349362329145453387401619399707198338680125827099171370217014727449967203255052505576593708222076640518777788452237924807008847 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G037082P00AtanDown * q11EdgeS005G037082P00AtanH0) = N3.frac (979404407349362329145453387401619399707198338680125827099171370217014727449967203255052505576593708222076640518777788452237924807008847) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (109824353179 : Int) * (3078816812975229677013141285932264315700851337326637394015450687135459545294666338593976249554616657186284273564876698669372157740241 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (338129065041634813826933326410451220478709052181535090844821037246822940916908183594707645913024061208782852454682471924252687201853526124576139 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G037082P00AtanDown * q11EdgeS005G037082P00AtanP6) = N3.frac (338129065041634813826933326410451220478709052181535090844821037246822940916908183594707645913024061208782852454682471924252687201853526124576139) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (338129065041634813826933326410451220478709052181535090844821037246822940916908183594707645913024061208782852454682471924252687201853526124576139 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (338129065041634813826933326410451220478709052181535090844821037246822940916908183594707645913024061208782852454682471924252687201853526124576139 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G037082P00AtanDown * q11EdgeS005G037082P00AtanP6) / (13 : Rat)) = N3.frac (338129065041634813826933326410451220478709052181535090844821037246822940916908183594707645913024061208782852454682471924252687201853526124576139) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((979404407349362329145453387401619399707198338680125827099171370217014727449967203255052505576593708222076640518777788452237924807008847 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (338129065041634813826933326410451220478709052181535090844821037246822940916908183594707645913024061208782852454682471924252687201853526124576139 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (15392354586555932324064013018949323502859185619396860495812117096846151946334326988613150311903121288476142702737479827717839433339183149612710422332594891686301 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G037082P00AtanDown * q11EdgeS005G037082P00AtanH0) - ((q11EdgeS005G037082P00AtanDown * q11EdgeS005G037082P00AtanP6) / (13 : Rat))) = N3.frac (15392354586555932324064013018949323502859185619396860495812117096846151946334326988613150311903121288476142702737479827717839433339183149612710422332594891686301) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((979404407349362329145453387401619399707198338680125827099171370217014727449967203255052505576593708222076640518777788452237924807008847 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (338129065041634813826933326410451220478709052181535090844821037246822940916908183594707645913024061208782852454682471924252687201853526124576139 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (15392354586558275558484751548209144150811210046354777949543735135025706556122447471593704485615432612462319959481656692885350382869618220735019267268638204329571 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G037082P00AtanDown * q11EdgeS005G037082P00AtanH0) + ((q11EdgeS005G037082P00AtanDown * q11EdgeS005G037082P00AtanP6) / (13 : Rat))) = N3.frac (15392354586558275558484751548209144150811210046354777949543735135025706556122447471593704485615432612462319959481656692885350382869618220735019267268638204329571) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((27456088295 : Int) * 1099511627776 - (109824353179 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := by decide +kernel
  have hBridge43 : (q11EdgeS005G037082P00AtanUp - q11EdgeS005G037082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((15392354586558275558484751548209144150811210046354777949543735135025706556122447471593704485615432612462319959481656692885350382869618220735019267268638204329571 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (15392354586698894721933735418271728198027243222597223552880078760516157281368772341568840827973751800874814955322551096997714144197943674799492808080260045307491 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G037082P00AtanDown * q11EdgeS005G037082P00AtanH0) + ((q11EdgeS005G037082P00AtanDown * q11EdgeS005G037082P00AtanP6) / (13 : Rat))) + (q11EdgeS005G037082P00AtanUp - q11EdgeS005G037082P00AtanDown)) = N3.frac (15392354586698894721933735418271728198027243222597223552880078760516157281368772341568840827973751800874814955322551096997714144197943674799492808080260045307491) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G037082P00AtanSeries.lo = N3.frac (15392354586555932324064013018949323502859185619396860495812117096846151946334326988613150311903121288476142702737479827717839433339183149612710422332594891686301) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f33eab7f5dedf03e
  have hBridge52 : q11EdgeS005G037082P00AtanSeries.hi = N3.frac (15392354586698894721933735418271728198027243222597223552880078760516157281368772341568840827973751800874814955322551096997714144197943674799492808080260045307491) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f8c1f7210d643ec0
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (15392354586555932324064013018949323502859185619396860495812117096846151946334326988613150311903121288476142702737479827717839433339183149612710422332594891686301 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (15392354586555932324064013018949323502859185619396860495812117096846151946334326988613150311903121288476142702737479827717839433339183149612710422332594891686301 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G037082P00AtanDown * q11EdgeS005G037082P00AtanH0) - ((q11EdgeS005G037082P00AtanDown * q11EdgeS005G037082P00AtanP6) / (13 : Rat))) = q11EdgeS005G037082P00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (15392354586698894721933735418271728198027243222597223552880078760516157281368772341568840827973751800874814955322551096997714144197943674799492808080260045307491 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (15392354586698894721933735418271728198027243222597223552880078760516157281368772341568840827973751800874814955322551096997714144197943674799492808080260045307491 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G037082P00AtanDown * q11EdgeS005G037082P00AtanH0) + ((q11EdgeS005G037082P00AtanDown * q11EdgeS005G037082P00AtanP6) / (13 : Rat))) + (q11EdgeS005G037082P00AtanUp - q11EdgeS005G037082P00AtanDown)) = q11EdgeS005G037082P00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_d29b5ca81736af26 : q11EdgeS005G037082P00AtanShifted.lo = N3.frac (5080136770234133535745963895782931748422362286724314646792927976561044549370399312699450673216154650321375929995132317033491407701656065173420115988549507059667658014692347149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G037082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_81e40032babd0647 : q11EdgeS005G037082P00AtanShifted.hi = N3.frac (5080136770247767492481474455811292879115742387422307392625358184458703901405980802212342758173923846761742002802317155300705898897848785628309846985359694384356321221209879283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G037082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082P00AtanShifted_exact : atanS q11EdgeS005G037082P00AtanReduced = q11EdgeS005G037082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G037082P00AtanReduced q11EdgeS005G037082P00AtanRatio q11EdgeS005G037082P00AtanIndex q11EdgeS005G037082P00AtanSeries q11EdgeS005G037082P00AtanShifted
    q11EdgeS005G037082P00AtanIndex_exact q11EdgeS005G037082P00AtanRatio_exact q11EdgeS005G037082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G037082P00AtanSeries.lo = N3.frac (15392354586555932324064013018949323502859185619396860495812117096846151946334326988613150311903121288476142702737479827717839433339183149612710422332594891686301) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f33eab7f5dedf03e
  have hBridge9 : q11EdgeS005G037082P00AtanSeries.hi = N3.frac (15392354586698894721933735418271728198027243222597223552880078760516157281368772341568840827973751800874814955322551096997714144197943674799492808080260045307491) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f8c1f7210d643ec0
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (15392354586555932324064013018949323502859185619396860495812117096846151946334326988613150311903121288476142702737479827717839433339183149612710422332594891686301 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (5080136770234133535745963895782931748422362286724314646792927976561044549370399312699450673216154650321375929995132317033491407701656065173420115988549507059667658014692347149 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G037082P00AtanSeries.lo) = N3.frac (5080136770234133535745963895782931748422362286724314646792927976561044549370399312699450673216154650321375929995132317033491407701656065173420115988549507059667658014692347149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (15392354586698894721933735418271728198027243222597223552880078760516157281368772341568840827973751800874814955322551096997714144197943674799492808080260045307491 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (5080136770247767492481474455811292879115742387422307392625358184458703901405980802212342758173923846761742002802317155300705898897848785628309846985359694384356321221209879283 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G037082P00AtanSeries.hi) = N3.frac (5080136770247767492481474455811292879115742387422307392625358184458703901405980802212342758173923846761742002802317155300705898897848785628309846985359694384356321221209879283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G037082P00AtanShifted.lo = N3.frac (5080136770234133535745963895782931748422362286724314646792927976561044549370399312699450673216154650321375929995132317033491407701656065173420115988549507059667658014692347149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d29b5ca81736af26
  have hBridge21 : q11EdgeS005G037082P00AtanShifted.hi = N3.frac (5080136770247767492481474455811292879115742387422307392625358184458703901405980802212342758173923846761742002802317155300705898897848785628309846985359694384356321221209879283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_81e40032babd0647
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (5080136770234133535745963895782931748422362286724314646792927976561044549370399312699450673216154650321375929995132317033491407701656065173420115988549507059667658014692347149 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (5080136770234133535745963895782931748422362286724314646792927976561044549370399312699450673216154650321375929995132317033491407701656065173420115988549507059667658014692347149 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G037082P00AtanSeries.lo) = q11EdgeS005G037082P00AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (5080136770247767492481474455811292879115742387422307392625358184458703901405980802212342758173923846761742002802317155300705898897848785628309846985359694384356321221209879283 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (5080136770247767492481474455811292879115742387422307392625358184458703901405980802212342758173923846761742002802317155300705898897848785628309846985359694384356321221209879283 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G037082P00AtanSeries.hi) = q11EdgeS005G037082P00AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G037082P00AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_628e8b88126effb0 : q11EdgeS005G037082P00AtanPositive.lo = N3.frac (18081236208212729437491494172054105577813690426509619165262424142213913252778720850396263189525963504724934823195535939109523316561883309778793924993255249759128598510936132877) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G037082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_84cf183d797121a5 : q11EdgeS005G037082P00AtanPositive.hi = N3.frac (18081236208226363394300729672048807563774442592154411513000653670593577531535439769747100447913256983827659346657130953756168653101339001932988751650620140848860853480085385971) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G037082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082P00AtanPositive_exact : atanP q11EdgeS005G037082P00AtanMagnitude = q11EdgeS005G037082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G037082P00AtanMagnitude q11EdgeS005G037082P00AtanReduced q11EdgeS005G037082P00AtanShifted q11EdgeS005G037082P00AtanPositive
    q11EdgeS005G037082P00AtanReduced_exact q11EdgeS005G037082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G037082P00AtanMagnitude = N3.frac (36067008142217821289) (12942482023750000000) := by simp only [q11EdgeS005G037082P00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (12942482023750000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 12942482023750000000 < (36067008142217821289 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G037082P00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G037082P00AtanShifted.lo = N3.frac (5080136770234133535745963895782931748422362286724314646792927976561044549370399312699450673216154650321375929995132317033491407701656065173420115988549507059667658014692347149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d29b5ca81736af26
  have hBridge24 : q11EdgeS005G037082P00AtanShifted.hi = N3.frac (5080136770247767492481474455811292879115742387422307392625358184458703901405980802212342758173923846761742002802317155300705898897848785628309846985359694384356321221209879283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_81e40032babd0647
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (5080136770247767492481474455811292879115742387422307392625358184458703901405980802212342758173923846761742002802317155300705898897848785628309846985359694384356321221209879283 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (18081236208212729437491494172054105577813690426509619165262424142213913252778720850396263189525963504724934823195535939109523316561883309778793924993255249759128598510936132877 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G037082P00AtanShifted.hi) = N3.frac (18081236208212729437491494172054105577813690426509619165262424142213913252778720850396263189525963504724934823195535939109523316561883309778793924993255249759128598510936132877) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (5080136770234133535745963895782931748422362286724314646792927976561044549370399312699450673216154650321375929995132317033491407701656065173420115988549507059667658014692347149 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (18081236208226363394300729672048807563774442592154411513000653670593577531535439769747100447913256983827659346657130953756168653101339001932988751650620140848860853480085385971 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G037082P00AtanShifted.lo) = N3.frac (18081236208226363394300729672048807563774442592154411513000653670593577531535439769747100447913256983827659346657130953756168653101339001932988751650620140848860853480085385971) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G037082P00AtanPositive.lo = N3.frac (18081236208212729437491494172054105577813690426509619165262424142213913252778720850396263189525963504724934823195535939109523316561883309778793924993255249759128598510936132877) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_628e8b88126effb0
  have hBridge46 : q11EdgeS005G037082P00AtanPositive.hi = N3.frac (18081236208226363394300729672048807563774442592154411513000653670593577531535439769747100447913256983827659346657130953756168653101339001932988751650620140848860853480085385971) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_84cf183d797121a5
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (18081236208212729437491494172054105577813690426509619165262424142213913252778720850396263189525963504724934823195535939109523316561883309778793924993255249759128598510936132877 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (18081236208212729437491494172054105577813690426509619165262424142213913252778720850396263189525963504724934823195535939109523316561883309778793924993255249759128598510936132877 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G037082P00AtanShifted.hi) = q11EdgeS005G037082P00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (18081236208226363394300729672048807563774442592154411513000653670593577531535439769747100447913256983827659346657130953756168653101339001932988751650620140848860853480085385971 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (18081236208226363394300729672048807563774442592154411513000653670593577531535439769747100447913256983827659346657130953756168653101339001932988751650620140848860853480085385971 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G037082P00AtanShifted.lo) = q11EdgeS005G037082P00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G037082P00AtanValue_exact : atanI q11EdgeS005G037082P00AtanArgument = q11EdgeS005G037082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G037082P00AtanArgument q11EdgeS005G037082P00AtanMagnitude q11EdgeS005G037082P00AtanPositive q11EdgeS005G037082P00AtanValue
    q11EdgeS005G037082P00AtanMagnitude_exact q11EdgeS005G037082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G037082P00AtanArgument = N3.frac (-36067008142217821289) (12942482023750000000) := by simp only [q11EdgeS005G037082P00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (12942482023750000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-36067008142217821289 : Int) * 1 < (0 : Int) * 12942482023750000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G037082P00AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G037082P00AtanPositive.lo = N3.frac (18081236208212729437491494172054105577813690426509619165262424142213913252778720850396263189525963504724934823195535939109523316561883309778793924993255249759128598510936132877) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_628e8b88126effb0
  have hBridge10 : q11EdgeS005G037082P00AtanPositive.hi = N3.frac (18081236208226363394300729672048807563774442592154411513000653670593577531535439769747100447913256983827659346657130953756168653101339001932988751650620140848860853480085385971) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_84cf183d797121a5
  have hBridge11 : (-q11EdgeS005G037082P00AtanPositive.hi) = N3.frac (-18081236208226363394300729672048807563774442592154411513000653670593577531535439769747100447913256983827659346657130953756168653101339001932988751650620140848860853480085385971) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (18081236208226363394300729672048807563774442592154411513000653670593577531535439769747100447913256983827659346657130953756168653101339001932988751650620140848860853480085385971) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)))
  have hInt12 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : (-1348290650667 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (-18081236208226363394300729672048807563774442592154411513000653670593577531535439769747100447913256983827659346657130953756168653101339001932988751650620140848860853480085385971 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 11326067965575337481036545199929505675014653309704324199857914083299633954899446982857844007659913304573096346374442810957224403076132651417335985894988658786682871556555669504 rfl
  have hInt14 : (-18081236208226363394300729672048807563774442592154411513000653670593577531535439769747100447913256983827659346657130953756168653101339001932988751650620140848860853480085385971 : Int) * 1099511627776 < ((-1348290650667 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3418920027692833572437867789430414706145210786696661144369571884289400731005409549613846123222121971313072722278151528903794729034808101591382366631355533213317128443444330495 rfl
  have hBridge15 : (rdn (-q11EdgeS005G037082P00AtanPositive.hi)) = N3.frac (-1348290650667) 1099511627776 := root129_rdn_cert (-1348290650667 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G037082P00AtanPositive.lo) = N3.frac (-18081236208212729437491494172054105577813690426509619165262424142213913252778720850396263189525963504724934823195535939109523316561883309778793924993255249759128598510936132877) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (18081236208212729437491494172054105577813690426509619165262424142213913252778720850396263189525963504724934823195535939109523316561883309778793924993255249759128598510936132877) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)))
  have hInt17 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((-1348290650665 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (-18081236208212729437491494172054105577813690426509619165262424142213913252778720850396263189525963504724934823195535939109523316561883309778793924993255249759128598510936132877 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 11571774016657370136862152170296098191277608092472719548663886987911635781329329648268315720044758736459164053141423907352464200452697743086046054233114607927042802835100008447 rfl
  have hInt19 : (-18081236208212729437491494172054105577813690426509619165262424142213913252778720850396263189525963504724934823195535939109523316561883309778793924993255249759128598510936132877 : Int) * 1099511627776 ≤ (-1348290650665 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3173213976610800916612260819063822189882256003928265795563598979677398904575526884203374410837276539427005015511170432508554931658243009922672298293229584072957197164899991552 rfl
  have hBridge20 : (rup (-q11EdgeS005G037082P00AtanPositive.lo)) = N3.frac (-1348290650665) 1099511627776 := root129_rup_cert (-1348290650665 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G037082P00AtanValue.lo = N3.frac (-1348290650667) (1099511627776) := by simp only [q11EdgeS005G037082P00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G037082P00AtanValue.hi = N3.frac (-1348290650665) (1099511627776) := by simp only [q11EdgeS005G037082P00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-1348290650667 : Int) * 1099511627776 = (-1348290650667 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G037082P00AtanPositive.hi)) = q11EdgeS005G037082P00AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-1348290650665 : Int) * 1099511627776 = (-1348290650665 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G037082P00AtanPositive.lo)) = q11EdgeS005G037082P00AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G037082P00 : EV := ⟨⟨((154550185483 : Rat) / 274877906944), ((77275092773 : Rat) / 137438953472)⟩, ⟨((-1934131763899 : Rat) / 2199023255552), ((-1934131762611 : Rat) / 2199023255552)⟩, ⟨((-1348290650667 : Rat) / 1099511627776), ((-1348290650665 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G037082P00AtU_exact : edge q11EdgeS005G037082P00U q11EdgeS005G037082Y = q11EdgeS005G037082P00 := by
  refine q11Edge082_exact q11EdgeS005G037082P00U q11EdgeS005G037082Y q11EdgeS005G037082P00LogArgument q11EdgeS005G037082P00AtanArgument q11EdgeS005G037082P00LogValue q11EdgeS005G037082P00AtanValue q11EdgeS005G037082P00
    q11EdgeS005G037082P00LogArgument_exact q11EdgeS005G037082P00AtanArgument_exact q11EdgeS005G037082P00LogValue_exact q11EdgeS005G037082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G037082P00U = N3.frac (-324603073279960391601) (831065587905948005000) := by simp only [q11EdgeS005G037082P00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (-324603073279960391601 : Int) * 1 < (0 : Int) * 831065587905948005000 := by decide +kernel
  have hBridge19 : q11EdgeS005G037082P00U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (166213117581189601 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 166213117581189601 ≤ (23296467642750000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G037082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G037082P00LogValue.lo = N3.frac (-1934131763899) (1099511627776) := by simp only [q11EdgeS005G037082P00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G037082P00LogValue.hi = N3.frac (-1934131762611) (1099511627776) := by simp only [q11EdgeS005G037082P00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (-1934131763899 : Int) * (2199023255552 : Int) = (-1934131763899 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082P00LogValue.lo) = N3.frac (-1934131763899) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (-1934131762611 : Int) * (2199023255552 : Int) = (-1934131762611 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082P00LogValue.hi) = N3.frac (-1934131762611) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G037082P00AtanValue.lo = N3.frac (-1348290650667) (1099511627776) := by simp only [q11EdgeS005G037082P00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G037082P00AtanValue.hi = N3.frac (-1348290650665) (1099511627776) := by simp only [q11EdgeS005G037082P00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((-1934131762611 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-4133155018163 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082P00LogValue.hi) - (1 : Rat)) = N3.frac (-4133155018163) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (831065587905948005000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (1827532554694174620339939573760000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-324603073279960391601 : Int) * (-4133155018163 : Int) * (1827532554694174620339939573760000 : Int) = (1341634821238200312331551747648963 : Int) * 831065587905948005000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G037082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082P00LogValue.hi) - (1 : Rat))) = N3.frac (1341634821238200312331551747648963) (1827532554694174620339939573760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (166213117581189601 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (11422078466838591377124622336 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (23296467642750000 : Int) * (-1348290650667 : Int) * (11422078466838591377124622336 : Int) = (-1963150594767881825325890625 : Int) * 166213117581189601 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G037082Y * q11EdgeS005G037082P00AtanValue.lo) = N3.frac (-1963150594767881825325890625) (11422078466838591377124622336) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1827532554694174620339939573760000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (11422078466838591377124622336 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (1827532554694174620339939573760000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((1341634821238200312331551747648963 : Int) * 11422078466838591377124622336 + (-1963150594767881825325890625 : Int) * 1827532554694174620339939573760000) * (1827532554694174620339939573760000 : Int) = (1027530726075339220279409247648963 : Int) * 1827532554694174620339939573760000 * 11422078466838591377124622336 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G037082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G037082Y * q11EdgeS005G037082P00AtanValue.lo)) = N3.frac (1027530726075339220279409247648963) (1827532554694174620339939573760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((-1934131763899 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-4133155019451 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082P00LogValue.lo) - (1 : Rat)) = N3.frac (-4133155019451) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (831065587905948005000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (1827532554694174620339939573760000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-324603073279960391601 : Int) * (-4133155019451 : Int) * (1827532554694174620339939573760000 : Int) = (1341634821656289070716140732031051 : Int) * 831065587905948005000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G037082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082P00LogValue.lo) - (1 : Rat))) = N3.frac (1341634821656289070716140732031051) (1827532554694174620339939573760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (166213117581189601 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (11422078466838591377124622336 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (23296467642750000 : Int) * (-1348290650665 : Int) * (11422078466838591377124622336 : Int) = (-1963150594764969766870546875 : Int) * 166213117581189601 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G037082Y * q11EdgeS005G037082P00AtanValue.hi) = N3.frac (-1963150594764969766870546875) (11422078466838591377124622336) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1827532554694174620339939573760000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (11422078466838591377124622336 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (140579427284167278487687659520000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((1341634821656289070716140732031051 : Int) * 11422078466838591377124622336 + (-1963150594764969766870546875 : Int) * 1827532554694174620339939573760000) * (140579427284167278487687659520000 : Int) = (79040825114914916001296402463927 : Int) * 1827532554694174620339939573760000 * 11422078466838591377124622336 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G037082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G037082Y * q11EdgeS005G037082P00AtanValue.hi)) = N3.frac (79040825114914916001296402463927) (140579427284167278487687659520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1827532554694174620339939573760000 : Nat) := by decide +kernel
  have hInt79 : (618200741932 : Int) * 1827532554694174620339939573760000 ≤ (1027530726075339220279409247648963 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (1027530726075339220279409247648963 : Int) * 1099511627776 < ((618200741932 : Int)+1) * 1827532554694174620339939573760000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G037082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G037082Y * q11EdgeS005G037082P00AtanValue.lo))) = N3.frac (618200741932) 1099511627776 := root129_rdn_cert (618200741932 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (140579427284167278487687659520000 : Nat) := by decide +kernel
  have hInt83 : ((618200742184 : Int)-1) * 140579427284167278487687659520000 < (79040825114914916001296402463927 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (79040825114914916001296402463927 : Int) * 1099511627776 ≤ (618200742184 : Int) * 140579427284167278487687659520000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G037082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G037082Y * q11EdgeS005G037082P00AtanValue.hi))) = N3.frac (618200742184) 1099511627776 := root129_rup_cert (618200742184 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G037082P00.g.lo = N3.frac (154550185483) (274877906944) := by simp only [q11EdgeS005G037082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (618200741932 : Int) * 274877906944 = (154550185483 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G037082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G037082Y * q11EdgeS005G037082P00AtanValue.lo))) = q11EdgeS005G037082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G037082P00.g.hi = N3.frac (77275092773) (137438953472) := by simp only [q11EdgeS005G037082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (618200742184 : Int) * 137438953472 = (77275092773 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G037082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G037082Y * q11EdgeS005G037082P00AtanValue.hi))) = q11EdgeS005G037082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G037082P00.l.lo = N3.frac (-1934131763899) (2199023255552) := by simp only [q11EdgeS005G037082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (-1934131763899 : Int) * 2199023255552 = (-1934131763899 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082P00LogValue.lo) = q11EdgeS005G037082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G037082P00.l.hi = N3.frac (-1934131762611) (2199023255552) := by simp only [q11EdgeS005G037082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (-1934131762611 : Int) * 2199023255552 = (-1934131762611 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082P00LogValue.hi) = q11EdgeS005G037082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G037082P00.a.lo = N3.frac (-1348290650667) (1099511627776) := by simp only [q11EdgeS005G037082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-1348290650667 : Int) * 1099511627776 = (-1348290650667 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G037082P00AtanValue.lo = q11EdgeS005G037082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G037082P00.a.hi = N3.frac (-1348290650665) (1099511627776) := by simp only [q11EdgeS005G037082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-1348290650665 : Int) * 1099511627776 = (-1348290650665 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G037082P00AtanValue.hi = q11EdgeS005G037082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G037082P00_exact : edge (q11EdgeS005G037082X - pinnedEdge 0) q11EdgeS005G037082Y = q11EdgeS005G037082P00 := by
  rw [q11EdgeS005G037082P00U_exact]
  exact q11EdgeS005G037082P00AtU_exact

end Li2Lean.P0.Q11Data
end
