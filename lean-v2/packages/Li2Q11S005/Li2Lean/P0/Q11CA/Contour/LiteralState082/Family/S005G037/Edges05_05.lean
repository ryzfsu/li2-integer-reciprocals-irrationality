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

def q11EdgeS005G037082P05U : Rat := ((-422009532860588947363 : Rat) / 415532793952974002500)
def q11EdgeS005G037082P05LogArgument : Rat := ((181484079604148113467850130180356384653769 : Rat) / 172667502850364747738587414440870006250000)
def q11EdgeS005G037082P05AtanArgument : Rat := ((-422009532860588947363 : Rat) / 58241169106875000000)
theorem q11EdgeS005G037082P05U_exact : q11EdgeS005G037082X - pinnedEdge 5 = q11EdgeS005G037082P05U := by
  have hBridge1 : q11EdgeS005G037082X = N3.frac (-116836676303473390351) (831065587905948005000) := by simp only [q11EdgeS005G037082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (831065587905948005000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (415532793952974002500 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((-116836676303473390351 : Int) * 32 - (28 : Int) * 831065587905948005000) * (415532793952974002500 : Int) = (-422009532860588947363 : Int) * 831065587905948005000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G037082X - pinnedEdge 5) = N3.frac (-422009532860588947363) (415532793952974002500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G037082P05U = N3.frac (-422009532860588947363) (415532793952974002500) := by simp only [q11EdgeS005G037082P05U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (415532793952974002500 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (415532793952974002500 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-422009532860588947363 : Int) * 415532793952974002500 = (-422009532860588947363 : Int) * 415532793952974002500 := by decide +kernel
  have hBridge12 : (q11EdgeS005G037082X - pinnedEdge 5) = q11EdgeS005G037082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G037082P05LogArgument_exact : q11EdgeS005G037082P05U ^ 2 + q11EdgeS005G037082Y ^ 2 = q11EdgeS005G037082P05LogArgument := by
  have hBridge1 : q11EdgeS005G037082P05U = N3.frac (-422009532860588947363) (415532793952974002500) := by simp only [q11EdgeS005G037082P05U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (415532793952974002500 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (415532793952974002500 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (172667502850364747738587414440870006250000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-422009532860588947363 : Int) * (-422009532860588947363 : Int) * (172667502850364747738587414440870006250000 : Int) = (178092045825212502582677864555356384653769 : Int) * 415532793952974002500 * 415532793952974002500 := by decide +kernel
  have hBridge6 : (q11EdgeS005G037082P05U * q11EdgeS005G037082P05U) = N3.frac (178092045825212502582677864555356384653769) (172667502850364747738587414440870006250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082P05U ^ 2) = (q11EdgeS005G037082P05U * q11EdgeS005G037082P05U) := pow_two q11EdgeS005G037082P05U
  have hBridge8 : (q11EdgeS005G037082P05U ^ 2) = N3.frac (178092045825212502582677864555356384653769) (172667502850364747738587414440870006250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G037082Y = N3.frac (23296467642750000) (166213117581189601) := by simp only [q11EdgeS005G037082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (166213117581189601 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (166213117581189601 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (27626800456058359638173986310539201 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (23296467642750000 : Int) * (23296467642750000 : Int) * (27626800456058359638173986310539201 : Int) = (542725404629697741627562500000000 : Int) * 166213117581189601 * 166213117581189601 := by decide +kernel
  have hBridge14 : (q11EdgeS005G037082Y * q11EdgeS005G037082Y) = N3.frac (542725404629697741627562500000000) (27626800456058359638173986310539201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G037082Y ^ 2) = (q11EdgeS005G037082Y * q11EdgeS005G037082Y) := pow_two q11EdgeS005G037082Y
  have hBridge16 : (q11EdgeS005G037082Y ^ 2) = N3.frac (542725404629697741627562500000000) (27626800456058359638173986310539201) := hBridge15.trans hBridge14
  have hInt17 : (172667502850364747738587414440870006250000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (27626800456058359638173986310539201 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (172667502850364747738587414440870006250000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((178092045825212502582677864555356384653769 : Int) * 27626800456058359638173986310539201 + (542725404629697741627562500000000 : Int) * 172667502850364747738587414440870006250000) * (172667502850364747738587414440870006250000 : Int) = (181484079604148113467850130180356384653769 : Int) * 172667502850364747738587414440870006250000 * 27626800456058359638173986310539201 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G037082P05U ^ 2) + (q11EdgeS005G037082Y ^ 2)) = N3.frac (181484079604148113467850130180356384653769) (172667502850364747738587414440870006250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G037082P05LogArgument = N3.frac (181484079604148113467850130180356384653769) (172667502850364747738587414440870006250000) := by simp only [q11EdgeS005G037082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (172667502850364747738587414440870006250000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (172667502850364747738587414440870006250000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (181484079604148113467850130180356384653769 : Int) * 172667502850364747738587414440870006250000 = (181484079604148113467850130180356384653769 : Int) * 172667502850364747738587414440870006250000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G037082P05U ^ 2) + (q11EdgeS005G037082Y ^ 2)) = q11EdgeS005G037082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G037082P05AtanArgument_exact : q11EdgeS005G037082P05U / q11EdgeS005G037082Y = q11EdgeS005G037082P05AtanArgument := by
  have hBridge1 : q11EdgeS005G037082P05U = N3.frac (-422009532860588947363) (415532793952974002500) := by simp only [q11EdgeS005G037082P05U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G037082Y = N3.frac (23296467642750000) (166213117581189601) := by simp only [q11EdgeS005G037082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (415532793952974002500 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (166213117581189601 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (58241169106875000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (23296467642750000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-422009532860588947363 : Int) * 166213117581189601 * (58241169106875000000 : Int) = (-422009532860588947363 : Int) * 415532793952974002500 * (23296467642750000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G037082P05U / q11EdgeS005G037082Y) = N3.frac (-422009532860588947363) (58241169106875000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G037082P05AtanArgument = N3.frac (-422009532860588947363) (58241169106875000000) := by simp only [q11EdgeS005G037082P05AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (58241169106875000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (58241169106875000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-422009532860588947363 : Int) * 58241169106875000000 = (-422009532860588947363 : Int) * 58241169106875000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G037082P05U / q11EdgeS005G037082Y) = q11EdgeS005G037082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G037082P05LogK : Int := 0
def q11EdgeS005G037082P05LogDown : Rat := ((1155653799857 : Rat) / 1099511627776)
def q11EdgeS005G037082P05LogUp : Rat := ((577826899929 : Rat) / 549755813888)
def q11EdgeS005G037082P05LogY : Rat := ((56142172081 : Rat) / 2255165427633)
theorem q11EdgeS005G037082P05LogK_exact : logRed q11EdgeS005G037082P05LogArgument = q11EdgeS005G037082P05LogK := by
  have hBridge1 : q11EdgeS005G037082P05LogArgument = N3.frac (181484079604148113467850130180356384653769) (172667502850364747738587414440870006250000) := by simp only [q11EdgeS005G037082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (172667502850364747738587414440870006250000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (80973226591274011015040656601674766390329 : Int) * 181484079604148113467850130180356384653769 + (-85107801166445446941910476837193452114972 : Int) * 172667502850364747738587414440870006250000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G037082P05LogArgument.num = (181484079604148113467850130180356384653769 : Int) ∧ q11EdgeS005G037082P05LogArgument.den = (172667502850364747738587414440870006250000 : Nat) := N3.canonical hInt2 (80973226591274011015040656601674766390329) (-85107801166445446941910476837193452114972) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 181484079604148113467850130180356384653769 := by decide +kernel
  have hInt6 : (181484079604148113467850130180356384653769 : Nat) < 2 ^ (137 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 181484079604148113467850130180356384653769 = 137 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 172667502850364747738587414440870006250000 := by decide +kernel
  have hInt9 : (172667502850364747738587414440870006250000 : Nat) < 2 ^ (136 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 172667502850364747738587414440870006250000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (172667502850364747738587414440870006250000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (345335005700729495477174828881740012500000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (181484079604148113467850130180356384653769 : Int) * 1 * (345335005700729495477174828881740012500000 : Int) = (181484079604148113467850130180356384653769 : Int) * 172667502850364747738587414440870006250000 * (2 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G037082P05LogArgument / pow2z (1 : Int)) = N3.frac (181484079604148113467850130180356384653769) (345335005700729495477174828881740012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (345335005700729495477174828881740012500000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (181484079604148113467850130180356384653769 : Int) * 3 ≤ (4 : Int) * 345335005700729495477174828881740012500000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G037082P05LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (345335005700729495477174828881740012500000 : Int) := by decide +kernel
  have hInt44 : 0 < (3 : Int) := by decide +kernel
  have hInt45 : (181484079604148113467850130180356384653769 : Int) * 3 < (2 : Int) * 345335005700729495477174828881740012500000 := by decide +kernel
  have hBridge46 : (q11EdgeS005G037082P05LogArgument / pow2z (1 : Int)) < ((2 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge38] using N3.lt hInt43 hInt44 hInt45
  have hInt47 : (137 : Int) - 136 = 1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G037082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G037082P05LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 181484079604148113467850130180356384653769 : Int) - (Nat.log2 172667502850364747738587414440870006250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_lower q11EdgeS005G037082P05LogArgument 1 he hBridge42 hBridge46
theorem q11EdgeS005G037082P05LogDown_exact : rdn (q11EdgeS005G037082P05LogArgument / pow2z q11EdgeS005G037082P05LogK) = q11EdgeS005G037082P05LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G037082P05LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G037082P05LogK]
  have hBridge8 : pow2z q11EdgeS005G037082P05LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G037082P05LogArgument = N3.frac (181484079604148113467850130180356384653769) (172667502850364747738587414440870006250000) := by simp only [q11EdgeS005G037082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (172667502850364747738587414440870006250000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (172667502850364747738587414440870006250000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (181484079604148113467850130180356384653769 : Int) * 1 * (172667502850364747738587414440870006250000 : Int) = (181484079604148113467850130180356384653769 : Int) * 172667502850364747738587414440870006250000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G037082P05LogArgument / pow2z q11EdgeS005G037082P05LogK) = N3.frac (181484079604148113467850130180356384653769) (172667502850364747738587414440870006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (172667502850364747738587414440870006250000 : Nat) := by decide +kernel
  have hInt17 : (1155653799857 : Int) * 172667502850364747738587414440870006250000 ≤ (181484079604148113467850130180356384653769 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (181484079604148113467850130180356384653769 : Int) * 1099511627776 < ((1155653799857 : Int)+1) * 172667502850364747738587414440870006250000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G037082P05LogArgument / pow2z q11EdgeS005G037082P05LogK)) = N3.frac (1155653799857) 1099511627776 := root129_rdn_cert (1155653799857 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G037082P05LogDown = N3.frac (1155653799857) (1099511627776) := by simp only [q11EdgeS005G037082P05LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1155653799857 : Int) * 1099511627776 = (1155653799857 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G037082P05LogArgument / pow2z q11EdgeS005G037082P05LogK)) = q11EdgeS005G037082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G037082P05LogUp_exact : rup (q11EdgeS005G037082P05LogArgument / pow2z q11EdgeS005G037082P05LogK) = q11EdgeS005G037082P05LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G037082P05LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G037082P05LogK]
  have hBridge8 : pow2z q11EdgeS005G037082P05LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G037082P05LogArgument = N3.frac (181484079604148113467850130180356384653769) (172667502850364747738587414440870006250000) := by simp only [q11EdgeS005G037082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (172667502850364747738587414440870006250000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (172667502850364747738587414440870006250000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (181484079604148113467850130180356384653769 : Int) * 1 * (172667502850364747738587414440870006250000 : Int) = (181484079604148113467850130180356384653769 : Int) * 172667502850364747738587414440870006250000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G037082P05LogArgument / pow2z q11EdgeS005G037082P05LogK) = N3.frac (181484079604148113467850130180356384653769) (172667502850364747738587414440870006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (172667502850364747738587414440870006250000 : Nat) := by decide +kernel
  have hInt17 : ((1155653799858 : Int)-1) * 172667502850364747738587414440870006250000 < (181484079604148113467850130180356384653769 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (181484079604148113467850130180356384653769 : Int) * 1099511627776 ≤ (1155653799858 : Int) * 172667502850364747738587414440870006250000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G037082P05LogArgument / pow2z q11EdgeS005G037082P05LogK)) = N3.frac (1155653799858) 1099511627776 := root129_rup_cert (1155653799858 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G037082P05LogUp = N3.frac (577826899929) (549755813888) := by simp only [q11EdgeS005G037082P05LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1155653799858 : Int) * 549755813888 = (577826899929 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G037082P05LogArgument / pow2z q11EdgeS005G037082P05LogK)) = q11EdgeS005G037082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G037082P05LogY_exact : logCoordinate q11EdgeS005G037082P05LogDown = q11EdgeS005G037082P05LogY := by
  have hBridge1 : q11EdgeS005G037082P05LogDown = N3.frac (1155653799857) (1099511627776) := by simp only [q11EdgeS005G037082P05LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1155653799857 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (56142172081 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G037082P05LogDown - (1 : Rat)) = N3.frac (56142172081) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((1155653799857 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2255165427633 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G037082P05LogDown + (1 : Rat)) = N3.frac (2255165427633) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2255165427633 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2255165427633 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (56142172081 : Int) * 1099511627776 * (2255165427633 : Int) = (56142172081 : Int) * 1099511627776 * (2255165427633 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G037082P05LogDown - (1 : Rat)) / (q11EdgeS005G037082P05LogDown + (1 : Rat))) = N3.frac (56142172081) (2255165427633) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G037082P05LogDown = ((q11EdgeS005G037082P05LogDown - (1 : Rat)) / (q11EdgeS005G037082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G037082P05LogDown = N3.frac (56142172081) (2255165427633) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G037082P05LogY = N3.frac (56142172081) (2255165427633) := by simp only [q11EdgeS005G037082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2255165427633 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2255165427633 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (56142172081 : Int) * 2255165427633 = (56142172081 : Int) * 2255165427633 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G037082P05LogDown = q11EdgeS005G037082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G037082P05LogH0 : Rat := ((436730244150797963894192832408931646688269513274270975611191481445245700957473020715650126462721886319896065414997467305378436 : Rat) / 436640006990840540553292989979598208235106774108409901952486660273182720214501069313387911825955004060227077093056857231530955)
def q11EdgeS005G037082P05LogH1 : Rat := ((28629053902461791352569812893082130535473483419973653346126635147474465288720398673299140703829093721 : Rat) / 85855221930155408230460207251788343644607365115025383682481075285592542473837241234372805197364679595)
def q11EdgeS005G037082P05LogH2 : Rat := ((3377786580682718125365486091761528230442496440255551981167820672861462360096 : Rat) / 16881456153033780878825698066364048558110780435158104041215734869190952425355)
def q11EdgeS005G037082P05LogH3 : Rat := ((94884320268865456611575122857145978529788607310205 : Rat) / 663870072058379328663491539760192864329276544881839)
def q11EdgeS005G037082P05LogH4 : Rat := ((2073031468788007514912764 : Rat) / 18647827388634149786603193)
def q11EdgeS005G037082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G037082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G037082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G037082P05LogP1 : Rat := ((3151943485972615870561 : Rat) / 5085771105991131759982689)
def q11EdgeS005G037082P05LogP2 : Rat := ((9934747738765205739190676121837131906454721 : Rat) / 25865067742534259558317852198449072636205579670721)
def q11EdgeS005G037082P05LogP3 : Rat := ((31313763419982165495069707562168827115450404655294533080543368481 : Rat) / 131543814179484006847992452465174404348915172222011200321161570409280148769)
def q11EdgeS005G037082P05LogP4 : Rat := ((98699212632900368617643914927514466270593764608019372076764669953638997751063223187841 : Rat) / 669001729325886297899689926637311768659278169727470522201151235991630201094835645982125754784659841)
def q11EdgeS005G037082P05LogP5 : Rat := ((311094340328896434137114834639101009666778969261565063929756393832942734990679811457586249150077615845048801 : Rat) / 3402389664863692523791893428412453570663169668377220015214181768362462754918190150493931780461987044625146055270572913492449)
def q11EdgeS005G037082P05LogP6 : Rat := ((980551779522613165463800316090245297409462779866473567866107527150221666672438337238187692876201520551979724494862952266144247361 : Rat) / 17303775048886617657788599595175688217988331633415721530439526311212796942955255433902031594038103947632935743884754772523436064481454836374772215361)
theorem q11EdgeS005G037082P05LogH6_exact : hsum (q11EdgeS005G037082P05LogY ^ 2) 6 0 = q11EdgeS005G037082P05LogH6 := by
  have hBridge1 : q11EdgeS005G037082P05LogY = N3.frac (56142172081) (2255165427633) := by simp only [q11EdgeS005G037082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2255165427633 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2255165427633 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5085771105991131759982689 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (56142172081 : Int) * (56142172081 : Int) * (5085771105991131759982689 : Int) = (3151943485972615870561 : Int) * 2255165427633 * 2255165427633 := by decide +kernel
  have hBridge6 : (q11EdgeS005G037082P05LogY * q11EdgeS005G037082P05LogY) = N3.frac (3151943485972615870561) (5085771105991131759982689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082P05LogY ^ 2) = (q11EdgeS005G037082P05LogY * q11EdgeS005G037082P05LogY) := pow_two q11EdgeS005G037082P05LogY
  have hBridge8 : (q11EdgeS005G037082P05LogY ^ 2) = N3.frac (3151943485972615870561) (5085771105991131759982689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G037082P05LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G037082P05LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G037082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G037082P05LogH5_exact : hsum (q11EdgeS005G037082P05LogY ^ 2) 5 1 = q11EdgeS005G037082P05LogH5 := by
  have hBridge1 : q11EdgeS005G037082P05LogY = N3.frac (56142172081) (2255165427633) := by simp only [q11EdgeS005G037082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2255165427633 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2255165427633 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5085771105991131759982689 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (56142172081 : Int) * (56142172081 : Int) * (5085771105991131759982689 : Int) = (3151943485972615870561 : Int) * 2255165427633 * 2255165427633 := by decide +kernel
  have hBridge6 : (q11EdgeS005G037082P05LogY * q11EdgeS005G037082P05LogY) = N3.frac (3151943485972615870561) (5085771105991131759982689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082P05LogY ^ 2) = (q11EdgeS005G037082P05LogY * q11EdgeS005G037082P05LogY) := pow_two q11EdgeS005G037082P05LogY
  have hBridge8 : (q11EdgeS005G037082P05LogY ^ 2) = N3.frac (3151943485972615870561) (5085771105991131759982689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G037082P05LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G037082P05LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G037082P05LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G037082P05LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5085771105991131759982689 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (3151943485972615870561 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5085771105991131759982689 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G037082P05LogY ^ 2) * q11EdgeS005G037082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G037082P05LogY ^ 2) * q11EdgeS005G037082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G037082P05LogY ^ 2) * q11EdgeS005G037082P05LogH6)) = q11EdgeS005G037082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G037082P05LogY ^ 2) 5 0 q11EdgeS005G037082P05LogH6 q11EdgeS005G037082P05LogH5 q11EdgeS005G037082P05LogH6_exact hBridge32
theorem q11EdgeS005G037082P05LogH4_exact : hsum (q11EdgeS005G037082P05LogY ^ 2) 4 2 = q11EdgeS005G037082P05LogH4 := by
  have hBridge1 : q11EdgeS005G037082P05LogY = N3.frac (56142172081) (2255165427633) := by simp only [q11EdgeS005G037082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2255165427633 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2255165427633 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5085771105991131759982689 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (56142172081 : Int) * (56142172081 : Int) * (5085771105991131759982689 : Int) = (3151943485972615870561 : Int) * 2255165427633 * 2255165427633 := by decide +kernel
  have hBridge6 : (q11EdgeS005G037082P05LogY * q11EdgeS005G037082P05LogY) = N3.frac (3151943485972615870561) (5085771105991131759982689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082P05LogY ^ 2) = (q11EdgeS005G037082P05LogY * q11EdgeS005G037082P05LogY) := pow_two q11EdgeS005G037082P05LogY
  have hBridge8 : (q11EdgeS005G037082P05LogY ^ 2) = N3.frac (3151943485972615870561) (5085771105991131759982689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G037082P05LogH4 = N3.frac (2073031468788007514912764) (18647827388634149786603193) := by simp only [q11EdgeS005G037082P05LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G037082P05LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G037082P05LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5085771105991131759982689 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (55943482165902449359809579 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (3151943485972615870561 : Int) * (1 : Int) * (55943482165902449359809579 : Int) = (3151943485972615870561 : Int) * 5085771105991131759982689 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G037082P05LogY ^ 2) * q11EdgeS005G037082P05LogH5) = N3.frac (3151943485972615870561) (55943482165902449359809579) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (55943482165902449359809579 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (18647827388634149786603193 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 55943482165902449359809579 + (3151943485972615870561 : Int) * 9) * (18647827388634149786603193 : Int) = (2073031468788007514912764 : Int) * 9 * 55943482165902449359809579 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G037082P05LogY ^ 2) * q11EdgeS005G037082P05LogH5)) = N3.frac (2073031468788007514912764) (18647827388634149786603193) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (18647827388634149786603193 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (18647827388634149786603193 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2073031468788007514912764 : Int) * 18647827388634149786603193 = (2073031468788007514912764 : Int) * 18647827388634149786603193 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G037082P05LogY ^ 2) * q11EdgeS005G037082P05LogH5)) = q11EdgeS005G037082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G037082P05LogY ^ 2) 4 1 q11EdgeS005G037082P05LogH5 q11EdgeS005G037082P05LogH4 q11EdgeS005G037082P05LogH5_exact hBridge32
theorem q11EdgeS005G037082P05LogH3_exact : hsum (q11EdgeS005G037082P05LogY ^ 2) 3 3 = q11EdgeS005G037082P05LogH3 := by
  have hBridge1 : q11EdgeS005G037082P05LogY = N3.frac (56142172081) (2255165427633) := by simp only [q11EdgeS005G037082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2255165427633 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2255165427633 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5085771105991131759982689 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (56142172081 : Int) * (56142172081 : Int) * (5085771105991131759982689 : Int) = (3151943485972615870561 : Int) * 2255165427633 * 2255165427633 := by decide +kernel
  have hBridge6 : (q11EdgeS005G037082P05LogY * q11EdgeS005G037082P05LogY) = N3.frac (3151943485972615870561) (5085771105991131759982689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082P05LogY ^ 2) = (q11EdgeS005G037082P05LogY * q11EdgeS005G037082P05LogY) := pow_two q11EdgeS005G037082P05LogY
  have hBridge8 : (q11EdgeS005G037082P05LogY ^ 2) = N3.frac (3151943485972615870561) (5085771105991131759982689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G037082P05LogH3 = N3.frac (94884320268865456611575122857145978529788607310205) (663870072058379328663491539760192864329276544881839) := by simp only [q11EdgeS005G037082P05LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G037082P05LogH4 = N3.frac (2073031468788007514912764) (18647827388634149786603193) := by simp only [q11EdgeS005G037082P05LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5085771105991131759982689 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (18647827388634149786603193 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (94838581722625618380498791394313266332753792125977 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (3151943485972615870561 : Int) * (2073031468788007514912764 : Int) * (94838581722625618380498791394313266332753792125977 : Int) = (6534078034262604439475923261816028147830740604 : Int) * 5085771105991131759982689 * 18647827388634149786603193 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G037082P05LogY ^ 2) * q11EdgeS005G037082P05LogH4) = N3.frac (6534078034262604439475923261816028147830740604) (94838581722625618380498791394313266332753792125977) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (94838581722625618380498791394313266332753792125977 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (663870072058379328663491539760192864329276544881839 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 94838581722625618380498791394313266332753792125977 + (6534078034262604439475923261816028147830740604 : Int) * 7) * (663870072058379328663491539760192864329276544881839 : Int) = (94884320268865456611575122857145978529788607310205 : Int) * 7 * 94838581722625618380498791394313266332753792125977 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G037082P05LogY ^ 2) * q11EdgeS005G037082P05LogH4)) = N3.frac (94884320268865456611575122857145978529788607310205) (663870072058379328663491539760192864329276544881839) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (663870072058379328663491539760192864329276544881839 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (663870072058379328663491539760192864329276544881839 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (94884320268865456611575122857145978529788607310205 : Int) * 663870072058379328663491539760192864329276544881839 = (94884320268865456611575122857145978529788607310205 : Int) * 663870072058379328663491539760192864329276544881839 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G037082P05LogY ^ 2) * q11EdgeS005G037082P05LogH4)) = q11EdgeS005G037082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G037082P05LogY ^ 2) 3 2 q11EdgeS005G037082P05LogH4 q11EdgeS005G037082P05LogH3 q11EdgeS005G037082P05LogH4_exact hBridge32
theorem q11EdgeS005G037082P05LogH2_exact : hsum (q11EdgeS005G037082P05LogY ^ 2) 2 4 = q11EdgeS005G037082P05LogH2 := by
  have hBridge1 : q11EdgeS005G037082P05LogY = N3.frac (56142172081) (2255165427633) := by simp only [q11EdgeS005G037082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2255165427633 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2255165427633 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5085771105991131759982689 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (56142172081 : Int) * (56142172081 : Int) * (5085771105991131759982689 : Int) = (3151943485972615870561 : Int) * 2255165427633 * 2255165427633 := by decide +kernel
  have hBridge6 : (q11EdgeS005G037082P05LogY * q11EdgeS005G037082P05LogY) = N3.frac (3151943485972615870561) (5085771105991131759982689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082P05LogY ^ 2) = (q11EdgeS005G037082P05LogY * q11EdgeS005G037082P05LogY) := pow_two q11EdgeS005G037082P05LogY
  have hBridge8 : (q11EdgeS005G037082P05LogY ^ 2) = N3.frac (3151943485972615870561) (5085771105991131759982689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G037082P05LogH2 = N3.frac (3377786580682718125365486091761528230442496440255551981167820672861462360096) (16881456153033780878825698066364048558110780435158104041215734869190952425355) := by simp only [q11EdgeS005G037082P05LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G037082P05LogH3 = N3.frac (94884320268865456611575122857145978529788607310205) (663870072058379328663491539760192864329276544881839) := by simp only [q11EdgeS005G037082P05LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5085771105991131759982689 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (663870072058379328663491539760192864329276544881839 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3376291230606756175765139613272809711622156087031620808243146973838190485071 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (3151943485972615870561 : Int) * (94884320268865456611575122857145978529788607310205 : Int) * (3376291230606756175765139613272809711622156087031620808243146973838190485071 : Int) = (299070015192389920069295697743703764068070644786234584934739804654375005 : Int) * 5085771105991131759982689 * 663870072058379328663491539760192864329276544881839 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G037082P05LogY ^ 2) * q11EdgeS005G037082P05LogH3) = N3.frac (299070015192389920069295697743703764068070644786234584934739804654375005) (3376291230606756175765139613272809711622156087031620808243146973838190485071) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (3376291230606756175765139613272809711622156087031620808243146973838190485071 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (16881456153033780878825698066364048558110780435158104041215734869190952425355 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 3376291230606756175765139613272809711622156087031620808243146973838190485071 + (299070015192389920069295697743703764068070644786234584934739804654375005 : Int) * 5) * (16881456153033780878825698066364048558110780435158104041215734869190952425355 : Int) = (3377786580682718125365486091761528230442496440255551981167820672861462360096 : Int) * 5 * 3376291230606756175765139613272809711622156087031620808243146973838190485071 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G037082P05LogY ^ 2) * q11EdgeS005G037082P05LogH3)) = N3.frac (3377786580682718125365486091761528230442496440255551981167820672861462360096) (16881456153033780878825698066364048558110780435158104041215734869190952425355) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (16881456153033780878825698066364048558110780435158104041215734869190952425355 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (16881456153033780878825698066364048558110780435158104041215734869190952425355 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (3377786580682718125365486091761528230442496440255551981167820672861462360096 : Int) * 16881456153033780878825698066364048558110780435158104041215734869190952425355 = (3377786580682718125365486091761528230442496440255551981167820672861462360096 : Int) * 16881456153033780878825698066364048558110780435158104041215734869190952425355 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G037082P05LogY ^ 2) * q11EdgeS005G037082P05LogH3)) = q11EdgeS005G037082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G037082P05LogY ^ 2) 2 3 q11EdgeS005G037082P05LogH3 q11EdgeS005G037082P05LogH2 q11EdgeS005G037082P05LogH3_exact hBridge32
theorem q11EdgeS005G037082P05LogH1_exact : hsum (q11EdgeS005G037082P05LogY ^ 2) 1 5 = q11EdgeS005G037082P05LogH1 := by
  have hBridge1 : q11EdgeS005G037082P05LogY = N3.frac (56142172081) (2255165427633) := by simp only [q11EdgeS005G037082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2255165427633 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2255165427633 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5085771105991131759982689 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (56142172081 : Int) * (56142172081 : Int) * (5085771105991131759982689 : Int) = (3151943485972615870561 : Int) * 2255165427633 * 2255165427633 := by decide +kernel
  have hBridge6 : (q11EdgeS005G037082P05LogY * q11EdgeS005G037082P05LogY) = N3.frac (3151943485972615870561) (5085771105991131759982689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082P05LogY ^ 2) = (q11EdgeS005G037082P05LogY * q11EdgeS005G037082P05LogY) := pow_two q11EdgeS005G037082P05LogY
  have hBridge8 : (q11EdgeS005G037082P05LogY ^ 2) = N3.frac (3151943485972615870561) (5085771105991131759982689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G037082P05LogH1 = N3.frac (28629053902461791352569812893082130535473483419973653346126635147474465288720398673299140703829093721) (85855221930155408230460207251788343644607365115025383682481075285592542473837241234372805197364679595) := by simp only [q11EdgeS005G037082P05LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G037082P05LogH2 = N3.frac (3377786580682718125365486091761528230442496440255551981167820672861462360096) (16881456153033780878825698066364048558110780435158104041215734869190952425355) := by simp only [q11EdgeS005G037082P05LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5085771105991131759982689 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (16881456153033780878825698066364048558110780435158104041215734869190952425355 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (85855221930155408230460207251788343644607365115025383682481075285592542473837241234372805197364679595 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (3151943485972615870561 : Int) * (3377786580682718125365486091761528230442496440255551981167820672861462360096 : Int) * (85855221930155408230460207251788343644607365115025383682481075285592542473837241234372805197364679595 : Int) = (10646592409988609083077142486015987271028381631858785299610052276951130774651595174872304707533856 : Int) * 5085771105991131759982689 * 16881456153033780878825698066364048558110780435158104041215734869190952425355 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G037082P05LogY ^ 2) * q11EdgeS005G037082P05LogH2) = N3.frac (10646592409988609083077142486015987271028381631858785299610052276951130774651595174872304707533856) (85855221930155408230460207251788343644607365115025383682481075285592542473837241234372805197364679595) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (85855221930155408230460207251788343644607365115025383682481075285592542473837241234372805197364679595 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (85855221930155408230460207251788343644607365115025383682481075285592542473837241234372805197364679595 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 85855221930155408230460207251788343644607365115025383682481075285592542473837241234372805197364679595 + (10646592409988609083077142486015987271028381631858785299610052276951130774651595174872304707533856 : Int) * 3) * (85855221930155408230460207251788343644607365115025383682481075285592542473837241234372805197364679595 : Int) = (28629053902461791352569812893082130535473483419973653346126635147474465288720398673299140703829093721 : Int) * 3 * 85855221930155408230460207251788343644607365115025383682481075285592542473837241234372805197364679595 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G037082P05LogY ^ 2) * q11EdgeS005G037082P05LogH2)) = N3.frac (28629053902461791352569812893082130535473483419973653346126635147474465288720398673299140703829093721) (85855221930155408230460207251788343644607365115025383682481075285592542473837241234372805197364679595) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (85855221930155408230460207251788343644607365115025383682481075285592542473837241234372805197364679595 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (85855221930155408230460207251788343644607365115025383682481075285592542473837241234372805197364679595 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (28629053902461791352569812893082130535473483419973653346126635147474465288720398673299140703829093721 : Int) * 85855221930155408230460207251788343644607365115025383682481075285592542473837241234372805197364679595 = (28629053902461791352569812893082130535473483419973653346126635147474465288720398673299140703829093721 : Int) * 85855221930155408230460207251788343644607365115025383682481075285592542473837241234372805197364679595 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G037082P05LogY ^ 2) * q11EdgeS005G037082P05LogH2)) = q11EdgeS005G037082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G037082P05LogY ^ 2) 1 4 q11EdgeS005G037082P05LogH2 q11EdgeS005G037082P05LogH1 q11EdgeS005G037082P05LogH2_exact hBridge32
theorem q11EdgeS005G037082P05LogH0_exact : hsum (q11EdgeS005G037082P05LogY ^ 2) 0 6 = q11EdgeS005G037082P05LogH0 := by
  have hBridge1 : q11EdgeS005G037082P05LogY = N3.frac (56142172081) (2255165427633) := by simp only [q11EdgeS005G037082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2255165427633 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2255165427633 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5085771105991131759982689 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (56142172081 : Int) * (56142172081 : Int) * (5085771105991131759982689 : Int) = (3151943485972615870561 : Int) * 2255165427633 * 2255165427633 := by decide +kernel
  have hBridge6 : (q11EdgeS005G037082P05LogY * q11EdgeS005G037082P05LogY) = N3.frac (3151943485972615870561) (5085771105991131759982689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082P05LogY ^ 2) = (q11EdgeS005G037082P05LogY * q11EdgeS005G037082P05LogY) := pow_two q11EdgeS005G037082P05LogY
  have hBridge8 : (q11EdgeS005G037082P05LogY ^ 2) = N3.frac (3151943485972615870561) (5085771105991131759982689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G037082P05LogH0 = N3.frac (436730244150797963894192832408931646688269513274270975611191481445245700957473020715650126462721886319896065414997467305378436) (436640006990840540553292989979598208235106774108409901952486660273182720214501069313387911825955004060227077093056857231530955) := by simp only [q11EdgeS005G037082P05LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G037082P05LogH1 = N3.frac (28629053902461791352569812893082130535473483419973653346126635147474465288720398673299140703829093721) (85855221930155408230460207251788343644607365115025383682481075285592542473837241234372805197364679595) := by simp only [q11EdgeS005G037082P05LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5085771105991131759982689 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (85855221930155408230460207251788343644607365115025383682481075285592542473837241234372805197364679595 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (436640006990840540553292989979598208235106774108409901952486660273182720214501069313387911825955004060227077093056857231530955 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (3151943485972615870561 : Int) * (28629053902461791352569812893082130535473483419973653346126635147474465288720398673299140703829093721 : Int) * (436640006990840540553292989979598208235106774108409901952486660273182720214501069313387911825955004060227077093056857231530955 : Int) = (90237159957423340899842429333438453162739165861073658704821172062980742971951402262214636766882259668988321940610073847481 : Int) * 5085771105991131759982689 * 85855221930155408230460207251788343644607365115025383682481075285592542473837241234372805197364679595 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G037082P05LogY ^ 2) * q11EdgeS005G037082P05LogH1) = N3.frac (90237159957423340899842429333438453162739165861073658704821172062980742971951402262214636766882259668988321940610073847481) (436640006990840540553292989979598208235106774108409901952486660273182720214501069313387911825955004060227077093056857231530955) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (436640006990840540553292989979598208235106774108409901952486660273182720214501069313387911825955004060227077093056857231530955 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (436640006990840540553292989979598208235106774108409901952486660273182720214501069313387911825955004060227077093056857231530955 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 436640006990840540553292989979598208235106774108409901952486660273182720214501069313387911825955004060227077093056857231530955 + (90237159957423340899842429333438453162739165861073658704821172062980742971951402262214636766882259668988321940610073847481 : Int) * 1) * (436640006990840540553292989979598208235106774108409901952486660273182720214501069313387911825955004060227077093056857231530955 : Int) = (436730244150797963894192832408931646688269513274270975611191481445245700957473020715650126462721886319896065414997467305378436 : Int) * 1 * 436640006990840540553292989979598208235106774108409901952486660273182720214501069313387911825955004060227077093056857231530955 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G037082P05LogY ^ 2) * q11EdgeS005G037082P05LogH1)) = N3.frac (436730244150797963894192832408931646688269513274270975611191481445245700957473020715650126462721886319896065414997467305378436) (436640006990840540553292989979598208235106774108409901952486660273182720214501069313387911825955004060227077093056857231530955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (436640006990840540553292989979598208235106774108409901952486660273182720214501069313387911825955004060227077093056857231530955 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (436640006990840540553292989979598208235106774108409901952486660273182720214501069313387911825955004060227077093056857231530955 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (436730244150797963894192832408931646688269513274270975611191481445245700957473020715650126462721886319896065414997467305378436 : Int) * 436640006990840540553292989979598208235106774108409901952486660273182720214501069313387911825955004060227077093056857231530955 = (436730244150797963894192832408931646688269513274270975611191481445245700957473020715650126462721886319896065414997467305378436 : Int) * 436640006990840540553292989979598208235106774108409901952486660273182720214501069313387911825955004060227077093056857231530955 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G037082P05LogY ^ 2) * q11EdgeS005G037082P05LogH1)) = q11EdgeS005G037082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G037082P05LogY ^ 2) 0 5 q11EdgeS005G037082P05LogH1 q11EdgeS005G037082P05LogH0 q11EdgeS005G037082P05LogH1_exact hBridge32
theorem q11EdgeS005G037082P05LogP0_exact : (q11EdgeS005G037082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G037082P05LogP0 := by
  have hBridge1 : q11EdgeS005G037082P05LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G037082P05LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G037082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G037082P05LogP1_exact : (q11EdgeS005G037082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G037082P05LogP1 := by
  have hBridge1 : q11EdgeS005G037082P05LogP1 = N3.frac (3151943485972615870561) (5085771105991131759982689) := by simp only [q11EdgeS005G037082P05LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G037082P05LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G037082P05LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G037082P05LogY = N3.frac (56142172081) (2255165427633) := by simp only [q11EdgeS005G037082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2255165427633 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2255165427633 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5085771105991131759982689 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (56142172081 : Int) * (56142172081 : Int) * (5085771105991131759982689 : Int) = (3151943485972615870561 : Int) * 2255165427633 * 2255165427633 := by decide +kernel
  have hBridge8 : (q11EdgeS005G037082P05LogY * q11EdgeS005G037082P05LogY) = N3.frac (3151943485972615870561) (5085771105991131759982689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G037082P05LogY ^ 2) = (q11EdgeS005G037082P05LogY * q11EdgeS005G037082P05LogY) := pow_two q11EdgeS005G037082P05LogY
  have hBridge10 : (q11EdgeS005G037082P05LogY ^ 2) = N3.frac (3151943485972615870561) (5085771105991131759982689) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5085771105991131759982689 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (5085771105991131759982689 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (3151943485972615870561 : Int) * (5085771105991131759982689 : Int) = (3151943485972615870561 : Int) * 1 * 5085771105991131759982689 := by decide +kernel
  have hBridge15 : (q11EdgeS005G037082P05LogP0 * (q11EdgeS005G037082P05LogY ^ 2)) = N3.frac (3151943485972615870561) (5085771105991131759982689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5085771105991131759982689 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (5085771105991131759982689 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3151943485972615870561 : Int) * 5085771105991131759982689 = (3151943485972615870561 : Int) * 5085771105991131759982689 := by decide +kernel
  have hBridge19 : (q11EdgeS005G037082P05LogP0 * (q11EdgeS005G037082P05LogY ^ 2)) = q11EdgeS005G037082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G037082P05LogY ^ 2) 0 q11EdgeS005G037082P05LogP0 q11EdgeS005G037082P05LogP1 q11EdgeS005G037082P05LogP0_exact hBridge19
theorem q11EdgeS005G037082P05LogP2_exact : (q11EdgeS005G037082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G037082P05LogP2 := by
  have hBridge1 : q11EdgeS005G037082P05LogP2 = N3.frac (9934747738765205739190676121837131906454721) (25865067742534259558317852198449072636205579670721) := by simp only [q11EdgeS005G037082P05LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G037082P05LogP1 = N3.frac (3151943485972615870561) (5085771105991131759982689) := by simp only [q11EdgeS005G037082P05LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G037082P05LogY = N3.frac (56142172081) (2255165427633) := by simp only [q11EdgeS005G037082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2255165427633 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2255165427633 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5085771105991131759982689 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (56142172081 : Int) * (56142172081 : Int) * (5085771105991131759982689 : Int) = (3151943485972615870561 : Int) * 2255165427633 * 2255165427633 := by decide +kernel
  have hBridge8 : (q11EdgeS005G037082P05LogY * q11EdgeS005G037082P05LogY) = N3.frac (3151943485972615870561) (5085771105991131759982689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G037082P05LogY ^ 2) = (q11EdgeS005G037082P05LogY * q11EdgeS005G037082P05LogY) := pow_two q11EdgeS005G037082P05LogY
  have hBridge10 : (q11EdgeS005G037082P05LogY ^ 2) = N3.frac (3151943485972615870561) (5085771105991131759982689) := hBridge9.trans hBridge8
  have hInt11 : (5085771105991131759982689 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5085771105991131759982689 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (25865067742534259558317852198449072636205579670721 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3151943485972615870561 : Int) * (3151943485972615870561 : Int) * (25865067742534259558317852198449072636205579670721 : Int) = (9934747738765205739190676121837131906454721 : Int) * 5085771105991131759982689 * 5085771105991131759982689 := by decide +kernel
  have hBridge15 : (q11EdgeS005G037082P05LogP1 * (q11EdgeS005G037082P05LogY ^ 2)) = N3.frac (9934747738765205739190676121837131906454721) (25865067742534259558317852198449072636205579670721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (25865067742534259558317852198449072636205579670721 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (25865067742534259558317852198449072636205579670721 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (9934747738765205739190676121837131906454721 : Int) * 25865067742534259558317852198449072636205579670721 = (9934747738765205739190676121837131906454721 : Int) * 25865067742534259558317852198449072636205579670721 := by decide +kernel
  have hBridge19 : (q11EdgeS005G037082P05LogP1 * (q11EdgeS005G037082P05LogY ^ 2)) = q11EdgeS005G037082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G037082P05LogY ^ 2) 1 q11EdgeS005G037082P05LogP1 q11EdgeS005G037082P05LogP2 q11EdgeS005G037082P05LogP1_exact hBridge19
theorem q11EdgeS005G037082P05LogP3_exact : (q11EdgeS005G037082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G037082P05LogP3 := by
  have hBridge1 : q11EdgeS005G037082P05LogP3 = N3.frac (31313763419982165495069707562168827115450404655294533080543368481) (131543814179484006847992452465174404348915172222011200321161570409280148769) := by simp only [q11EdgeS005G037082P05LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G037082P05LogP2 = N3.frac (9934747738765205739190676121837131906454721) (25865067742534259558317852198449072636205579670721) := by simp only [q11EdgeS005G037082P05LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G037082P05LogY = N3.frac (56142172081) (2255165427633) := by simp only [q11EdgeS005G037082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2255165427633 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2255165427633 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5085771105991131759982689 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (56142172081 : Int) * (56142172081 : Int) * (5085771105991131759982689 : Int) = (3151943485972615870561 : Int) * 2255165427633 * 2255165427633 := by decide +kernel
  have hBridge8 : (q11EdgeS005G037082P05LogY * q11EdgeS005G037082P05LogY) = N3.frac (3151943485972615870561) (5085771105991131759982689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G037082P05LogY ^ 2) = (q11EdgeS005G037082P05LogY * q11EdgeS005G037082P05LogY) := pow_two q11EdgeS005G037082P05LogY
  have hBridge10 : (q11EdgeS005G037082P05LogY ^ 2) = N3.frac (3151943485972615870561) (5085771105991131759982689) := hBridge9.trans hBridge8
  have hInt11 : (25865067742534259558317852198449072636205579670721 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5085771105991131759982689 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (131543814179484006847992452465174404348915172222011200321161570409280148769 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9934747738765205739190676121837131906454721 : Int) * (3151943485972615870561 : Int) * (131543814179484006847992452465174404348915172222011200321161570409280148769 : Int) = (31313763419982165495069707562168827115450404655294533080543368481 : Int) * 25865067742534259558317852198449072636205579670721 * 5085771105991131759982689 := by decide +kernel
  have hBridge15 : (q11EdgeS005G037082P05LogP2 * (q11EdgeS005G037082P05LogY ^ 2)) = N3.frac (31313763419982165495069707562168827115450404655294533080543368481) (131543814179484006847992452465174404348915172222011200321161570409280148769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (131543814179484006847992452465174404348915172222011200321161570409280148769 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (131543814179484006847992452465174404348915172222011200321161570409280148769 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (31313763419982165495069707562168827115450404655294533080543368481 : Int) * 131543814179484006847992452465174404348915172222011200321161570409280148769 = (31313763419982165495069707562168827115450404655294533080543368481 : Int) * 131543814179484006847992452465174404348915172222011200321161570409280148769 := by decide +kernel
  have hBridge19 : (q11EdgeS005G037082P05LogP2 * (q11EdgeS005G037082P05LogY ^ 2)) = q11EdgeS005G037082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G037082P05LogY ^ 2) 2 q11EdgeS005G037082P05LogP2 q11EdgeS005G037082P05LogP3 q11EdgeS005G037082P05LogP2_exact hBridge19
theorem q11EdgeS005G037082P05LogP4_exact : (q11EdgeS005G037082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G037082P05LogP4 := by
  have hBridge1 : q11EdgeS005G037082P05LogP4 = N3.frac (98699212632900368617643914927514466270593764608019372076764669953638997751063223187841) (669001729325886297899689926637311768659278169727470522201151235991630201094835645982125754784659841) := by simp only [q11EdgeS005G037082P05LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G037082P05LogP3 = N3.frac (31313763419982165495069707562168827115450404655294533080543368481) (131543814179484006847992452465174404348915172222011200321161570409280148769) := by simp only [q11EdgeS005G037082P05LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G037082P05LogY = N3.frac (56142172081) (2255165427633) := by simp only [q11EdgeS005G037082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2255165427633 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2255165427633 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5085771105991131759982689 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (56142172081 : Int) * (56142172081 : Int) * (5085771105991131759982689 : Int) = (3151943485972615870561 : Int) * 2255165427633 * 2255165427633 := by decide +kernel
  have hBridge8 : (q11EdgeS005G037082P05LogY * q11EdgeS005G037082P05LogY) = N3.frac (3151943485972615870561) (5085771105991131759982689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G037082P05LogY ^ 2) = (q11EdgeS005G037082P05LogY * q11EdgeS005G037082P05LogY) := pow_two q11EdgeS005G037082P05LogY
  have hBridge10 : (q11EdgeS005G037082P05LogY ^ 2) = N3.frac (3151943485972615870561) (5085771105991131759982689) := hBridge9.trans hBridge8
  have hInt11 : (131543814179484006847992452465174404348915172222011200321161570409280148769 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5085771105991131759982689 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (669001729325886297899689926637311768659278169727470522201151235991630201094835645982125754784659841 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (31313763419982165495069707562168827115450404655294533080543368481 : Int) * (3151943485972615870561 : Int) * (669001729325886297899689926637311768659278169727470522201151235991630201094835645982125754784659841 : Int) = (98699212632900368617643914927514466270593764608019372076764669953638997751063223187841 : Int) * 131543814179484006847992452465174404348915172222011200321161570409280148769 * 5085771105991131759982689 := by decide +kernel
  have hBridge15 : (q11EdgeS005G037082P05LogP3 * (q11EdgeS005G037082P05LogY ^ 2)) = N3.frac (98699212632900368617643914927514466270593764608019372076764669953638997751063223187841) (669001729325886297899689926637311768659278169727470522201151235991630201094835645982125754784659841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (669001729325886297899689926637311768659278169727470522201151235991630201094835645982125754784659841 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (669001729325886297899689926637311768659278169727470522201151235991630201094835645982125754784659841 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (98699212632900368617643914927514466270593764608019372076764669953638997751063223187841 : Int) * 669001729325886297899689926637311768659278169727470522201151235991630201094835645982125754784659841 = (98699212632900368617643914927514466270593764608019372076764669953638997751063223187841 : Int) * 669001729325886297899689926637311768659278169727470522201151235991630201094835645982125754784659841 := by decide +kernel
  have hBridge19 : (q11EdgeS005G037082P05LogP3 * (q11EdgeS005G037082P05LogY ^ 2)) = q11EdgeS005G037082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G037082P05LogY ^ 2) 3 q11EdgeS005G037082P05LogP3 q11EdgeS005G037082P05LogP4 q11EdgeS005G037082P05LogP3_exact hBridge19
theorem q11EdgeS005G037082P05LogP5_exact : (q11EdgeS005G037082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G037082P05LogP5 := by
  have hBridge1 : q11EdgeS005G037082P05LogP5 = N3.frac (311094340328896434137114834639101009666778969261565063929756393832942734990679811457586249150077615845048801) (3402389664863692523791893428412453570663169668377220015214181768362462754918190150493931780461987044625146055270572913492449) := by simp only [q11EdgeS005G037082P05LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G037082P05LogP4 = N3.frac (98699212632900368617643914927514466270593764608019372076764669953638997751063223187841) (669001729325886297899689926637311768659278169727470522201151235991630201094835645982125754784659841) := by simp only [q11EdgeS005G037082P05LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G037082P05LogY = N3.frac (56142172081) (2255165427633) := by simp only [q11EdgeS005G037082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2255165427633 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2255165427633 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5085771105991131759982689 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (56142172081 : Int) * (56142172081 : Int) * (5085771105991131759982689 : Int) = (3151943485972615870561 : Int) * 2255165427633 * 2255165427633 := by decide +kernel
  have hBridge8 : (q11EdgeS005G037082P05LogY * q11EdgeS005G037082P05LogY) = N3.frac (3151943485972615870561) (5085771105991131759982689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G037082P05LogY ^ 2) = (q11EdgeS005G037082P05LogY * q11EdgeS005G037082P05LogY) := pow_two q11EdgeS005G037082P05LogY
  have hBridge10 : (q11EdgeS005G037082P05LogY ^ 2) = N3.frac (3151943485972615870561) (5085771105991131759982689) := hBridge9.trans hBridge8
  have hInt11 : (669001729325886297899689926637311768659278169727470522201151235991630201094835645982125754784659841 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5085771105991131759982689 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3402389664863692523791893428412453570663169668377220015214181768362462754918190150493931780461987044625146055270572913492449 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (98699212632900368617643914927514466270593764608019372076764669953638997751063223187841 : Int) * (3151943485972615870561 : Int) * (3402389664863692523791893428412453570663169668377220015214181768362462754918190150493931780461987044625146055270572913492449 : Int) = (311094340328896434137114834639101009666778969261565063929756393832942734990679811457586249150077615845048801 : Int) * 669001729325886297899689926637311768659278169727470522201151235991630201094835645982125754784659841 * 5085771105991131759982689 := by decide +kernel
  have hBridge15 : (q11EdgeS005G037082P05LogP4 * (q11EdgeS005G037082P05LogY ^ 2)) = N3.frac (311094340328896434137114834639101009666778969261565063929756393832942734990679811457586249150077615845048801) (3402389664863692523791893428412453570663169668377220015214181768362462754918190150493931780461987044625146055270572913492449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3402389664863692523791893428412453570663169668377220015214181768362462754918190150493931780461987044625146055270572913492449 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3402389664863692523791893428412453570663169668377220015214181768362462754918190150493931780461987044625146055270572913492449 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (311094340328896434137114834639101009666778969261565063929756393832942734990679811457586249150077615845048801 : Int) * 3402389664863692523791893428412453570663169668377220015214181768362462754918190150493931780461987044625146055270572913492449 = (311094340328896434137114834639101009666778969261565063929756393832942734990679811457586249150077615845048801 : Int) * 3402389664863692523791893428412453570663169668377220015214181768362462754918190150493931780461987044625146055270572913492449 := by decide +kernel
  have hBridge19 : (q11EdgeS005G037082P05LogP4 * (q11EdgeS005G037082P05LogY ^ 2)) = q11EdgeS005G037082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G037082P05LogY ^ 2) 4 q11EdgeS005G037082P05LogP4 q11EdgeS005G037082P05LogP5 q11EdgeS005G037082P05LogP4_exact hBridge19
theorem q11EdgeS005G037082P05LogP6_exact : (q11EdgeS005G037082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G037082P05LogP6 := by
  have hBridge1 : q11EdgeS005G037082P05LogP6 = N3.frac (980551779522613165463800316090245297409462779866473567866107527150221666672438337238187692876201520551979724494862952266144247361) (17303775048886617657788599595175688217988331633415721530439526311212796942955255433902031594038103947632935743884754772523436064481454836374772215361) := by simp only [q11EdgeS005G037082P05LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G037082P05LogP5 = N3.frac (311094340328896434137114834639101009666778969261565063929756393832942734990679811457586249150077615845048801) (3402389664863692523791893428412453570663169668377220015214181768362462754918190150493931780461987044625146055270572913492449) := by simp only [q11EdgeS005G037082P05LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G037082P05LogY = N3.frac (56142172081) (2255165427633) := by simp only [q11EdgeS005G037082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2255165427633 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2255165427633 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5085771105991131759982689 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (56142172081 : Int) * (56142172081 : Int) * (5085771105991131759982689 : Int) = (3151943485972615870561 : Int) * 2255165427633 * 2255165427633 := by decide +kernel
  have hBridge8 : (q11EdgeS005G037082P05LogY * q11EdgeS005G037082P05LogY) = N3.frac (3151943485972615870561) (5085771105991131759982689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G037082P05LogY ^ 2) = (q11EdgeS005G037082P05LogY * q11EdgeS005G037082P05LogY) := pow_two q11EdgeS005G037082P05LogY
  have hBridge10 : (q11EdgeS005G037082P05LogY ^ 2) = N3.frac (3151943485972615870561) (5085771105991131759982689) := hBridge9.trans hBridge8
  have hInt11 : (3402389664863692523791893428412453570663169668377220015214181768362462754918190150493931780461987044625146055270572913492449 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5085771105991131759982689 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (17303775048886617657788599595175688217988331633415721530439526311212796942955255433902031594038103947632935743884754772523436064481454836374772215361 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (311094340328896434137114834639101009666778969261565063929756393832942734990679811457586249150077615845048801 : Int) * (3151943485972615870561 : Int) * (17303775048886617657788599595175688217988331633415721530439526311212796942955255433902031594038103947632935743884754772523436064481454836374772215361 : Int) = (980551779522613165463800316090245297409462779866473567866107527150221666672438337238187692876201520551979724494862952266144247361 : Int) * 3402389664863692523791893428412453570663169668377220015214181768362462754918190150493931780461987044625146055270572913492449 * 5085771105991131759982689 := by decide +kernel
  have hBridge15 : (q11EdgeS005G037082P05LogP5 * (q11EdgeS005G037082P05LogY ^ 2)) = N3.frac (980551779522613165463800316090245297409462779866473567866107527150221666672438337238187692876201520551979724494862952266144247361) (17303775048886617657788599595175688217988331633415721530439526311212796942955255433902031594038103947632935743884754772523436064481454836374772215361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (17303775048886617657788599595175688217988331633415721530439526311212796942955255433902031594038103947632935743884754772523436064481454836374772215361 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (17303775048886617657788599595175688217988331633415721530439526311212796942955255433902031594038103947632935743884754772523436064481454836374772215361 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (980551779522613165463800316090245297409462779866473567866107527150221666672438337238187692876201520551979724494862952266144247361 : Int) * 17303775048886617657788599595175688217988331633415721530439526311212796942955255433902031594038103947632935743884754772523436064481454836374772215361 = (980551779522613165463800316090245297409462779866473567866107527150221666672438337238187692876201520551979724494862952266144247361 : Int) * 17303775048886617657788599595175688217988331633415721530439526311212796942955255433902031594038103947632935743884754772523436064481454836374772215361 := by decide +kernel
  have hBridge19 : (q11EdgeS005G037082P05LogP5 * (q11EdgeS005G037082P05LogY ^ 2)) = q11EdgeS005G037082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G037082P05LogY ^ 2) 5 q11EdgeS005G037082P05LogP5 q11EdgeS005G037082P05LogP6 q11EdgeS005G037082P05LogP5_exact hBridge19
def q11EdgeS005G037082P05LogPositive : QI := ⟨((27377915307 : Rat) / 549755813888), ((6844478827 : Rat) / 137438953472)⟩
theorem q11EdgeS005G037082P05LogPositive_exact : logPos q11EdgeS005G037082P05LogArgument q11EdgeS005G037082P05LogK = q11EdgeS005G037082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G037082P05LogArgument q11EdgeS005G037082P05LogK q11EdgeS005G037082P05LogDown q11EdgeS005G037082P05LogUp q11EdgeS005G037082P05LogY q11EdgeS005G037082P05LogH0 q11EdgeS005G037082P05LogP6 q11EdgeS005G037082P05LogPositive
    q11EdgeS005G037082P05LogDown_exact q11EdgeS005G037082P05LogUp_exact q11EdgeS005G037082P05LogY_exact q11EdgeS005G037082P05LogH0_exact q11EdgeS005G037082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G037082P05LogDown = N3.frac (1155653799857) (1099511627776) := by simp only [q11EdgeS005G037082P05LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G037082P05LogUp = N3.frac (577826899929) (549755813888) := by simp only [q11EdgeS005G037082P05LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G037082P05LogY = N3.frac (56142172081) (2255165427633) := by simp only [q11EdgeS005G037082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G037082P05LogH0 = N3.frac (436730244150797963894192832408931646688269513274270975611191481445245700957473020715650126462721886319896065414997467305378436) (436640006990840540553292989979598208235106774108409901952486660273182720214501069313387911825955004060227077093056857231530955) := by simp only [q11EdgeS005G037082P05LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G037082P05LogP6 = N3.frac (980551779522613165463800316090245297409462779866473567866107527150221666672438337238187692876201520551979724494862952266144247361) (17303775048886617657788599595175688217988331633415721530439526311212796942955255433902031594038103947632935743884754772523436064481454836374772215361) := by simp only [q11EdgeS005G037082P05LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (1155653799857 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G037082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (2255165427633 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 2255165427633 ≤ (56142172081 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G037082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2255165427633 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (436640006990840540553292989979598208235106774108409901952486660273182720214501069313387911825955004060227077093056857231530955 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (984695448087175017150979864173681777220045150435607348838331180862700101834481497465862223864992714600098247599649225973728534623851879515 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (56142172081 : Int) * (436730244150797963894192832408931646688269513274270975611191481445245700957473020715650126462721886319896065414997467305378436 : Int) * (984695448087175017150979864173681777220045150435607348838331180862700101834481497465862223864992714600098247599649225973728534623851879515 : Int) = (24518984520091243002412198873699034269739520778350234862587266300740302722479916791932907169659543973416524718563620487637727530738645316 : Int) * 2255165427633 * 436640006990840540553292989979598208235106774108409901952486660273182720214501069313387911825955004060227077093056857231530955 := by decide +kernel
  have hBridge21 : (q11EdgeS005G037082P05LogY * q11EdgeS005G037082P05LogH0) = N3.frac (24518984520091243002412198873699034269739520778350234862587266300740302722479916791932907169659543973416524718563620487637727530738645316) (984695448087175017150979864173681777220045150435607348838331180862700101834481497465862223864992714600098247599649225973728534623851879515) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (984695448087175017150979864173681777220045150435607348838331180862700101834481497465862223864992714600098247599649225973728534623851879515 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (984695448087175017150979864173681777220045150435607348838331180862700101834481497465862223864992714600098247599649225973728534623851879515 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (24518984520091243002412198873699034269739520778350234862587266300740302722479916791932907169659543973416524718563620487637727530738645316 : Int) * (984695448087175017150979864173681777220045150435607348838331180862700101834481497465862223864992714600098247599649225973728534623851879515 : Int) = (49037969040182486004824397747398068539479041556700469725174532601480605444959833583865814339319087946833049437127240975275455061477290632 : Int) * 1 * 984695448087175017150979864173681777220045150435607348838331180862700101834481497465862223864992714600098247599649225973728534623851879515 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G037082P05LogY * q11EdgeS005G037082P05LogH0)) = N3.frac (49037969040182486004824397747398068539479041556700469725174532601480605444959833583865814339319087946833049437127240975275455061477290632) (984695448087175017150979864173681777220045150435607348838331180862700101834481497465862223864992714600098247599649225973728534623851879515) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2255165427633 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (17303775048886617657788599595175688217988331633415721530439526311212796942955255433902031594038103947632935743884754772523436064481454836374772215361 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (39022875257787624590757796059166591603884735631076187037658899580072162260721683727380422045596417342360134974973073961247152330870854658471089226507556336470513 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (56142172081 : Int) * (980551779522613165463800316090245297409462779866473567866107527150221666672438337238187692876201520551979724494862952266144247361 : Int) * (39022875257787624590757796059166591603884735631076187037658899580072162260721683727380422045596417342360134974973073961247152330870854658471089226507556336470513 : Int) = (55050306740289320366264803522160744612663082905028181249777040756917124347618655789087843738032083596463103797813566666637559245709492128241 : Int) * 2255165427633 * 17303775048886617657788599595175688217988331633415721530439526311212796942955255433902031594038103947632935743884754772523436064481454836374772215361 := by decide +kernel
  have hBridge31 : (q11EdgeS005G037082P05LogY * q11EdgeS005G037082P05LogP6) = N3.frac (55050306740289320366264803522160744612663082905028181249777040756917124347618655789087843738032083596463103797813566666637559245709492128241) (39022875257787624590757796059166591603884735631076187037658899580072162260721683727380422045596417342360134974973073961247152330870854658471089226507556336470513) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2255165427633 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2255165427633 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (5085771105991131759982689 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (56142172081 : Int) * (56142172081 : Int) * (5085771105991131759982689 : Int) = (3151943485972615870561 : Int) * 2255165427633 * 2255165427633 := by decide +kernel
  have hBridge36 : (q11EdgeS005G037082P05LogY * q11EdgeS005G037082P05LogY) = N3.frac (3151943485972615870561) (5085771105991131759982689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G037082P05LogY ^ 2) = (q11EdgeS005G037082P05LogY * q11EdgeS005G037082P05LogY) := pow_two q11EdgeS005G037082P05LogY
  have hBridge38 : (q11EdgeS005G037082P05LogY ^ 2) = N3.frac (3151943485972615870561) (5085771105991131759982689) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (5085771105991131759982689 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (5085771105991131759982689 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 5085771105991131759982689 - (3151943485972615870561 : Int) * 1) * (5085771105991131759982689 : Int) = (5082619162505159144112128 : Int) * 1 * 5085771105991131759982689 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G037082P05LogY ^ 2)) = N3.frac (5082619162505159144112128) (5085771105991131759982689) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (39022875257787624590757796059166591603884735631076187037658899580072162260721683727380422045596417342360134974973073961247152330870854658471089226507556336470513 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (5085771105991131759982689 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (38998690548151791415995386532238483357863389580998445634794174218510429479222926038755621712963653588007414112029248025365398176613309868999448392199156873035776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (5082619162505159144112128 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (55050306740289320366264803522160744612663082905028181249777040756917124347618655789087843738032083596463103797813566666637559245709492128241 : Int) * 5085771105991131759982689 * (38998690548151791415995386532238483357863389580998445634794174218510429479222926038755621712963653588007414112029248025365398176613309868999448392199156873035776 : Int) = (55050306740289320366264803522160744612663082905028181249777040756917124347618655789087843738032083596463103797813566666637559245709492128241 : Int) * 39022875257787624590757796059166591603884735631076187037658899580072162260721683727380422045596417342360134974973073961247152330870854658471089226507556336470513 * (5082619162505159144112128 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G037082P05LogY * q11EdgeS005G037082P05LogP6) / ((1 : Rat) - (q11EdgeS005G037082P05LogY ^ 2))) = N3.frac (55050306740289320366264803522160744612663082905028181249777040756917124347618655789087843738032083596463103797813566666637559245709492128241) (38998690548151791415995386532238483357863389580998445634794174218510429479222926038755621712963653588007414112029248025365398176613309868999448392199156873035776) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (38998690548151791415995386532238483357863389580998445634794174218510429479222926038755621712963653588007414112029248025365398176613309868999448392199156873035776 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (19499345274075895707997693266119241678931694790499222817397087109255214739611463019377810856481826794003707056014624012682699088306654934499724196099578436517888 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (55050306740289320366264803522160744612663082905028181249777040756917124347618655789087843738032083596463103797813566666637559245709492128241 : Int) * (19499345274075895707997693266119241678931694790499222817397087109255214739611463019377810856481826794003707056014624012682699088306654934499724196099578436517888 : Int) = (55050306740289320366264803522160744612663082905028181249777040756917124347618655789087843738032083596463103797813566666637559245709492128241 : Int) * 1 * 38998690548151791415995386532238483357863389580998445634794174218510429479222926038755621712963653588007414112029248025365398176613309868999448392199156873035776 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G037082P05LogY * q11EdgeS005G037082P05LogP6) / ((1 : Rat) - (q11EdgeS005G037082P05LogY ^ 2)))) = N3.frac (55050306740289320366264803522160744612663082905028181249777040756917124347618655789087843738032083596463103797813566666637559245709492128241) (19499345274075895707997693266119241678931694790499222817397087109255214739611463019377810856481826794003707056014624012682699088306654934499724196099578436517888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS005G037082P05LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS005G037082P05LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS005G037082P05LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G037082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((577826899929 : Int) * 1099511627776 - (1155653799857 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge70 : (q11EdgeS005G037082P05LogUp - q11EdgeS005G037082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1155653799857 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1155653799857 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 1099511627776 * (1155653799857 : Int) = (1 : Int) * 1099511627776 * (1155653799857 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G037082P05LogUp - q11EdgeS005G037082P05LogDown) / q11EdgeS005G037082P05LogDown) = N3.frac (1) (1155653799857) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (984695448087175017150979864173681777220045150435607348838331180862700101834481497465862223864992714600098247599649225973728534623851879515 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (19499345274075895707997693266119241678931694790499222817397087109255214739611463019377810856481826794003707056014624012682699088306654934499724196099578436517888 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (7507247930519219847579111907455908046388702494342200784697878537063257674750413262460457179745503315691427216565630244882839148998062149782393815498337698059386880 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((49037969040182486004824397747398068539479041556700469725174532601480605444959833583865814339319087946833049437127240975275455061477290632 : Int) * 19499345274075895707997693266119241678931694790499222817397087109255214739611463019377810856481826794003707056014624012682699088306654934499724196099578436517888 - (55050306740289320366264803522160744612663082905028181249777040756917124347618655789087843738032083596463103797813566666637559245709492128241 : Int) * 984695448087175017150979864173681777220045150435607348838331180862700101834481497465862223864992714600098247599649225973728534623851879515) * (7507247930519219847579111907455908046388702494342200784697878537063257674750413262460457179745503315691427216565630244882839148998062149782393815498337698059386880 : Int) = (373861981700949344700185017998831181500516475716103508905361056957237891041070027705192889085214011971514114647395098821858661779600440903127007870752342508604559 : Int) * 984695448087175017150979864173681777220045150435607348838331180862700101834481497465862223864992714600098247599649225973728534623851879515 * 19499345274075895707997693266119241678931694790499222817397087109255214739611463019377810856481826794003707056014624012682699088306654934499724196099578436517888 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G037082P05LogY * q11EdgeS005G037082P05LogH0)) - ((2 : Rat) * ((q11EdgeS005G037082P05LogY * q11EdgeS005G037082P05LogP6) / ((1 : Rat) - (q11EdgeS005G037082P05LogY ^ 2))))) = N3.frac (373861981700949344700185017998831181500516475716103508905361056957237891041070027705192889085214011971514114647395098821858661779600440903127007870752342508604559) (7507247930519219847579111907455908046388702494342200784697878537063257674750413262460457179745503315691427216565630244882839148998062149782393815498337698059386880) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G037082P05LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (7507247930519219847579111907455908046388702494342200784697878537063257674750413262460457179745503315691427216565630244882839148998062149782393815498337698059386880 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (7507247930519219847579111907455908046388702494342200784697878537063257674750413262460457179745503315691427216565630244882839148998062149782393815498337698059386880 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((373861981700949344700185017998831181500516475716103508905361056957237891041070027705192889085214011971514114647395098821858661779600440903127007870752342508604559 : Int) * 1 + (0 : Int) * 7507247930519219847579111907455908046388702494342200784697878537063257674750413262460457179745503315691427216565630244882839148998062149782393815498337698059386880) * (7507247930519219847579111907455908046388702494342200784697878537063257674750413262460457179745503315691427216565630244882839148998062149782393815498337698059386880 : Int) = (373861981700949344700185017998831181500516475716103508905361056957237891041070027705192889085214011971514114647395098821858661779600440903127007870752342508604559 : Int) * 7507247930519219847579111907455908046388702494342200784697878537063257674750413262460457179745503315691427216565630244882839148998062149782393815498337698059386880 * 1 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G037082P05LogY * q11EdgeS005G037082P05LogH0)) - ((2 : Rat) * ((q11EdgeS005G037082P05LogY * q11EdgeS005G037082P05LogP6) / ((1 : Rat) - (q11EdgeS005G037082P05LogY ^ 2))))) + ((q11EdgeS005G037082P05LogK : Rat) * L2.lo)) = N3.frac (373861981700949344700185017998831181500516475716103508905361056957237891041070027705192889085214011971514114647395098821858661779600440903127007870752342508604559) (7507247930519219847579111907455908046388702494342200784697878537063257674750413262460457179745503315691427216565630244882839148998062149782393815498337698059386880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (984695448087175017150979864173681777220045150435607348838331180862700101834481497465862223864992714600098247599649225973728534623851879515 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (19499345274075895707997693266119241678931694790499222817397087109255214739611463019377810856481826794003707056014624012682699088306654934499724196099578436517888 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (7507247930519219847579111907455908046388702494342200784697878537063257674750413262460457179745503315691427216565630244882839148998062149782393815498337698059386880 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((49037969040182486004824397747398068539479041556700469725174532601480605444959833583865814339319087946833049437127240975275455061477290632 : Int) * 19499345274075895707997693266119241678931694790499222817397087109255214739611463019377810856481826794003707056014624012682699088306654934499724196099578436517888 + (55050306740289320366264803522160744612663082905028181249777040756917124347618655789087843738032083596463103797813566666637559245709492128241 : Int) * 984695448087175017150979864173681777220045150435607348838331180862700101834481497465862223864992714600098247599649225973728534623851879515) * (7507247930519219847579111907455908046388702494342200784697878537063257674750413262460457179745503315691427216565630244882839148998062149782393815498337698059386880 : Int) = (373861981700949344742573754188853958182540374428167282257111630794109590603398349088019074832880376929111754325679803191135251703916887236437928489948651447350129 : Int) * 984695448087175017150979864173681777220045150435607348838331180862700101834481497465862223864992714600098247599649225973728534623851879515 * 19499345274075895707997693266119241678931694790499222817397087109255214739611463019377810856481826794003707056014624012682699088306654934499724196099578436517888 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G037082P05LogY * q11EdgeS005G037082P05LogH0)) + ((2 : Rat) * ((q11EdgeS005G037082P05LogY * q11EdgeS005G037082P05LogP6) / ((1 : Rat) - (q11EdgeS005G037082P05LogY ^ 2))))) = N3.frac (373861981700949344742573754188853958182540374428167282257111630794109590603398349088019074832880376929111754325679803191135251703916887236437928489948651447350129) (7507247930519219847579111907455908046388702494342200784697878537063257674750413262460457179745503315691427216565630244882839148998062149782393815498337698059386880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (7507247930519219847579111907455908046388702494342200784697878537063257674750413262460457179745503315691427216565630244882839148998062149782393815498337698059386880 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1155653799857 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (7507247930519219847579111907455908046388702494342200784697878537063257674750413262460457179745503315691427216565630244882839148998062149782393815498337698059386880 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((373861981700949344742573754188853958182540374428167282257111630794109590603398349088019074832880376929111754325679803191135251703916887236437928489948651447350129 : Int) * 1155653799857 + (1 : Int) * 7507247930519219847579111907455908046388702494342200784697878537063257674750413262460457179745503315691427216565630244882839148998062149782393815498337698059386880) * (7507247930519219847579111907455908046388702494342200784697878537063257674750413262460457179745503315691427216565630244882839148998062149782393815498337698059386880 : Int) = (373861981707445449312513439240796405713006399844468724894061647383664118879400690981602385122902242085630627047833813341782144135218843554735191825472579523801969 : Int) * 7507247930519219847579111907455908046388702494342200784697878537063257674750413262460457179745503315691427216565630244882839148998062149782393815498337698059386880 * 1155653799857 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G037082P05LogY * q11EdgeS005G037082P05LogH0)) + ((2 : Rat) * ((q11EdgeS005G037082P05LogY * q11EdgeS005G037082P05LogP6) / ((1 : Rat) - (q11EdgeS005G037082P05LogY ^ 2))))) + ((q11EdgeS005G037082P05LogUp - q11EdgeS005G037082P05LogDown) / q11EdgeS005G037082P05LogDown)) = N3.frac (373861981707445449312513439240796405713006399844468724894061647383664118879400690981602385122902242085630627047833813341782144135218843554735191825472579523801969) (7507247930519219847579111907455908046388702494342200784697878537063257674750413262460457179745503315691427216565630244882839148998062149782393815498337698059386880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G037082P05LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (7507247930519219847579111907455908046388702494342200784697878537063257674750413262460457179745503315691427216565630244882839148998062149782393815498337698059386880 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (7507247930519219847579111907455908046388702494342200784697878537063257674750413262460457179745503315691427216565630244882839148998062149782393815498337698059386880 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((373861981707445449312513439240796405713006399844468724894061647383664118879400690981602385122902242085630627047833813341782144135218843554735191825472579523801969 : Int) * 1 + (0 : Int) * 7507247930519219847579111907455908046388702494342200784697878537063257674750413262460457179745503315691427216565630244882839148998062149782393815498337698059386880) * (7507247930519219847579111907455908046388702494342200784697878537063257674750413262460457179745503315691427216565630244882839148998062149782393815498337698059386880 : Int) = (373861981707445449312513439240796405713006399844468724894061647383664118879400690981602385122902242085630627047833813341782144135218843554735191825472579523801969 : Int) * 7507247930519219847579111907455908046388702494342200784697878537063257674750413262460457179745503315691427216565630244882839148998062149782393815498337698059386880 * 1 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G037082P05LogY * q11EdgeS005G037082P05LogH0)) + ((2 : Rat) * ((q11EdgeS005G037082P05LogY * q11EdgeS005G037082P05LogP6) / ((1 : Rat) - (q11EdgeS005G037082P05LogY ^ 2))))) + ((q11EdgeS005G037082P05LogUp - q11EdgeS005G037082P05LogDown) / q11EdgeS005G037082P05LogDown)) + ((q11EdgeS005G037082P05LogK : Rat) * L2.hi)) = N3.frac (373861981707445449312513439240796405713006399844468724894061647383664118879400690981602385122902242085630627047833813341782144135218843554735191825472579523801969) (7507247930519219847579111907455908046388702494342200784697878537063257674750413262460457179745503315691427216565630244882839148998062149782393815498337698059386880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (7507247930519219847579111907455908046388702494342200784697878537063257674750413262460457179745503315691427216565630244882839148998062149782393815498337698059386880 : Nat) := by decide +kernel
  have hInt113 : (54755830614 : Int) * 7507247930519219847579111907455908046388702494342200784697878537063257674750413262460457179745503315691427216565630244882839148998062149782393815498337698059386880 ≤ (373861981700949344700185017998831181500516475716103508905361056957237891041070027705192889085214011971514114647395098821858661779600440903127007870752342508604559 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (373861981700949344700185017998831181500516475716103508905361056957237891041070027705192889085214011971514114647395098821858661779600440903127007870752342508604559 : Int) * 1099511627776 < ((54755830614 : Int)+1) * 7507247930519219847579111907455908046388702494342200784697878537063257674750413262460457179745503315691427216565630244882839148998062149782393815498337698059386880 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G037082P05LogY * q11EdgeS005G037082P05LogH0)) - ((2 : Rat) * ((q11EdgeS005G037082P05LogY * q11EdgeS005G037082P05LogP6) / ((1 : Rat) - (q11EdgeS005G037082P05LogY ^ 2))))) + ((q11EdgeS005G037082P05LogK : Rat) * L2.lo))) = N3.frac (54755830614) 1099511627776 := root129_rdn_cert (54755830614 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (7507247930519219847579111907455908046388702494342200784697878537063257674750413262460457179745503315691427216565630244882839148998062149782393815498337698059386880 : Nat) := by decide +kernel
  have hInt117 : ((54755830616 : Int)-1) * 7507247930519219847579111907455908046388702494342200784697878537063257674750413262460457179745503315691427216565630244882839148998062149782393815498337698059386880 < (373861981707445449312513439240796405713006399844468724894061647383664118879400690981602385122902242085630627047833813341782144135218843554735191825472579523801969 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (373861981707445449312513439240796405713006399844468724894061647383664118879400690981602385122902242085630627047833813341782144135218843554735191825472579523801969 : Int) * 1099511627776 ≤ (54755830616 : Int) * 7507247930519219847579111907455908046388702494342200784697878537063257674750413262460457179745503315691427216565630244882839148998062149782393815498337698059386880 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G037082P05LogY * q11EdgeS005G037082P05LogH0)) + ((2 : Rat) * ((q11EdgeS005G037082P05LogY * q11EdgeS005G037082P05LogP6) / ((1 : Rat) - (q11EdgeS005G037082P05LogY ^ 2))))) + ((q11EdgeS005G037082P05LogUp - q11EdgeS005G037082P05LogDown) / q11EdgeS005G037082P05LogDown)) + ((q11EdgeS005G037082P05LogK : Rat) * L2.hi))) = N3.frac (54755830616) 1099511627776 := root129_rup_cert (54755830616 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G037082P05LogPositive.lo = N3.frac (27377915307) (549755813888) := by simp only [q11EdgeS005G037082P05LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G037082P05LogPositive.hi = N3.frac (6844478827) (137438953472) := by simp only [q11EdgeS005G037082P05LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (54755830614 : Int) * 549755813888 = (27377915307 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G037082P05LogY * q11EdgeS005G037082P05LogH0)) - ((2 : Rat) * ((q11EdgeS005G037082P05LogY * q11EdgeS005G037082P05LogP6) / ((1 : Rat) - (q11EdgeS005G037082P05LogY ^ 2))))) + ((q11EdgeS005G037082P05LogK : Rat) * L2.lo))) = q11EdgeS005G037082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (54755830616 : Int) * 137438953472 = (6844478827 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G037082P05LogY * q11EdgeS005G037082P05LogH0)) + ((2 : Rat) * ((q11EdgeS005G037082P05LogY * q11EdgeS005G037082P05LogP6) / ((1 : Rat) - (q11EdgeS005G037082P05LogY ^ 2))))) + ((q11EdgeS005G037082P05LogUp - q11EdgeS005G037082P05LogDown) / q11EdgeS005G037082P05LogDown)) + ((q11EdgeS005G037082P05LogK : Rat) * L2.hi))) = q11EdgeS005G037082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G037082P05LogValue : QI := ⟨((27377915307 : Rat) / 549755813888), ((6844478827 : Rat) / 137438953472)⟩
theorem q11EdgeS005G037082P05LogValue_exact : logI q11EdgeS005G037082P05LogArgument = q11EdgeS005G037082P05LogValue := by
  refine q11LogI082_exact q11EdgeS005G037082P05LogArgument q11EdgeS005G037082P05LogK q11EdgeS005G037082P05LogPositive q11EdgeS005G037082P05LogValue q11EdgeS005G037082P05LogK_exact q11EdgeS005G037082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G037082P05LogArgument = N3.frac (181484079604148113467850130180356384653769) (172667502850364747738587414440870006250000) := by simp only [q11EdgeS005G037082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (172667502850364747738587414440870006250000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 172667502850364747738587414440870006250000 < (181484079604148113467850130180356384653769 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G037082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G037082P05LogPositive.lo = N3.frac (27377915307) (549755813888) := by simp only [q11EdgeS005G037082P05LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G037082P05LogPositive.hi = N3.frac (6844478827) (137438953472) := by simp only [q11EdgeS005G037082P05LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G037082P05LogValue.lo = N3.frac (27377915307) (549755813888) := by simp only [q11EdgeS005G037082P05LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G037082P05LogValue.hi = N3.frac (6844478827) (137438953472) := by simp only [q11EdgeS005G037082P05LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (27377915307 : Int) * 549755813888 = (27377915307 : Int) * 549755813888 := by decide +kernel
  have hBridge16 : q11EdgeS005G037082P05LogPositive.lo = q11EdgeS005G037082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (6844478827 : Int) * 137438953472 = (6844478827 : Int) * 137438953472 := by decide +kernel
  have hBridge20 : q11EdgeS005G037082P05LogPositive.hi = q11EdgeS005G037082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G037082P05AtanMagnitude : Rat := ((422009532860588947363 : Rat) / 58241169106875000000)
def q11EdgeS005G037082P05AtanReduced : Rat := ((58241169106875000000 : Rat) / 422009532860588947363)
def q11EdgeS005G037082P05AtanRatio : Rat := ((-189044856433088947363 : Rat) / 1746279300549230789452)
def q11EdgeS005G037082P05AtanDown : Rat := ((-59514253463 : Rat) / 549755813888)
def q11EdgeS005G037082P05AtanUp : Rat := ((-119028506925 : Rat) / 1099511627776)
def q11EdgeS005G037082P05AtanIndex : Nat := 1
theorem q11EdgeS005G037082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G037082P05AtanArgument = q11EdgeS005G037082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS005G037082P05AtanArgument = N3.frac (-422009532860588947363) (58241169106875000000) := by simp only [q11EdgeS005G037082P05AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (58241169106875000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-422009532860588947363 : Int) * 1 < (0 : Int) * 58241169106875000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G037082P05AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G037082P05AtanArgument) = N3.frac (422009532860588947363) (58241169106875000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-422009532860588947363) (58241169106875000000))
  have hBridge8 : q11EdgeS005G037082P05AtanMagnitude = N3.frac (422009532860588947363) (58241169106875000000) := by simp only [q11EdgeS005G037082P05AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (58241169106875000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (58241169106875000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (422009532860588947363 : Int) * 58241169106875000000 = (422009532860588947363 : Int) * 58241169106875000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G037082P05AtanArgument) = q11EdgeS005G037082P05AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G037082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS005G037082P05AtanMagnitude = q11EdgeS005G037082P05AtanReduced := by
  have hBridge1 : q11EdgeS005G037082P05AtanMagnitude = N3.frac (422009532860588947363) (58241169106875000000) := by simp only [q11EdgeS005G037082P05AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (58241169106875000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 58241169106875000000 < (422009532860588947363 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G037082P05AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (58241169106875000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (422009532860588947363 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (422009532860588947363 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 58241169106875000000 * (422009532860588947363 : Int) = (58241169106875000000 : Int) * 1 * (422009532860588947363 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G037082P05AtanMagnitude) = N3.frac (58241169106875000000) (422009532860588947363) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G037082P05AtanReduced = N3.frac (58241169106875000000) (422009532860588947363) := by simp only [q11EdgeS005G037082P05AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (422009532860588947363 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (422009532860588947363 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (58241169106875000000 : Int) * 422009532860588947363 = (58241169106875000000 : Int) * 422009532860588947363 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G037082P05AtanMagnitude) = q11EdgeS005G037082P05AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G037082P05AtanIndex_exact : atIdx q11EdgeS005G037082P05AtanReduced = q11EdgeS005G037082P05AtanIndex := by
  have hBridge1 : q11EdgeS005G037082P05AtanReduced = N3.frac (58241169106875000000) (422009532860588947363) := by simp only [q11EdgeS005G037082P05AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (422009532860588947363 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 422009532860588947363 ≤ (58241169106875000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G037082P05AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (422009532860588947363 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (58241169106875000000 : Int) * 8 < (3 : Int) * 422009532860588947363 := by decide +kernel
  have hBridge25 : q11EdgeS005G037082P05AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G037082P05AtanIndex]
theorem q11EdgeS005G037082P05AtanRatio_exact : (q11EdgeS005G037082P05AtanReduced - (q11EdgeS005G037082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS005G037082P05AtanReduced * ((q11EdgeS005G037082P05AtanIndex : Rat) / 4)) = q11EdgeS005G037082P05AtanRatio := by
  have hBridge1 : q11EdgeS005G037082P05AtanReduced = N3.frac (58241169106875000000) (422009532860588947363) := by simp only [q11EdgeS005G037082P05AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G037082P05AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G037082P05AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G037082P05AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G037082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (422009532860588947363 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1688038131442355789452 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((58241169106875000000 : Int) * 4 - (1 : Int) * 422009532860588947363) * (1688038131442355789452 : Int) = (-189044856433088947363 : Int) * 422009532860588947363 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G037082P05AtanReduced - ((q11EdgeS005G037082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (-189044856433088947363) (1688038131442355789452) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (422009532860588947363 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (422009532860588947363 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (58241169106875000000 : Int) * (1 : Int) * (422009532860588947363 : Int) = (14560292276718750000 : Int) * 422009532860588947363 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G037082P05AtanReduced * ((q11EdgeS005G037082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (14560292276718750000) (422009532860588947363) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (422009532860588947363 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (422009532860588947363 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 422009532860588947363 + (14560292276718750000 : Int) * 1) * (422009532860588947363 : Int) = (436569825137307697363 : Int) * 1 * 422009532860588947363 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G037082P05AtanReduced * ((q11EdgeS005G037082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (436569825137307697363) (422009532860588947363) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1688038131442355789452 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (422009532860588947363 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1746279300549230789452 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (436569825137307697363 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-189044856433088947363 : Int) * 422009532860588947363 * (1746279300549230789452 : Int) = (-189044856433088947363 : Int) * 1688038131442355789452 * (436569825137307697363 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G037082P05AtanReduced - ((q11EdgeS005G037082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G037082P05AtanReduced * ((q11EdgeS005G037082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-189044856433088947363) (1746279300549230789452) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G037082P05AtanRatio = N3.frac (-189044856433088947363) (1746279300549230789452) := by simp only [q11EdgeS005G037082P05AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (1746279300549230789452 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (1746279300549230789452 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-189044856433088947363 : Int) * 1746279300549230789452 = (-189044856433088947363 : Int) * 1746279300549230789452 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G037082P05AtanReduced - ((q11EdgeS005G037082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G037082P05AtanReduced * ((q11EdgeS005G037082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G037082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G037082P05AtanDown_exact : rdn q11EdgeS005G037082P05AtanRatio = q11EdgeS005G037082P05AtanDown := by
  have hBridge1 : q11EdgeS005G037082P05AtanRatio = N3.frac (-189044856433088947363) (1746279300549230789452) := by simp only [q11EdgeS005G037082P05AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1746279300549230789452 : Nat) := by decide +kernel
  have hInt3 : (-119028506926 : Int) * 1746279300549230789452 ≤ (-189044856433088947363 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-189044856433088947363 : Int) * 1099511627776 < ((-119028506926 : Int)+1) * 1746279300549230789452 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G037082P05AtanRatio) = N3.frac (-119028506926) 1099511627776 := root129_rdn_cert (-119028506926 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G037082P05AtanDown = N3.frac (-59514253463) (549755813888) := by simp only [q11EdgeS005G037082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-119028506926 : Int) * 549755813888 = (-59514253463 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G037082P05AtanRatio) = q11EdgeS005G037082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G037082P05AtanUp_exact : rup q11EdgeS005G037082P05AtanRatio = q11EdgeS005G037082P05AtanUp := by
  have hBridge1 : q11EdgeS005G037082P05AtanRatio = N3.frac (-189044856433088947363) (1746279300549230789452) := by simp only [q11EdgeS005G037082P05AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1746279300549230789452 : Nat) := by decide +kernel
  have hInt3 : ((-119028506925 : Int)-1) * 1746279300549230789452 < (-189044856433088947363 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-189044856433088947363 : Int) * 1099511627776 ≤ (-119028506925 : Int) * 1746279300549230789452 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G037082P05AtanRatio) = N3.frac (-119028506925) 1099511627776 := root129_rup_cert (-119028506925 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G037082P05AtanUp = N3.frac (-119028506925) (1099511627776) := by simp only [q11EdgeS005G037082P05AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-119028506925 : Int) * 1099511627776 = (-119028506925 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G037082P05AtanRatio) = q11EdgeS005G037082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G037082P05AtanH0 : Rat := ((1243413325178992992453218841198185735839324787999522931381000636289823673058581855086323916152650507876099345950293259971 : Rat) / (495 * 2 ^ 390))
def q11EdgeS005G037082P05AtanH1 : Rat := ((1367110233593588277436536202820345990510171196564639194909844740900211407597305885252266007735661 : Rat) / (495 * 2 ^ 312))
def q11EdgeS005G037082P05AtanH2 : Rat := ((2710419544032521924819594316431007069665682975775798861295184404951003491 : Rat) / (495 * 2 ^ 234))
def q11EdgeS005G037082P05AtanH3 : Rat := ((8961404194736858275709255444861819987948015695135 : Rat) / (693 * 2 ^ 156))
def q11EdgeS005G037082P05AtanH4 : Rat := ((3292668486652906363010663 : Rat) / (99 * 2 ^ 78))
def q11EdgeS005G037082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G037082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G037082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G037082P05AtanP1 : Rat := ((3541946365258207492369 : Rat) / (1 * 2 ^ 78))
def q11EdgeS005G037082P05AtanP2 : Rat := ((12545384054365827403090960686485487193232161 : Rat) / (1 * 2 ^ 156))
def q11EdgeS005G037082P05AtanP3 : Rat := ((44435077452129316908079256628173156307791285690920505439852879409 : Rat) / (1 * 2 ^ 234))
def q11EdgeS005G037082P05AtanP4 : Rat := ((157386661071536365454640966704404124905224378459387060361932687658437333633482044729921 : Rat) / (1 * 2 ^ 312))
def q11EdgeS005G037082P05AtanP5 : Rat := ((557455112122453649674988259844985422325027667953768145126268019791303552270061588926543114794664593273472849 : Rat) / (1 * 2 ^ 390))
def q11EdgeS005G037082P05AtanP6 : Rat := ((1974476108176731225956726588517632310516210259591181893493663932893041809836243896169828157812650373754073457411318614388296189281 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS005G037082P05AtanH6_exact : hsum (-q11EdgeS005G037082P05AtanDown ^ 2) 6 0 = q11EdgeS005G037082P05AtanH6 := by
  have hBridge1 : q11EdgeS005G037082P05AtanDown = N3.frac (-59514253463) (549755813888) := by simp only [q11EdgeS005G037082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-59514253463 : Int) * (-59514253463 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3541946365258207492369 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G037082P05AtanDown * q11EdgeS005G037082P05AtanDown) = N3.frac (3541946365258207492369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082P05AtanDown ^ 2) = (q11EdgeS005G037082P05AtanDown * q11EdgeS005G037082P05AtanDown) := pow_two q11EdgeS005G037082P05AtanDown
  have hBridge8 : (q11EdgeS005G037082P05AtanDown ^ 2) = N3.frac (3541946365258207492369) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G037082P05AtanDown ^ 2)) = N3.frac (-3541946365258207492369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3541946365258207492369) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G037082P05AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G037082P05AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G037082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G037082P05AtanH5_exact : hsum (-q11EdgeS005G037082P05AtanDown ^ 2) 5 1 = q11EdgeS005G037082P05AtanH5 := by
  have hBridge1 : q11EdgeS005G037082P05AtanDown = N3.frac (-59514253463) (549755813888) := by simp only [q11EdgeS005G037082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-59514253463 : Int) * (-59514253463 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3541946365258207492369 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G037082P05AtanDown * q11EdgeS005G037082P05AtanDown) = N3.frac (3541946365258207492369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082P05AtanDown ^ 2) = (q11EdgeS005G037082P05AtanDown * q11EdgeS005G037082P05AtanDown) := pow_two q11EdgeS005G037082P05AtanDown
  have hBridge8 : (q11EdgeS005G037082P05AtanDown ^ 2) = N3.frac (3541946365258207492369) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G037082P05AtanDown ^ 2)) = N3.frac (-3541946365258207492369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3541946365258207492369) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G037082P05AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G037082P05AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G037082P05AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G037082P05AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-3541946365258207492369 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G037082P05AtanDown ^ 2)) * q11EdgeS005G037082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G037082P05AtanDown ^ 2)) * q11EdgeS005G037082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G037082P05AtanDown ^ 2)) * q11EdgeS005G037082P05AtanH6)) = q11EdgeS005G037082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G037082P05AtanDown ^ 2) 5 0 q11EdgeS005G037082P05AtanH6 q11EdgeS005G037082P05AtanH5 q11EdgeS005G037082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_fc141d4758c3d911 : q11EdgeS005G037082P05AtanH4 = N3.frac (3292668486652906363010663) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G037082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082P05AtanH4_exact : hsum (-q11EdgeS005G037082P05AtanDown ^ 2) 4 2 = q11EdgeS005G037082P05AtanH4 := by
  have hBridge1 : q11EdgeS005G037082P05AtanDown = N3.frac (-59514253463) (549755813888) := by simp only [q11EdgeS005G037082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-59514253463 : Int) * (-59514253463 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3541946365258207492369 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G037082P05AtanDown * q11EdgeS005G037082P05AtanDown) = N3.frac (3541946365258207492369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082P05AtanDown ^ 2) = (q11EdgeS005G037082P05AtanDown * q11EdgeS005G037082P05AtanDown) := pow_two q11EdgeS005G037082P05AtanDown
  have hBridge8 : (q11EdgeS005G037082P05AtanDown ^ 2) = N3.frac (3541946365258207492369) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G037082P05AtanDown ^ 2)) = N3.frac (-3541946365258207492369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3541946365258207492369) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G037082P05AtanH4 = N3.frac (3292668486652906363010663) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_fc141d4758c3d911
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G037082P05AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G037082P05AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3541946365258207492369 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-3541946365258207492369 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G037082P05AtanDown ^ 2)) * q11EdgeS005G037082P05AtanH5) = N3.frac (-3541946365258207492369) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-3541946365258207492369 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3292668486652906363010663 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G037082P05AtanDown ^ 2)) * q11EdgeS005G037082P05AtanH5)) = N3.frac (3292668486652906363010663) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3292668486652906363010663 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3292668486652906363010663 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G037082P05AtanDown ^ 2)) * q11EdgeS005G037082P05AtanH5)) = q11EdgeS005G037082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G037082P05AtanDown ^ 2) 4 1 q11EdgeS005G037082P05AtanH5 q11EdgeS005G037082P05AtanH4 q11EdgeS005G037082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_e6cd01460fdbe01f : q11EdgeS005G037082P05AtanH3 = N3.frac (8961404194736858275709255444861819987948015695135) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G037082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082P05AtanH3_exact : hsum (-q11EdgeS005G037082P05AtanDown ^ 2) 3 3 = q11EdgeS005G037082P05AtanH3 := by
  have hBridge1 : q11EdgeS005G037082P05AtanDown = N3.frac (-59514253463) (549755813888) := by simp only [q11EdgeS005G037082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-59514253463 : Int) * (-59514253463 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3541946365258207492369 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G037082P05AtanDown * q11EdgeS005G037082P05AtanDown) = N3.frac (3541946365258207492369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082P05AtanDown ^ 2) = (q11EdgeS005G037082P05AtanDown * q11EdgeS005G037082P05AtanDown) := pow_two q11EdgeS005G037082P05AtanDown
  have hBridge8 : (q11EdgeS005G037082P05AtanDown ^ 2) = N3.frac (3541946365258207492369) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G037082P05AtanDown ^ 2)) = N3.frac (-3541946365258207492369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3541946365258207492369) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G037082P05AtanH3 = N3.frac (8961404194736858275709255444861819987948015695135) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_e6cd01460fdbe01f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G037082P05AtanH4 = N3.frac (3292668486652906363010663) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_fc141d4758c3d911
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-3541946365258207492369 : Int) * (3292668486652906363010663 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-11662455178300504382292065367168742310438130647 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G037082P05AtanDown ^ 2)) * q11EdgeS005G037082P05AtanH4) = N3.frac (-11662455178300504382292065367168742310438130647) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-11662455178300504382292065367168742310438130647 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (8961404194736858275709255444861819987948015695135 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G037082P05AtanDown ^ 2)) * q11EdgeS005G037082P05AtanH4)) = N3.frac (8961404194736858275709255444861819987948015695135) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (8961404194736858275709255444861819987948015695135 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (8961404194736858275709255444861819987948015695135 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G037082P05AtanDown ^ 2)) * q11EdgeS005G037082P05AtanH4)) = q11EdgeS005G037082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G037082P05AtanDown ^ 2) 3 2 q11EdgeS005G037082P05AtanH4 q11EdgeS005G037082P05AtanH3 q11EdgeS005G037082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_5ca36f9a46e8baae : q11EdgeS005G037082P05AtanH2 = N3.frac (2710419544032521924819594316431007069665682975775798861295184404951003491) (((495 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G037082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082P05AtanH2_exact : hsum (-q11EdgeS005G037082P05AtanDown ^ 2) 2 4 = q11EdgeS005G037082P05AtanH2 := by
  have hBridge1 : q11EdgeS005G037082P05AtanDown = N3.frac (-59514253463) (549755813888) := by simp only [q11EdgeS005G037082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-59514253463 : Int) * (-59514253463 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3541946365258207492369 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G037082P05AtanDown * q11EdgeS005G037082P05AtanDown) = N3.frac (3541946365258207492369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082P05AtanDown ^ 2) = (q11EdgeS005G037082P05AtanDown * q11EdgeS005G037082P05AtanDown) := pow_two q11EdgeS005G037082P05AtanDown
  have hBridge8 : (q11EdgeS005G037082P05AtanDown ^ 2) = N3.frac (3541946365258207492369) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G037082P05AtanDown ^ 2)) = N3.frac (-3541946365258207492369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3541946365258207492369) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G037082P05AtanH2 = N3.frac (2710419544032521924819594316431007069665682975775798861295184404951003491) (((495 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_5ca36f9a46e8baae
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G037082P05AtanH3 = N3.frac (8961404194736858275709255444861819987948015695135) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_e6cd01460fdbe01f
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-3541946365258207492369 : Int) * (8961404194736858275709255444861819987948015695135 : Int) * (((99 * 2 ^ 234 : Nat) : Int) : Int) = (-4534401859308267000913801006139001900991235440734842909835037534703545 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G037082P05AtanDown ^ 2)) * q11EdgeS005G037082P05AtanH3) = N3.frac (-4534401859308267000913801006139001900991235440734842909835037534703545) (((99 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 234 : Nat) : Int) + (-4534401859308267000913801006139001900991235440734842909835037534703545 : Int) * 5) * (((495 * 2 ^ 234 : Nat) : Int) : Int) = (2710419544032521924819594316431007069665682975775798861295184404951003491 : Int) * 5 * ((99 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G037082P05AtanDown ^ 2)) * q11EdgeS005G037082P05AtanH3)) = N3.frac (2710419544032521924819594316431007069665682975775798861295184404951003491) (((495 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (2710419544032521924819594316431007069665682975775798861295184404951003491 : Int) * ((495 * 2 ^ 234 : Nat) : Int) = (2710419544032521924819594316431007069665682975775798861295184404951003491 : Int) * ((495 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G037082P05AtanDown ^ 2)) * q11EdgeS005G037082P05AtanH3)) = q11EdgeS005G037082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G037082P05AtanDown ^ 2) 2 3 q11EdgeS005G037082P05AtanH3 q11EdgeS005G037082P05AtanH2 q11EdgeS005G037082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_88e1af921e40ecc8 : q11EdgeS005G037082P05AtanH1 = N3.frac (1367110233593588277436536202820345990510171196564639194909844740900211407597305885252266007735661) (((495 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G037082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082P05AtanH1_exact : hsum (-q11EdgeS005G037082P05AtanDown ^ 2) 1 5 = q11EdgeS005G037082P05AtanH1 := by
  have hBridge1 : q11EdgeS005G037082P05AtanDown = N3.frac (-59514253463) (549755813888) := by simp only [q11EdgeS005G037082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-59514253463 : Int) * (-59514253463 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3541946365258207492369 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G037082P05AtanDown * q11EdgeS005G037082P05AtanDown) = N3.frac (3541946365258207492369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082P05AtanDown ^ 2) = (q11EdgeS005G037082P05AtanDown * q11EdgeS005G037082P05AtanDown) := pow_two q11EdgeS005G037082P05AtanDown
  have hBridge8 : (q11EdgeS005G037082P05AtanDown ^ 2) = N3.frac (3541946365258207492369) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G037082P05AtanDown ^ 2)) = N3.frac (-3541946365258207492369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3541946365258207492369) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G037082P05AtanH1 = N3.frac (1367110233593588277436536202820345990510171196564639194909844740900211407597305885252266007735661) (((495 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_88e1af921e40ecc8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G037082P05AtanH2 = N3.frac (2710419544032521924819594316431007069665682975775798861295184404951003491) (((495 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_5ca36f9a46e8baae
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-3541946365258207492369 : Int) * (2710419544032521924819594316431007069665682975775798861295184404951003491 : Int) * (((495 * 2 ^ 312 : Nat) : Int) : Int) = (-9600160652310799107130131234248145854853202610547160720084420391453650034747594254721274860179 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((495 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G037082P05AtanDown ^ 2)) * q11EdgeS005G037082P05AtanH2) = N3.frac (-9600160652310799107130131234248145854853202610547160720084420391453650034747594254721274860179) (((495 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 312 : Nat) : Int) + (-9600160652310799107130131234248145854853202610547160720084420391453650034747594254721274860179 : Int) * 3) * (((495 * 2 ^ 312 : Nat) : Int) : Int) = (1367110233593588277436536202820345990510171196564639194909844740900211407597305885252266007735661 : Int) * 3 * ((495 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G037082P05AtanDown ^ 2)) * q11EdgeS005G037082P05AtanH2)) = N3.frac (1367110233593588277436536202820345990510171196564639194909844740900211407597305885252266007735661) (((495 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1367110233593588277436536202820345990510171196564639194909844740900211407597305885252266007735661 : Int) * ((495 * 2 ^ 312 : Nat) : Int) = (1367110233593588277436536202820345990510171196564639194909844740900211407597305885252266007735661 : Int) * ((495 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G037082P05AtanDown ^ 2)) * q11EdgeS005G037082P05AtanH2)) = q11EdgeS005G037082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G037082P05AtanDown ^ 2) 1 4 q11EdgeS005G037082P05AtanH2 q11EdgeS005G037082P05AtanH1 q11EdgeS005G037082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_f1fcb9bc6f6540b7 : q11EdgeS005G037082P05AtanH0 = N3.frac (1243413325178992992453218841198185735839324787999522931381000636289823673058581855086323916152650507876099345950293259971) (((495 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G037082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082P05AtanH0_exact : hsum (-q11EdgeS005G037082P05AtanDown ^ 2) 0 6 = q11EdgeS005G037082P05AtanH0 := by
  have hBridge1 : q11EdgeS005G037082P05AtanDown = N3.frac (-59514253463) (549755813888) := by simp only [q11EdgeS005G037082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-59514253463 : Int) * (-59514253463 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3541946365258207492369 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G037082P05AtanDown * q11EdgeS005G037082P05AtanDown) = N3.frac (3541946365258207492369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082P05AtanDown ^ 2) = (q11EdgeS005G037082P05AtanDown * q11EdgeS005G037082P05AtanDown) := pow_two q11EdgeS005G037082P05AtanDown
  have hBridge8 : (q11EdgeS005G037082P05AtanDown ^ 2) = N3.frac (3541946365258207492369) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G037082P05AtanDown ^ 2)) = N3.frac (-3541946365258207492369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3541946365258207492369) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G037082P05AtanH0 = N3.frac (1243413325178992992453218841198185735839324787999522931381000636289823673058581855086323916152650507876099345950293259971) (((495 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_f1fcb9bc6f6540b7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G037082P05AtanH1 = N3.frac (1367110233593588277436536202820345990510171196564639194909844740900211407597305885252266007735661) (((495 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_88e1af921e40ecc8
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-3541946365258207492369 : Int) * (1367110233593588277436536202820345990510171196564639194909844740900211407597305885252266007735661 : Int) * (((495 * 2 ^ 390 : Nat) : Int) : Int) = (-4842231122784108991781149174363949505601352088822419059601298756680792662449777083280038802103619624654628782626670909 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((495 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G037082P05AtanDown ^ 2)) * q11EdgeS005G037082P05AtanH1) = N3.frac (-4842231122784108991781149174363949505601352088822419059601298756680792662449777083280038802103619624654628782626670909) (((495 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 390 : Nat) : Int) + (-4842231122784108991781149174363949505601352088822419059601298756680792662449777083280038802103619624654628782626670909 : Int) * 1) * (((495 * 2 ^ 390 : Nat) : Int) : Int) = (1243413325178992992453218841198185735839324787999522931381000636289823673058581855086323916152650507876099345950293259971 : Int) * 1 * ((495 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G037082P05AtanDown ^ 2)) * q11EdgeS005G037082P05AtanH1)) = N3.frac (1243413325178992992453218841198185735839324787999522931381000636289823673058581855086323916152650507876099345950293259971) (((495 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1243413325178992992453218841198185735839324787999522931381000636289823673058581855086323916152650507876099345950293259971 : Int) * ((495 * 2 ^ 390 : Nat) : Int) = (1243413325178992992453218841198185735839324787999522931381000636289823673058581855086323916152650507876099345950293259971 : Int) * ((495 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G037082P05AtanDown ^ 2)) * q11EdgeS005G037082P05AtanH1)) = q11EdgeS005G037082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G037082P05AtanDown ^ 2) 0 5 q11EdgeS005G037082P05AtanH1 q11EdgeS005G037082P05AtanH0 q11EdgeS005G037082P05AtanH1_exact hBridge33
theorem q11EdgeS005G037082P05AtanP0_exact : (q11EdgeS005G037082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G037082P05AtanP0 := by
  have hBridge1 : q11EdgeS005G037082P05AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G037082P05AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G037082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_f12c7ff218109266 : q11EdgeS005G037082P05AtanP1 = N3.frac (3541946365258207492369) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G037082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082P05AtanP1_exact : (q11EdgeS005G037082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G037082P05AtanP1 := by
  have hBridge1 : q11EdgeS005G037082P05AtanP1 = N3.frac (3541946365258207492369) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_f12c7ff218109266
  have hBridge2 : q11EdgeS005G037082P05AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G037082P05AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G037082P05AtanDown = N3.frac (-59514253463) (549755813888) := by simp only [q11EdgeS005G037082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-59514253463 : Int) * (-59514253463 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3541946365258207492369 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G037082P05AtanDown * q11EdgeS005G037082P05AtanDown) = N3.frac (3541946365258207492369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G037082P05AtanDown ^ 2) = (q11EdgeS005G037082P05AtanDown * q11EdgeS005G037082P05AtanDown) := pow_two q11EdgeS005G037082P05AtanDown
  have hBridge10 : (q11EdgeS005G037082P05AtanDown ^ 2) = N3.frac (3541946365258207492369) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3541946365258207492369 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3541946365258207492369 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G037082P05AtanP0 * (q11EdgeS005G037082P05AtanDown ^ 2)) = N3.frac (3541946365258207492369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3541946365258207492369 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (3541946365258207492369 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G037082P05AtanP0 * (q11EdgeS005G037082P05AtanDown ^ 2)) = q11EdgeS005G037082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G037082P05AtanDown ^ 2) 0 q11EdgeS005G037082P05AtanP0 q11EdgeS005G037082P05AtanP1 q11EdgeS005G037082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_ae97ffd0c9857c9e : q11EdgeS005G037082P05AtanP2 = N3.frac (12545384054365827403090960686485487193232161) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G037082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082P05AtanP2_exact : (q11EdgeS005G037082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G037082P05AtanP2 := by
  have hBridge1 : q11EdgeS005G037082P05AtanP2 = N3.frac (12545384054365827403090960686485487193232161) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_ae97ffd0c9857c9e
  have hBridge2 : q11EdgeS005G037082P05AtanP1 = N3.frac (3541946365258207492369) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_f12c7ff218109266
  have hBridge3 : q11EdgeS005G037082P05AtanDown = N3.frac (-59514253463) (549755813888) := by simp only [q11EdgeS005G037082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-59514253463 : Int) * (-59514253463 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3541946365258207492369 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G037082P05AtanDown * q11EdgeS005G037082P05AtanDown) = N3.frac (3541946365258207492369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G037082P05AtanDown ^ 2) = (q11EdgeS005G037082P05AtanDown * q11EdgeS005G037082P05AtanDown) := pow_two q11EdgeS005G037082P05AtanDown
  have hBridge10 : (q11EdgeS005G037082P05AtanDown ^ 2) = N3.frac (3541946365258207492369) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3541946365258207492369 : Int) * (3541946365258207492369 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (12545384054365827403090960686485487193232161 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G037082P05AtanP1 * (q11EdgeS005G037082P05AtanDown ^ 2)) = N3.frac (12545384054365827403090960686485487193232161) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12545384054365827403090960686485487193232161 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (12545384054365827403090960686485487193232161 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G037082P05AtanP1 * (q11EdgeS005G037082P05AtanDown ^ 2)) = q11EdgeS005G037082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G037082P05AtanDown ^ 2) 1 q11EdgeS005G037082P05AtanP1 q11EdgeS005G037082P05AtanP2 q11EdgeS005G037082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_0a631d20929067e8 : q11EdgeS005G037082P05AtanP3 = N3.frac (44435077452129316908079256628173156307791285690920505439852879409) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G037082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082P05AtanP3_exact : (q11EdgeS005G037082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G037082P05AtanP3 := by
  have hBridge1 : q11EdgeS005G037082P05AtanP3 = N3.frac (44435077452129316908079256628173156307791285690920505439852879409) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_0a631d20929067e8
  have hBridge2 : q11EdgeS005G037082P05AtanP2 = N3.frac (12545384054365827403090960686485487193232161) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_ae97ffd0c9857c9e
  have hBridge3 : q11EdgeS005G037082P05AtanDown = N3.frac (-59514253463) (549755813888) := by simp only [q11EdgeS005G037082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-59514253463 : Int) * (-59514253463 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3541946365258207492369 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G037082P05AtanDown * q11EdgeS005G037082P05AtanDown) = N3.frac (3541946365258207492369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G037082P05AtanDown ^ 2) = (q11EdgeS005G037082P05AtanDown * q11EdgeS005G037082P05AtanDown) := pow_two q11EdgeS005G037082P05AtanDown
  have hBridge10 : (q11EdgeS005G037082P05AtanDown ^ 2) = N3.frac (3541946365258207492369) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12545384054365827403090960686485487193232161 : Int) * (3541946365258207492369 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (44435077452129316908079256628173156307791285690920505439852879409 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G037082P05AtanP2 * (q11EdgeS005G037082P05AtanDown ^ 2)) = N3.frac (44435077452129316908079256628173156307791285690920505439852879409) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (44435077452129316908079256628173156307791285690920505439852879409 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (44435077452129316908079256628173156307791285690920505439852879409 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G037082P05AtanP2 * (q11EdgeS005G037082P05AtanDown ^ 2)) = q11EdgeS005G037082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G037082P05AtanDown ^ 2) 2 q11EdgeS005G037082P05AtanP2 q11EdgeS005G037082P05AtanP3 q11EdgeS005G037082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_cc9d5a8de4f49ba1 : q11EdgeS005G037082P05AtanP4 = N3.frac (157386661071536365454640966704404124905224378459387060361932687658437333633482044729921) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G037082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082P05AtanP4_exact : (q11EdgeS005G037082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G037082P05AtanP4 := by
  have hBridge1 : q11EdgeS005G037082P05AtanP4 = N3.frac (157386661071536365454640966704404124905224378459387060361932687658437333633482044729921) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_cc9d5a8de4f49ba1
  have hBridge2 : q11EdgeS005G037082P05AtanP3 = N3.frac (44435077452129316908079256628173156307791285690920505439852879409) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_0a631d20929067e8
  have hBridge3 : q11EdgeS005G037082P05AtanDown = N3.frac (-59514253463) (549755813888) := by simp only [q11EdgeS005G037082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-59514253463 : Int) * (-59514253463 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3541946365258207492369 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G037082P05AtanDown * q11EdgeS005G037082P05AtanDown) = N3.frac (3541946365258207492369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G037082P05AtanDown ^ 2) = (q11EdgeS005G037082P05AtanDown * q11EdgeS005G037082P05AtanDown) := pow_two q11EdgeS005G037082P05AtanDown
  have hBridge10 : (q11EdgeS005G037082P05AtanDown ^ 2) = N3.frac (3541946365258207492369) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (44435077452129316908079256628173156307791285690920505439852879409 : Int) * (3541946365258207492369 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (157386661071536365454640966704404124905224378459387060361932687658437333633482044729921 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G037082P05AtanP3 * (q11EdgeS005G037082P05AtanDown ^ 2)) = N3.frac (157386661071536365454640966704404124905224378459387060361932687658437333633482044729921) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (157386661071536365454640966704404124905224378459387060361932687658437333633482044729921 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (157386661071536365454640966704404124905224378459387060361932687658437333633482044729921 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G037082P05AtanP3 * (q11EdgeS005G037082P05AtanDown ^ 2)) = q11EdgeS005G037082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G037082P05AtanDown ^ 2) 3 q11EdgeS005G037082P05AtanP3 q11EdgeS005G037082P05AtanP4 q11EdgeS005G037082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_593a5cdb09880b79 : q11EdgeS005G037082P05AtanP5 = N3.frac (557455112122453649674988259844985422325027667953768145126268019791303552270061588926543114794664593273472849) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G037082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082P05AtanP5_exact : (q11EdgeS005G037082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G037082P05AtanP5 := by
  have hBridge1 : q11EdgeS005G037082P05AtanP5 = N3.frac (557455112122453649674988259844985422325027667953768145126268019791303552270061588926543114794664593273472849) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_593a5cdb09880b79
  have hBridge2 : q11EdgeS005G037082P05AtanP4 = N3.frac (157386661071536365454640966704404124905224378459387060361932687658437333633482044729921) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_cc9d5a8de4f49ba1
  have hBridge3 : q11EdgeS005G037082P05AtanDown = N3.frac (-59514253463) (549755813888) := by simp only [q11EdgeS005G037082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-59514253463 : Int) * (-59514253463 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3541946365258207492369 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G037082P05AtanDown * q11EdgeS005G037082P05AtanDown) = N3.frac (3541946365258207492369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G037082P05AtanDown ^ 2) = (q11EdgeS005G037082P05AtanDown * q11EdgeS005G037082P05AtanDown) := pow_two q11EdgeS005G037082P05AtanDown
  have hBridge10 : (q11EdgeS005G037082P05AtanDown ^ 2) = N3.frac (3541946365258207492369) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (157386661071536365454640966704404124905224378459387060361932687658437333633482044729921 : Int) * (3541946365258207492369 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (557455112122453649674988259844985422325027667953768145126268019791303552270061588926543114794664593273472849 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G037082P05AtanP4 * (q11EdgeS005G037082P05AtanDown ^ 2)) = N3.frac (557455112122453649674988259844985422325027667953768145126268019791303552270061588926543114794664593273472849) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (557455112122453649674988259844985422325027667953768145126268019791303552270061588926543114794664593273472849 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (557455112122453649674988259844985422325027667953768145126268019791303552270061588926543114794664593273472849 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G037082P05AtanP4 * (q11EdgeS005G037082P05AtanDown ^ 2)) = q11EdgeS005G037082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G037082P05AtanDown ^ 2) 4 q11EdgeS005G037082P05AtanP4 q11EdgeS005G037082P05AtanP5 q11EdgeS005G037082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_74c77b86f8d9f724 : q11EdgeS005G037082P05AtanP6 = N3.frac (1974476108176731225956726588517632310516210259591181893493663932893041809836243896169828157812650373754073457411318614388296189281) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G037082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082P05AtanP6_exact : (q11EdgeS005G037082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G037082P05AtanP6 := by
  have hBridge1 : q11EdgeS005G037082P05AtanP6 = N3.frac (1974476108176731225956726588517632310516210259591181893493663932893041809836243896169828157812650373754073457411318614388296189281) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_74c77b86f8d9f724
  have hBridge2 : q11EdgeS005G037082P05AtanP5 = N3.frac (557455112122453649674988259844985422325027667953768145126268019791303552270061588926543114794664593273472849) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_593a5cdb09880b79
  have hBridge3 : q11EdgeS005G037082P05AtanDown = N3.frac (-59514253463) (549755813888) := by simp only [q11EdgeS005G037082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-59514253463 : Int) * (-59514253463 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3541946365258207492369 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G037082P05AtanDown * q11EdgeS005G037082P05AtanDown) = N3.frac (3541946365258207492369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G037082P05AtanDown ^ 2) = (q11EdgeS005G037082P05AtanDown * q11EdgeS005G037082P05AtanDown) := pow_two q11EdgeS005G037082P05AtanDown
  have hBridge10 : (q11EdgeS005G037082P05AtanDown ^ 2) = N3.frac (3541946365258207492369) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (557455112122453649674988259844985422325027667953768145126268019791303552270061588926543114794664593273472849 : Int) * (3541946365258207492369 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (1974476108176731225956726588517632310516210259591181893493663932893041809836243896169828157812650373754073457411318614388296189281 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G037082P05AtanP5 * (q11EdgeS005G037082P05AtanDown ^ 2)) = N3.frac (1974476108176731225956726588517632310516210259591181893493663932893041809836243896169828157812650373754073457411318614388296189281) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1974476108176731225956726588517632310516210259591181893493663932893041809836243896169828157812650373754073457411318614388296189281 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (1974476108176731225956726588517632310516210259591181893493663932893041809836243896169828157812650373754073457411318614388296189281 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G037082P05AtanP5 * (q11EdgeS005G037082P05AtanDown ^ 2)) = q11EdgeS005G037082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G037082P05AtanDown ^ 2) 5 q11EdgeS005G037082P05AtanP5 q11EdgeS005G037082P05AtanP6 q11EdgeS005G037082P05AtanP5_exact hBridge19
def q11EdgeS005G037082P05AtanSeries : QI := ⟨((-290749864879173010179449517714076206796562118392101093247098936752082133772651437831357588507901151713045151703085668106975833981112960575928876577742065241 : Rat) / (6435 * 2 ^ 507)), ((-290749864876604472198934145342128591427615316323464275823700091379372380226242064961008368755114360668352472708456640485437391371766379782378288802466951591 : Rat) / (6435 * 2 ^ 507))⟩
def q11EdgeS005G037082P05AtanShifted : QI := ⟨((35263830964957494694455580348647074682332086102719092681374756641864225582041556909542118371934664658278870445720276437787673712291608998741664848259545394152562103540471 : Rat) / (613689422607421875 * 2 ^ 507)), ((35263830965202449565242993480720610948652479688649223750824606038920734290805878021077769266446077824270194185146224494377041321059209835698483611517386829689931954005257 : Rat) / (613689422607421875 * 2 ^ 507))⟩
def q11EdgeS005G037082P05AtanPositive : QI := ⟨((368638460093330211741484277513025874419118042317697151770376955182351188738363723900807797622851622920126374348577497157587056325769265600390798126390937391562246473243383 : Rat) / (613689422607421875 * 2 ^ 507)), ((368638460093575166613557351568061548926010632906745300451186307238482839165897880214595561614278568359108044953489113747578887057849906540920878183952536914520158869792009 : Rat) / (613689422607421875 * 2 ^ 507))⟩
def q11EdgeS005G037082P05AtanValue : QI := ⟨((-1576318709231 : Rat) / 1099511627776), ((-1576318709229 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_e0f3a8897b460356 : q11EdgeS005G037082P05AtanSeries.lo = N3.frac (-290749864879173010179449517714076206796562118392101093247098936752082133772651437831357588507901151713045151703085668106975833981112960575928876577742065241) (((6435 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G037082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_cb8888be71f89112 : q11EdgeS005G037082P05AtanSeries.hi = N3.frac (-290749864876604472198934145342128591427615316323464275823700091379372380226242064961008368755114360668352472708456640485437391371766379782378288802466951591) (((6435 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G037082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082P05AtanSeries_exact : atser q11EdgeS005G037082P05AtanRatio = q11EdgeS005G037082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G037082P05AtanRatio q11EdgeS005G037082P05AtanDown q11EdgeS005G037082P05AtanUp q11EdgeS005G037082P05AtanH0 q11EdgeS005G037082P05AtanP6 q11EdgeS005G037082P05AtanSeries
    q11EdgeS005G037082P05AtanDown_exact q11EdgeS005G037082P05AtanUp_exact q11EdgeS005G037082P05AtanH0_exact q11EdgeS005G037082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G037082P05AtanDown = N3.frac (-59514253463) (549755813888) := by simp only [q11EdgeS005G037082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G037082P05AtanUp = N3.frac (-119028506925) (1099511627776) := by simp only [q11EdgeS005G037082P05AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G037082P05AtanH0 = N3.frac (1243413325178992992453218841198185735839324787999522931381000636289823673058581855086323916152650507876099345950293259971) (((495 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_f1fcb9bc6f6540b7
  have hBridge7 : q11EdgeS005G037082P05AtanP6 = N3.frac (1974476108176731225956726588517632310516210259591181893493663932893041809836243896169828157812650373754073457411318614388296189281) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_74c77b86f8d9f724
  have hInt8 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-59514253463 : Int) * 1 < (0 : Int) * 549755813888 := by decide +kernel
  have hBridge11 : q11EdgeS005G037082P05AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (-59514253463 : Int) * (1243413325178992992453218841198185735839324787999522931381000636289823673058581855086323916152650507876099345950293259971 : Int) * (((495 * 2 ^ 429 : Nat) : Int) : Int) = (-74000815793974228795961712285275972498492738475782348461289628490716842005986084970940217290827602124993854274654275673094646029573 : Int) * 549755813888 * ((495 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G037082P05AtanDown * q11EdgeS005G037082P05AtanH0) = N3.frac (-74000815793974228795961712285275972498492738475782348461289628490716842005986084970940217290827602124993854274654275673094646029573) (((495 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G037082P05AtanDown) = N3.frac (59514253463) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-59514253463) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (59514253463 : Int) * (1974476108176731225956726588517632310516210259591181893493663932893041809836243896169828157812650373754073457411318614388296189281 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (117509471558667788980415350858829674772700057759510625969118185886737913139650465760537807877216438011401610573097951861755018109586457730103 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G037082P05AtanDown) * q11EdgeS005G037082P05AtanP6) = N3.frac (117509471558667788980415350858829674772700057759510625969118185886737913139650465760537807877216438011401610573097951861755018109586457730103) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (117509471558667788980415350858829674772700057759510625969118185886737913139650465760537807877216438011401610573097951861755018109586457730103 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (117509471558667788980415350858829674772700057759510625969118185886737913139650465760537807877216438011401610573097951861755018109586457730103 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G037082P05AtanDown) * q11EdgeS005G037082P05AtanP6) / (13 : Rat)) = N3.frac (117509471558667788980415350858829674772700057759510625969118185886737913139650465760537807877216438011401610573097951861755018109586457730103) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((495 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt33 : ((-74000815793974228795961712285275972498492738475782348461289628490716842005986084970940217290827602124993854274654275673094646029573 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (117509471558667788980415350858829674772700057759510625969118185886737913139650465760537807877216438011401610573097951861755018109586457730103 : Int) * ((495 * 2 ^ 429 : Nat) : Int)) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (-290749864879173010179449517714076206796562118392101093247098936752082133772651437831357588507901151713045151703085668106975833981112960575928876577742065241 : Int) * ((495 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G037082P05AtanDown * q11EdgeS005G037082P05AtanH0) - (((-q11EdgeS005G037082P05AtanDown) * q11EdgeS005G037082P05AtanP6) / (13 : Rat))) = N3.frac (-290749864879173010179449517714076206796562118392101093247098936752082133772651437831357588507901151713045151703085668106975833981112960575928876577742065241) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((495 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt36 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt38 : ((-74000815793974228795961712285275972498492738475782348461289628490716842005986084970940217290827602124993854274654275673094646029573 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (117509471558667788980415350858829674772700057759510625969118185886737913139650465760537807877216438011401610573097951861755018109586457730103 : Int) * ((495 * 2 ^ 429 : Nat) : Int)) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (-290749864879056675802606436602985595599211877014076120189917021232372706768623567297349334546798219283246707429454380512508467008769823108000385984589263271 : Int) * ((495 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G037082P05AtanDown * q11EdgeS005G037082P05AtanH0) + (((-q11EdgeS005G037082P05AtanDown) * q11EdgeS005G037082P05AtanP6) / (13 : Rat))) = N3.frac (-290749864879056675802606436602985595599211877014076120189917021232372706768623567297349334546798219283246707429454380512508467008769823108000385984589263271) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-119028506925 : Int) * 549755813888 - (-59514253463 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge44 : (q11EdgeS005G037082P05AtanUp - q11EdgeS005G037082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt48 : ((-290749864879056675802606436602985595599211877014076120189917021232372706768623567297349334546798219283246707429454380512508467008769823108000385984589263271 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 507 : Nat) : Int)) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (-290749864876604472198934145342128591427615316323464275823700091379372380226242064961008368755114360668352472708456640485437391371766379782378288802466951591 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G037082P05AtanDown * q11EdgeS005G037082P05AtanH0) + (((-q11EdgeS005G037082P05AtanDown) * q11EdgeS005G037082P05AtanP6) / (13 : Rat))) + (q11EdgeS005G037082P05AtanUp - q11EdgeS005G037082P05AtanDown)) = N3.frac (-290749864876604472198934145342128591427615316323464275823700091379372380226242064961008368755114360668352472708456640485437391371766379782378288802466951591) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G037082P05AtanSeries.lo = N3.frac (-290749864879173010179449517714076206796562118392101093247098936752082133772651437831357588507901151713045151703085668106975833981112960575928876577742065241) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e0f3a8897b460356
  have hBridge53 : q11EdgeS005G037082P05AtanSeries.hi = N3.frac (-290749864876604472198934145342128591427615316323464275823700091379372380226242064961008368755114360668352472708456640485437391371766379782378288802466951591) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_cb8888be71f89112
  have hInt54 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt56 : (-290749864879173010179449517714076206796562118392101093247098936752082133772651437831357588507901151713045151703085668106975833981112960575928876577742065241 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) = (-290749864879173010179449517714076206796562118392101093247098936752082133772651437831357588507901151713045151703085668106975833981112960575928876577742065241 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G037082P05AtanDown * q11EdgeS005G037082P05AtanH0) - (((-q11EdgeS005G037082P05AtanDown) * q11EdgeS005G037082P05AtanP6) / (13 : Rat))) = q11EdgeS005G037082P05AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt60 : (-290749864876604472198934145342128591427615316323464275823700091379372380226242064961008368755114360668352472708456640485437391371766379782378288802466951591 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) = (-290749864876604472198934145342128591427615316323464275823700091379372380226242064961008368755114360668352472708456640485437391371766379782378288802466951591 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G037082P05AtanDown * q11EdgeS005G037082P05AtanH0) + (((-q11EdgeS005G037082P05AtanDown) * q11EdgeS005G037082P05AtanP6) / (13 : Rat))) + (q11EdgeS005G037082P05AtanUp - q11EdgeS005G037082P05AtanDown)) = q11EdgeS005G037082P05AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_834273df1b673089 : q11EdgeS005G037082P05AtanShifted.lo = N3.frac (35263830964957494694455580348647074682332086102719092681374756641864225582041556909542118371934664658278870445720276437787673712291608998741664848259545394152562103540471) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G037082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9e9ba012541943ff : q11EdgeS005G037082P05AtanShifted.hi = N3.frac (35263830965202449565242993480720610948652479688649223750824606038920734290805878021077769266446077824270194185146224494377041321059209835698483611517386829689931954005257) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G037082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082P05AtanShifted_exact : atanS q11EdgeS005G037082P05AtanReduced = q11EdgeS005G037082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G037082P05AtanReduced q11EdgeS005G037082P05AtanRatio q11EdgeS005G037082P05AtanIndex q11EdgeS005G037082P05AtanSeries q11EdgeS005G037082P05AtanShifted
    q11EdgeS005G037082P05AtanIndex_exact q11EdgeS005G037082P05AtanRatio_exact q11EdgeS005G037082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G037082P05AtanSeries.lo = N3.frac (-290749864879173010179449517714076206796562118392101093247098936752082133772651437831357588507901151713045151703085668106975833981112960575928876577742065241) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e0f3a8897b460356
  have hBridge9 : q11EdgeS005G037082P05AtanSeries.hi = N3.frac (-290749864876604472198934145342128591427615316323464275823700091379372380226242064961008368755114360668352472708456640485437391371766379782378288802466951591) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_cb8888be71f89112
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt12 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt13 : ((244978663126864154172 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) + (-290749864879173010179449517714076206796562118392101093247098936752082133772651437831357588507901151713045151703085668106975833981112960575928876577742065241 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) = (35263830964957494694455580348647074682332086102719092681374756641864225582041556909542118371934664658278870445720276437787673712291608998741664848259545394152562103540471 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G037082P05AtanSeries.lo) = N3.frac (35263830964957494694455580348647074682332086102719092681374756641864225582041556909542118371934664658278870445720276437787673712291608998741664848259545394152562103540471) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt17 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt18 : ((244978663126864154174 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) + (-290749864876604472198934145342128591427615316323464275823700091379372380226242064961008368755114360668352472708456640485437391371766379782378288802466951591 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) = (35263830965202449565242993480720610948652479688649223750824606038920734290805878021077769266446077824270194185146224494377041321059209835698483611517386829689931954005257 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G037082P05AtanSeries.hi) = N3.frac (35263830965202449565242993480720610948652479688649223750824606038920734290805878021077769266446077824270194185146224494377041321059209835698483611517386829689931954005257) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G037082P05AtanShifted.lo = N3.frac (35263830964957494694455580348647074682332086102719092681374756641864225582041556909542118371934664658278870445720276437787673712291608998741664848259545394152562103540471) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_834273df1b673089
  have hBridge21 : q11EdgeS005G037082P05AtanShifted.hi = N3.frac (35263830965202449565242993480720610948652479688649223750824606038920734290805878021077769266446077824270194185146224494377041321059209835698483611517386829689931954005257) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9e9ba012541943ff
  have hInt22 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt23 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt24 : (35263830964957494694455580348647074682332086102719092681374756641864225582041556909542118371934664658278870445720276437787673712291608998741664848259545394152562103540471 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) = (35263830964957494694455580348647074682332086102719092681374756641864225582041556909542118371934664658278870445720276437787673712291608998741664848259545394152562103540471 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G037082P05AtanSeries.lo) = q11EdgeS005G037082P05AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt27 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt28 : (35263830965202449565242993480720610948652479688649223750824606038920734290805878021077769266446077824270194185146224494377041321059209835698483611517386829689931954005257 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) = (35263830965202449565242993480720610948652479688649223750824606038920734290805878021077769266446077824270194185146224494377041321059209835698483611517386829689931954005257 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G037082P05AtanSeries.hi) = q11EdgeS005G037082P05AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G037082P05AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_47bb17999c8a630f : q11EdgeS005G037082P05AtanPositive.lo = N3.frac (368638460093330211741484277513025874419118042317697151770376955182351188738363723900807797622851622920126374348577497157587056325769265600390798126390937391562246473243383) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G037082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_acb19e41ac7124cc : q11EdgeS005G037082P05AtanPositive.hi = N3.frac (368638460093575166613557351568061548926010632906745300451186307238482839165897880214595561614278568359108044953489113747578887057849906540920878183952536914520158869792009) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G037082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082P05AtanPositive_exact : atanP q11EdgeS005G037082P05AtanMagnitude = q11EdgeS005G037082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G037082P05AtanMagnitude q11EdgeS005G037082P05AtanReduced q11EdgeS005G037082P05AtanShifted q11EdgeS005G037082P05AtanPositive
    q11EdgeS005G037082P05AtanReduced_exact q11EdgeS005G037082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G037082P05AtanMagnitude = N3.frac (422009532860588947363) (58241169106875000000) := by simp only [q11EdgeS005G037082P05AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (58241169106875000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 58241169106875000000 < (422009532860588947363 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G037082P05AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G037082P05AtanShifted.lo = N3.frac (35263830964957494694455580348647074682332086102719092681374756641864225582041556909542118371934664658278870445720276437787673712291608998741664848259545394152562103540471) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_834273df1b673089
  have hBridge24 : q11EdgeS005G037082P05AtanShifted.hi = N3.frac (35263830965202449565242993480720610948652479688649223750824606038920734290805878021077769266446077824270194185146224494377041321059209835698483611517386829689931954005257) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9e9ba012541943ff
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt32 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt33 : ((157079632679489661923 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) - (35263830965202449565242993480720610948652479688649223750824606038920734290805878021077769266446077824270194185146224494377041321059209835698483611517386829689931954005257 : Int) * 100000000000000000000) * (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) = (368638460093330211741484277513025874419118042317697151770376955182351188738363723900807797622851622920126374348577497157587056325769265600390798126390937391562246473243383 : Int) * 100000000000000000000 * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G037082P05AtanShifted.hi) = N3.frac (368638460093330211741484277513025874419118042317697151770376955182351188738363723900807797622851622920126374348577497157587056325769265600390798126390937391562246473243383) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt42 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt43 : ((314159265358979323847 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) - (35263830964957494694455580348647074682332086102719092681374756641864225582041556909542118371934664658278870445720276437787673712291608998741664848259545394152562103540471 : Int) * 200000000000000000000) * (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) = (368638460093575166613557351568061548926010632906745300451186307238482839165897880214595561614278568359108044953489113747578887057849906540920878183952536914520158869792009 : Int) * 200000000000000000000 * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G037082P05AtanShifted.lo) = N3.frac (368638460093575166613557351568061548926010632906745300451186307238482839165897880214595561614278568359108044953489113747578887057849906540920878183952536914520158869792009) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G037082P05AtanPositive.lo = N3.frac (368638460093330211741484277513025874419118042317697151770376955182351188738363723900807797622851622920126374348577497157587056325769265600390798126390937391562246473243383) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_47bb17999c8a630f
  have hBridge46 : q11EdgeS005G037082P05AtanPositive.hi = N3.frac (368638460093575166613557351568061548926010632906745300451186307238482839165897880214595561614278568359108044953489113747578887057849906540920878183952536914520158869792009) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_acb19e41ac7124cc
  have hInt47 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt48 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt49 : (368638460093330211741484277513025874419118042317697151770376955182351188738363723900807797622851622920126374348577497157587056325769265600390798126390937391562246473243383 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) = (368638460093330211741484277513025874419118042317697151770376955182351188738363723900807797622851622920126374348577497157587056325769265600390798126390937391562246473243383 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G037082P05AtanShifted.hi) = q11EdgeS005G037082P05AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt52 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt53 : (368638460093575166613557351568061548926010632906745300451186307238482839165897880214595561614278568359108044953489113747578887057849906540920878183952536914520158869792009 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) = (368638460093575166613557351568061548926010632906745300451186307238482839165897880214595561614278568359108044953489113747578887057849906540920878183952536914520158869792009 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G037082P05AtanShifted.lo) = q11EdgeS005G037082P05AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G037082P05AtanValue_exact : atanI q11EdgeS005G037082P05AtanArgument = q11EdgeS005G037082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G037082P05AtanArgument q11EdgeS005G037082P05AtanMagnitude q11EdgeS005G037082P05AtanPositive q11EdgeS005G037082P05AtanValue
    q11EdgeS005G037082P05AtanMagnitude_exact q11EdgeS005G037082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G037082P05AtanArgument = N3.frac (-422009532860588947363) (58241169106875000000) := by simp only [q11EdgeS005G037082P05AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (58241169106875000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-422009532860588947363 : Int) * 1 < (0 : Int) * 58241169106875000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G037082P05AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G037082P05AtanPositive.lo = N3.frac (368638460093330211741484277513025874419118042317697151770376955182351188738363723900807797622851622920126374348577497157587056325769265600390798126390937391562246473243383) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_47bb17999c8a630f
  have hBridge10 : q11EdgeS005G037082P05AtanPositive.hi = N3.frac (368638460093575166613557351568061548926010632906745300451186307238482839165897880214595561614278568359108044953489113747578887057849906540920878183952536914520158869792009) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_acb19e41ac7124cc
  have hBridge11 : (-q11EdgeS005G037082P05AtanPositive.hi) = N3.frac (-368638460093575166613557351568061548926010632906745300451186307238482839165897880214595561614278568359108044953489113747578887057849906540920878183952536914520158869792009) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (368638460093575166613557351568061548926010632906745300451186307238482839165897880214595561614278568359108044953489113747578887057849906540920878183952536914520158869792009) (((613689422607421875 * 2 ^ 507 : Nat) : Int)))
  have hInt12 : 0 < ((613689422607421875 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt13 : (-1576318709231 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) ≤ (-368638460093575166613557351568061548926010632906745300451186307238482839165897880214595561614278568359108044953489113747578887057849906540920878183952536914520158869792009 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 157927369827333791637140986953591358708412764611042336500630314485983615755588961046830359982920013109834415732277168451462019547992577258339917176619551108863749852758016 rfl
  have hInt14 : (-368638460093575166613557351568061548926010632906745300451186307238482839165897880214595561614278568359108044953489113747578887057849906540920878183952536914520158869792009 : Int) * 1099511627776 < ((-1576318709231 : Int)+1) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 99204814765093856477298413670012163563487767203986007253336725964439003627517493551239013114213693570658208930330852263190239312759040225768592040148448891136250147241983 rfl
  have hBridge15 : (rdn (-q11EdgeS005G037082P05AtanPositive.hi)) = N3.frac (-1576318709231) 1099511627776 := root129_rdn_cert (-1576318709231 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G037082P05AtanPositive.lo) = N3.frac (-368638460093330211741484277513025874419118042317697151770376955182351188738363723900807797622851622920126374348577497157587056325769265600390798126390937391562246473243383) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (368638460093330211741484277513025874419118042317697151770376955182351188738363723900807797622851622920126374348577497157587056325769265600390798126390937391562246473243383) (((613689422607421875 * 2 ^ 507 : Nat) : Int)))
  have hInt17 : 0 < ((613689422607421875 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt18 : ((-1576318709229 : Int)-1) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) < (-368638460093330211741484277513025874419118042317697151770376955182351188738363723900807797622851622920126374348577497157587056325769265600390798126390937391562246473243383 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 170125915359633641395169073153566246594380867271971725107826757367047534784094724853920675488061837063563928543193346509057024506856896155381476837530892576852727448993791 rfl
  have hInt19 : (-368638460093330211741484277513025874419118042317697151770376955182351188738363723900807797622851622920126374348577497157587056325769265600390798126390937391562246473243383 : Int) * 1099511627776 ≤ (-1576318709229 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 87006269232794006719270327470037275677519664543056618646140283083375084599011729744148697609071869616928696119414674205595234353894721328727032379237107423147272551006208 rfl
  have hBridge20 : (rup (-q11EdgeS005G037082P05AtanPositive.lo)) = N3.frac (-1576318709229) 1099511627776 := root129_rup_cert (-1576318709229 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G037082P05AtanValue.lo = N3.frac (-1576318709231) (1099511627776) := by simp only [q11EdgeS005G037082P05AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G037082P05AtanValue.hi = N3.frac (-1576318709229) (1099511627776) := by simp only [q11EdgeS005G037082P05AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-1576318709231 : Int) * 1099511627776 = (-1576318709231 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G037082P05AtanPositive.hi)) = q11EdgeS005G037082P05AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-1576318709229 : Int) * 1099511627776 = (-1576318709229 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G037082P05AtanPositive.lo)) = q11EdgeS005G037082P05AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G037082P05 : EV := ⟨⟨((867907438113 : Rat) / 1099511627776), ((216976859529 : Rat) / 274877906944)⟩, ⟨((27377915307 : Rat) / 1099511627776), ((6844478827 : Rat) / 274877906944)⟩, ⟨((-1576318709231 : Rat) / 1099511627776), ((-1576318709229 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G037082P05AtU_exact : edge q11EdgeS005G037082P05U q11EdgeS005G037082Y = q11EdgeS005G037082P05 := by
  refine q11Edge082_exact q11EdgeS005G037082P05U q11EdgeS005G037082Y q11EdgeS005G037082P05LogArgument q11EdgeS005G037082P05AtanArgument q11EdgeS005G037082P05LogValue q11EdgeS005G037082P05AtanValue q11EdgeS005G037082P05
    q11EdgeS005G037082P05LogArgument_exact q11EdgeS005G037082P05AtanArgument_exact q11EdgeS005G037082P05LogValue_exact q11EdgeS005G037082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G037082P05U = N3.frac (-422009532860588947363) (415532793952974002500) := by simp only [q11EdgeS005G037082P05U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (415532793952974002500 : Int) := by decide +kernel
  have hInt17 : 0 < (1 : Int) := by decide +kernel
  have hInt18 : (-422009532860588947363 : Int) * 1 < (0 : Int) * 415532793952974002500 := by decide +kernel
  have hBridge19 : q11EdgeS005G037082P05U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (166213117581189601 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 166213117581189601 ≤ (23296467642750000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G037082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G037082P05LogValue.lo = N3.frac (27377915307) (549755813888) := by simp only [q11EdgeS005G037082P05LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G037082P05LogValue.hi = N3.frac (6844478827) (137438953472) := by simp only [q11EdgeS005G037082P05LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (27377915307 : Int) * (1099511627776 : Int) = (27377915307 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082P05LogValue.lo) = N3.frac (27377915307) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (6844478827 : Int) * (274877906944 : Int) = (6844478827 : Int) * 2 * 137438953472 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082P05LogValue.hi) = N3.frac (6844478827) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G037082P05AtanValue.lo = N3.frac (-1576318709231) (1099511627776) := by simp only [q11EdgeS005G037082P05AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G037082P05AtanValue.hi = N3.frac (-1576318709229) (1099511627776) := by simp only [q11EdgeS005G037082P05AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((6844478827 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-268033428117 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082P05LogValue.hi) - (1 : Rat)) = N3.frac (-268033428117) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (415532793952974002500 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (8786214205260454905480478720000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-422009532860588947363 : Int) * (-268033428117 : Int) * (8786214205260454905480478720000 : Int) = (8700973983898262846561950554267 : Int) * 415532793952974002500 * 274877906944 := by decide +kernel
  have hBridge47 : (q11EdgeS005G037082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082P05LogValue.hi) - (1 : Rat))) = N3.frac (8700973983898262846561950554267) (8786214205260454905480478720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (166213117581189601 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (11422078466838591377124622336 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (23296467642750000 : Int) * (-1576318709231 : Int) * (11422078466838591377124622336 : Int) = (-2295166112766339827201578125 : Int) * 166213117581189601 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G037082Y * q11EdgeS005G037082P05AtanValue.lo) = N3.frac (-2295166112766339827201578125) (11422078466838591377124622336) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (8786214205260454905480478720000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (11422078466838591377124622336 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (114220784668385913771246223360000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((8700973983898262846561950554267 : Int) * 11422078466838591377124622336 + (-2295166112766339827201578125 : Int) * 8786214205260454905480478720000) * (114220784668385913771246223360000 : Int) = (90161000663014018733289575955471 : Int) * 8786214205260454905480478720000 * 11422078466838591377124622336 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G037082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS005G037082Y * q11EdgeS005G037082P05AtanValue.lo)) = N3.frac (90161000663014018733289575955471) (114220784668385913771246223360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((27377915307 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-1072133712469 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082P05LogValue.lo) - (1 : Rat)) = N3.frac (-1072133712469) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (415532793952974002500 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (456883138673543655084984893440000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-422009532860588947363 : Int) * (-1072133712469 : Int) * (456883138673543655084984893440000 : Int) = (452450647163131677554082017769247 : Int) * 415532793952974002500 * 1099511627776 := by decide +kernel
  have hBridge67 : (q11EdgeS005G037082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082P05LogValue.lo) - (1 : Rat))) = N3.frac (452450647163131677554082017769247) (456883138673543655084984893440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (166213117581189601 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (11422078466838591377124622336 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (23296467642750000 : Int) * (-1576318709229 : Int) * (11422078466838591377124622336 : Int) = (-2295166112763427768746234375 : Int) * 166213117581189601 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G037082Y * q11EdgeS005G037082P05AtanValue.hi) = N3.frac (-2295166112763427768746234375) (11422078466838591377124622336) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (456883138673543655084984893440000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (11422078466838591377124622336 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (456883138673543655084984893440000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((452450647163131677554082017769247 : Int) * 11422078466838591377124622336 + (-2295166112763427768746234375 : Int) * 456883138673543655084984893440000) * (456883138673543655084984893440000 : Int) = (360644002652594566804232642769247 : Int) * 456883138673543655084984893440000 * 11422078466838591377124622336 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G037082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS005G037082Y * q11EdgeS005G037082P05AtanValue.hi)) = N3.frac (360644002652594566804232642769247) (456883138673543655084984893440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (114220784668385913771246223360000 : Nat) := by decide +kernel
  have hInt79 : (867907438113 : Int) * 114220784668385913771246223360000 ≤ (90161000663014018733289575955471 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (90161000663014018733289575955471 : Int) * 1099511627776 < ((867907438113 : Int)+1) * 114220784668385913771246223360000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G037082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS005G037082Y * q11EdgeS005G037082P05AtanValue.lo))) = N3.frac (867907438113) 1099511627776 := root129_rdn_cert (867907438113 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (456883138673543655084984893440000 : Nat) := by decide +kernel
  have hInt83 : ((867907438116 : Int)-1) * 456883138673543655084984893440000 < (360644002652594566804232642769247 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (360644002652594566804232642769247 : Int) * 1099511627776 ≤ (867907438116 : Int) * 456883138673543655084984893440000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G037082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS005G037082Y * q11EdgeS005G037082P05AtanValue.hi))) = N3.frac (867907438116) 1099511627776 := root129_rup_cert (867907438116 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G037082P05.g.lo = N3.frac (867907438113) (1099511627776) := by simp only [q11EdgeS005G037082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (867907438113 : Int) * 1099511627776 = (867907438113 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G037082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS005G037082Y * q11EdgeS005G037082P05AtanValue.lo))) = q11EdgeS005G037082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G037082P05.g.hi = N3.frac (216976859529) (274877906944) := by simp only [q11EdgeS005G037082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (867907438116 : Int) * 274877906944 = (216976859529 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G037082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS005G037082Y * q11EdgeS005G037082P05AtanValue.hi))) = q11EdgeS005G037082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G037082P05.l.lo = N3.frac (27377915307) (1099511627776) := by simp only [q11EdgeS005G037082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (27377915307 : Int) * 1099511627776 = (27377915307 : Int) * 1099511627776 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082P05LogValue.lo) = q11EdgeS005G037082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G037082P05.l.hi = N3.frac (6844478827) (274877906944) := by simp only [q11EdgeS005G037082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (6844478827 : Int) * 274877906944 = (6844478827 : Int) * 274877906944 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082P05LogValue.hi) = q11EdgeS005G037082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G037082P05.a.lo = N3.frac (-1576318709231) (1099511627776) := by simp only [q11EdgeS005G037082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-1576318709231 : Int) * 1099511627776 = (-1576318709231 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G037082P05AtanValue.lo = q11EdgeS005G037082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G037082P05.a.hi = N3.frac (-1576318709229) (1099511627776) := by simp only [q11EdgeS005G037082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-1576318709229 : Int) * 1099511627776 = (-1576318709229 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G037082P05AtanValue.hi = q11EdgeS005G037082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G037082P05_exact : edge (q11EdgeS005G037082X - pinnedEdge 5) q11EdgeS005G037082Y = q11EdgeS005G037082P05 := by
  rw [q11EdgeS005G037082P05U_exact]
  exact q11EdgeS005G037082P05AtU_exact

end Li2Lean.P0.Q11Data
end
