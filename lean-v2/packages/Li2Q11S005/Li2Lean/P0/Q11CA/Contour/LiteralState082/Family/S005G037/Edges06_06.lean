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

def q11EdgeS005G037082P06U : Rat := ((-947902264209421395351 : Rat) / 831065587905948005000)
def q11EdgeS005G037082P06LogArgument : Rat := ((912086837609090169151050332658759844413201 : Rat) / 690670011401458990954349657763480025000000)
def q11EdgeS005G037082P06AtanArgument : Rat := ((-315967421403140465117 : Rat) / 38827446071250000000)
theorem q11EdgeS005G037082P06U_exact : q11EdgeS005G037082X - pinnedEdge 6 = q11EdgeS005G037082P06U := by
  have hBridge1 : q11EdgeS005G037082X = N3.frac (-116836676303473390351) (831065587905948005000) := by simp only [q11EdgeS005G037082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (831065587905948005000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (831065587905948005000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((-116836676303473390351 : Int) * 32 - (32 : Int) * 831065587905948005000) * (831065587905948005000 : Int) = (-947902264209421395351 : Int) * 831065587905948005000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G037082X - pinnedEdge 6) = N3.frac (-947902264209421395351) (831065587905948005000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G037082P06U = N3.frac (-947902264209421395351) (831065587905948005000) := by simp only [q11EdgeS005G037082P06U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (831065587905948005000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (831065587905948005000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-947902264209421395351 : Int) * 831065587905948005000 = (-947902264209421395351 : Int) * 831065587905948005000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G037082X - pinnedEdge 6) = q11EdgeS005G037082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G037082P06LogArgument_exact : q11EdgeS005G037082P06U ^ 2 + q11EdgeS005G037082Y ^ 2 = q11EdgeS005G037082P06LogArgument := by
  have hBridge1 : q11EdgeS005G037082P06U = N3.frac (-947902264209421395351) (831065587905948005000) := by simp only [q11EdgeS005G037082P06U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (831065587905948005000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (831065587905948005000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (690670011401458990954349657763480025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-947902264209421395351 : Int) * (-947902264209421395351 : Int) * (690670011401458990954349657763480025000000 : Int) = (898518702493347725610361270158759844413201 : Int) * 831065587905948005000 * 831065587905948005000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G037082P06U * q11EdgeS005G037082P06U) = N3.frac (898518702493347725610361270158759844413201) (690670011401458990954349657763480025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082P06U ^ 2) = (q11EdgeS005G037082P06U * q11EdgeS005G037082P06U) := pow_two q11EdgeS005G037082P06U
  have hBridge8 : (q11EdgeS005G037082P06U ^ 2) = N3.frac (898518702493347725610361270158759844413201) (690670011401458990954349657763480025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((898518702493347725610361270158759844413201 : Int) * 27626800456058359638173986310539201 + (542725404629697741627562500000000 : Int) * 690670011401458990954349657763480025000000) * (690670011401458990954349657763480025000000 : Int) = (912086837609090169151050332658759844413201 : Int) * 690670011401458990954349657763480025000000 * 27626800456058359638173986310539201 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G037082P06U ^ 2) + (q11EdgeS005G037082Y ^ 2)) = N3.frac (912086837609090169151050332658759844413201) (690670011401458990954349657763480025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G037082P06LogArgument = N3.frac (912086837609090169151050332658759844413201) (690670011401458990954349657763480025000000) := by simp only [q11EdgeS005G037082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (690670011401458990954349657763480025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (690670011401458990954349657763480025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (912086837609090169151050332658759844413201 : Int) * 690670011401458990954349657763480025000000 = (912086837609090169151050332658759844413201 : Int) * 690670011401458990954349657763480025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G037082P06U ^ 2) + (q11EdgeS005G037082Y ^ 2)) = q11EdgeS005G037082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G037082P06AtanArgument_exact : q11EdgeS005G037082P06U / q11EdgeS005G037082Y = q11EdgeS005G037082P06AtanArgument := by
  have hBridge1 : q11EdgeS005G037082P06U = N3.frac (-947902264209421395351) (831065587905948005000) := by simp only [q11EdgeS005G037082P06U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G037082Y = N3.frac (23296467642750000) (166213117581189601) := by simp only [q11EdgeS005G037082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (831065587905948005000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (166213117581189601 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (38827446071250000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (23296467642750000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-947902264209421395351 : Int) * 166213117581189601 * (38827446071250000000 : Int) = (-315967421403140465117 : Int) * 831065587905948005000 * (23296467642750000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G037082P06U / q11EdgeS005G037082Y) = N3.frac (-315967421403140465117) (38827446071250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G037082P06AtanArgument = N3.frac (-315967421403140465117) (38827446071250000000) := by simp only [q11EdgeS005G037082P06AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (38827446071250000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (38827446071250000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-315967421403140465117 : Int) * 38827446071250000000 = (-315967421403140465117 : Int) * 38827446071250000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G037082P06U / q11EdgeS005G037082Y) = q11EdgeS005G037082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G037082P06LogK : Int := 0
def q11EdgeS005G037082P06LogDown : Rat := ((1451995984967 : Rat) / 1099511627776)
def q11EdgeS005G037082P06LogUp : Rat := ((181499498121 : Rat) / 137438953472)
def q11EdgeS005G037082P06LogY : Rat := ((352484357191 : Rat) / 2551507612743)
theorem q11EdgeS005G037082P06LogK_exact : logRed q11EdgeS005G037082P06LogArgument = q11EdgeS005G037082P06LogK := by
  have hBridge1 : q11EdgeS005G037082P06LogArgument = N3.frac (912086837609090169151050332658759844413201) (690670011401458990954349657763480025000000) := by simp only [q11EdgeS005G037082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (690670011401458990954349657763480025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-69894065251421552788428969375370128173199 : Int) * 912086837609090169151050332658759844413201 + (92300890281100477065060922559598202294090 : Int) * 690670011401458990954349657763480025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G037082P06LogArgument.num = (912086837609090169151050332658759844413201 : Int) ∧ q11EdgeS005G037082P06LogArgument.den = (690670011401458990954349657763480025000000 : Nat) := N3.canonical hInt2 (-69894065251421552788428969375370128173199) (92300890281100477065060922559598202294090) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 139 ≤ 912086837609090169151050332658759844413201 := by decide +kernel
  have hInt6 : (912086837609090169151050332658759844413201 : Nat) < 2 ^ (139 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 912086837609090169151050332658759844413201 = 139 := N3.log2 hInt5 hInt6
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
  have hInt21 : (912086837609090169151050332658759844413201 : Int) * 1 * (1381340022802917981908699315526960050000000 : Int) = (912086837609090169151050332658759844413201 : Int) * 690670011401458990954349657763480025000000 * (2 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G037082P06LogArgument / pow2z (1 : Int)) = N3.frac (912086837609090169151050332658759844413201) (1381340022802917981908699315526960050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (912086837609090169151050332658759844413201 : Int) * 3 ≤ (4 : Int) * 1381340022802917981908699315526960050000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G037082P06LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (1381340022802917981908699315526960050000000 : Int) := by decide +kernel
  have hInt44 : 0 < (3 : Int) := by decide +kernel
  have hInt45 : (912086837609090169151050332658759844413201 : Int) * 3 < (2 : Int) * 1381340022802917981908699315526960050000000 := by decide +kernel
  have hBridge46 : (q11EdgeS005G037082P06LogArgument / pow2z (1 : Int)) < ((2 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge38] using N3.lt hInt43 hInt44 hInt45
  have hInt47 : (139 : Int) - 138 = 1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G037082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G037082P06LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 912086837609090169151050332658759844413201 : Int) - (Nat.log2 690670011401458990954349657763480025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_lower q11EdgeS005G037082P06LogArgument 1 he hBridge42 hBridge46
theorem q11EdgeS005G037082P06LogDown_exact : rdn (q11EdgeS005G037082P06LogArgument / pow2z q11EdgeS005G037082P06LogK) = q11EdgeS005G037082P06LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G037082P06LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G037082P06LogK]
  have hBridge8 : pow2z q11EdgeS005G037082P06LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G037082P06LogArgument = N3.frac (912086837609090169151050332658759844413201) (690670011401458990954349657763480025000000) := by simp only [q11EdgeS005G037082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (690670011401458990954349657763480025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (690670011401458990954349657763480025000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (912086837609090169151050332658759844413201 : Int) * 1 * (690670011401458990954349657763480025000000 : Int) = (912086837609090169151050332658759844413201 : Int) * 690670011401458990954349657763480025000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G037082P06LogArgument / pow2z q11EdgeS005G037082P06LogK) = N3.frac (912086837609090169151050332658759844413201) (690670011401458990954349657763480025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (690670011401458990954349657763480025000000 : Nat) := by decide +kernel
  have hInt17 : (1451995984967 : Int) * 690670011401458990954349657763480025000000 ≤ (912086837609090169151050332658759844413201 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (912086837609090169151050332658759844413201 : Int) * 1099511627776 < ((1451995984967 : Int)+1) * 690670011401458990954349657763480025000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G037082P06LogArgument / pow2z q11EdgeS005G037082P06LogK)) = N3.frac (1451995984967) 1099511627776 := root129_rdn_cert (1451995984967 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G037082P06LogDown = N3.frac (1451995984967) (1099511627776) := by simp only [q11EdgeS005G037082P06LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1451995984967 : Int) * 1099511627776 = (1451995984967 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G037082P06LogArgument / pow2z q11EdgeS005G037082P06LogK)) = q11EdgeS005G037082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G037082P06LogUp_exact : rup (q11EdgeS005G037082P06LogArgument / pow2z q11EdgeS005G037082P06LogK) = q11EdgeS005G037082P06LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G037082P06LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G037082P06LogK]
  have hBridge8 : pow2z q11EdgeS005G037082P06LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G037082P06LogArgument = N3.frac (912086837609090169151050332658759844413201) (690670011401458990954349657763480025000000) := by simp only [q11EdgeS005G037082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (690670011401458990954349657763480025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (690670011401458990954349657763480025000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (912086837609090169151050332658759844413201 : Int) * 1 * (690670011401458990954349657763480025000000 : Int) = (912086837609090169151050332658759844413201 : Int) * 690670011401458990954349657763480025000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G037082P06LogArgument / pow2z q11EdgeS005G037082P06LogK) = N3.frac (912086837609090169151050332658759844413201) (690670011401458990954349657763480025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (690670011401458990954349657763480025000000 : Nat) := by decide +kernel
  have hInt17 : ((1451995984968 : Int)-1) * 690670011401458990954349657763480025000000 < (912086837609090169151050332658759844413201 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (912086837609090169151050332658759844413201 : Int) * 1099511627776 ≤ (1451995984968 : Int) * 690670011401458990954349657763480025000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G037082P06LogArgument / pow2z q11EdgeS005G037082P06LogK)) = N3.frac (1451995984968) 1099511627776 := root129_rup_cert (1451995984968 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G037082P06LogUp = N3.frac (181499498121) (137438953472) := by simp only [q11EdgeS005G037082P06LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1451995984968 : Int) * 137438953472 = (181499498121 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G037082P06LogArgument / pow2z q11EdgeS005G037082P06LogK)) = q11EdgeS005G037082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G037082P06LogY_exact : logCoordinate q11EdgeS005G037082P06LogDown = q11EdgeS005G037082P06LogY := by
  have hBridge1 : q11EdgeS005G037082P06LogDown = N3.frac (1451995984967) (1099511627776) := by simp only [q11EdgeS005G037082P06LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1451995984967 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (352484357191 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G037082P06LogDown - (1 : Rat)) = N3.frac (352484357191) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((1451995984967 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2551507612743 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G037082P06LogDown + (1 : Rat)) = N3.frac (2551507612743) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2551507612743 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2551507612743 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (352484357191 : Int) * 1099511627776 * (2551507612743 : Int) = (352484357191 : Int) * 1099511627776 * (2551507612743 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G037082P06LogDown - (1 : Rat)) / (q11EdgeS005G037082P06LogDown + (1 : Rat))) = N3.frac (352484357191) (2551507612743) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G037082P06LogDown = ((q11EdgeS005G037082P06LogDown - (1 : Rat)) / (q11EdgeS005G037082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G037082P06LogDown = N3.frac (352484357191) (2551507612743) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G037082P06LogY = N3.frac (352484357191) (2551507612743) := by simp only [q11EdgeS005G037082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2551507612743 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2551507612743 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (352484357191 : Int) * 2551507612743 = (352484357191 : Int) * 2551507612743 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G037082P06LogDown = q11EdgeS005G037082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G037082P06LogH0 : Rat := ((503469099898484847739810268697679666221269559538698833074339351067376189670917204719566242594124215249692187023018122621124332 : Rat) / 500249777900701672856624768854376865346458352275462622107051045770929298071605460251273355312739886699712310086090993898018985)
def q11EdgeS005G037082P06LogH1 : Rat := ((25911032587762093962401491733072228492765916938217875116858421075985333394580000918913757414102913587 : Rat) / 76841028224683503438406226215092473288220316036978311382865585221803207422831178318392362068496454265)
def q11EdgeS005G037082P06LogH2 : Rat := ((2393303403760490867104509928252783153864589558344396231555923057491851538272 : Rat) / 11803190884771654847174715287927124196757972320842931727768777679641630534985)
def q11EdgeS005G037082P06LogH3 : Rat := ((52581863935566122076922406180470203349293309125855 : Rat) / 362606587342892102645743494817957600307607440827653)
def q11EdgeS005G037082P06LogH4 : Rat := ((897905050312586218228628 : Rat) / 7956900230748923490647171)
def q11EdgeS005G037082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G037082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G037082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G037082P06LogP1 : Rat := ((124245222064352473410481 : Rat) / 6510191097885482855984049)
def q11EdgeS005G037082P06LogP2 : Rat := ((15436875205820258694409858777610664107520651361 : Rat) / 42382588130987388620931057835865174061928142434401)
def q11EdgeS005G037082P06LogP3 : Rat := ((1917957987926834834807844674658216888666391705315741969170350244314641 : Rat) / 275918747955701022401486850886608098106030521785938663766023374329284869649)
def q11EdgeS005G037082P06LogP4 : Rat := ((238297116120068254228515266469054305897400697820340445954711697058339684640117877093711152321 : Rat) / 1796283776680913067391314379054109765179176219046246240118935758431763290403845726923457814588228801)
def q11EdgeS005G037082P06LogP5 : Rat := ((29607278109632667730685313623316209945791256574923214538957709988109871373188431846512889417249051968839687348876401 : Rat) / 11694150652224194949895124466725692956150974468777048308995998472567178396479088681198597916401711637136131924090438818395249)
def q11EdgeS005G037082P06LogP6 : Rat := ((3678562843452352717958085419045571880113869431221618900478587756906867836470812134807773466960380644321986749053900815474315878343806958881 : Rat) / 76131155473441667128638809886464762603915651811529550490616873634880728053652526885752468171343943418302178657606268672952368393782876831758921383201)
theorem q11EdgeS005G037082P06LogH6_exact : hsum (q11EdgeS005G037082P06LogY ^ 2) 6 0 = q11EdgeS005G037082P06LogH6 := by
  have hBridge1 : q11EdgeS005G037082P06LogY = N3.frac (352484357191) (2551507612743) := by simp only [q11EdgeS005G037082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2551507612743 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2551507612743 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6510191097885482855984049 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (352484357191 : Int) * (352484357191 : Int) * (6510191097885482855984049 : Int) = (124245222064352473410481 : Int) * 2551507612743 * 2551507612743 := by decide +kernel
  have hBridge6 : (q11EdgeS005G037082P06LogY * q11EdgeS005G037082P06LogY) = N3.frac (124245222064352473410481) (6510191097885482855984049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082P06LogY ^ 2) = (q11EdgeS005G037082P06LogY * q11EdgeS005G037082P06LogY) := pow_two q11EdgeS005G037082P06LogY
  have hBridge8 : (q11EdgeS005G037082P06LogY ^ 2) = N3.frac (124245222064352473410481) (6510191097885482855984049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G037082P06LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G037082P06LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G037082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G037082P06LogH5_exact : hsum (q11EdgeS005G037082P06LogY ^ 2) 5 1 = q11EdgeS005G037082P06LogH5 := by
  have hBridge1 : q11EdgeS005G037082P06LogY = N3.frac (352484357191) (2551507612743) := by simp only [q11EdgeS005G037082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2551507612743 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2551507612743 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6510191097885482855984049 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (352484357191 : Int) * (352484357191 : Int) * (6510191097885482855984049 : Int) = (124245222064352473410481 : Int) * 2551507612743 * 2551507612743 := by decide +kernel
  have hBridge6 : (q11EdgeS005G037082P06LogY * q11EdgeS005G037082P06LogY) = N3.frac (124245222064352473410481) (6510191097885482855984049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082P06LogY ^ 2) = (q11EdgeS005G037082P06LogY * q11EdgeS005G037082P06LogY) := pow_two q11EdgeS005G037082P06LogY
  have hBridge8 : (q11EdgeS005G037082P06LogY ^ 2) = N3.frac (124245222064352473410481) (6510191097885482855984049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G037082P06LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G037082P06LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G037082P06LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G037082P06LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6510191097885482855984049 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (124245222064352473410481 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 6510191097885482855984049 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G037082P06LogY ^ 2) * q11EdgeS005G037082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G037082P06LogY ^ 2) * q11EdgeS005G037082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G037082P06LogY ^ 2) * q11EdgeS005G037082P06LogH6)) = q11EdgeS005G037082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G037082P06LogY ^ 2) 5 0 q11EdgeS005G037082P06LogH6 q11EdgeS005G037082P06LogH5 q11EdgeS005G037082P06LogH6_exact hBridge32
theorem q11EdgeS005G037082P06LogH4_exact : hsum (q11EdgeS005G037082P06LogY ^ 2) 4 2 = q11EdgeS005G037082P06LogH4 := by
  have hBridge1 : q11EdgeS005G037082P06LogY = N3.frac (352484357191) (2551507612743) := by simp only [q11EdgeS005G037082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2551507612743 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2551507612743 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6510191097885482855984049 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (352484357191 : Int) * (352484357191 : Int) * (6510191097885482855984049 : Int) = (124245222064352473410481 : Int) * 2551507612743 * 2551507612743 := by decide +kernel
  have hBridge6 : (q11EdgeS005G037082P06LogY * q11EdgeS005G037082P06LogY) = N3.frac (124245222064352473410481) (6510191097885482855984049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082P06LogY ^ 2) = (q11EdgeS005G037082P06LogY * q11EdgeS005G037082P06LogY) := pow_two q11EdgeS005G037082P06LogY
  have hBridge8 : (q11EdgeS005G037082P06LogY ^ 2) = N3.frac (124245222064352473410481) (6510191097885482855984049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G037082P06LogH4 = N3.frac (897905050312586218228628) (7956900230748923490647171) := by simp only [q11EdgeS005G037082P06LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G037082P06LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G037082P06LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6510191097885482855984049 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (71612102076740311415824539 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (124245222064352473410481 : Int) * (1 : Int) * (71612102076740311415824539 : Int) = (124245222064352473410481 : Int) * 6510191097885482855984049 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G037082P06LogY ^ 2) * q11EdgeS005G037082P06LogH5) = N3.frac (124245222064352473410481) (71612102076740311415824539) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (71612102076740311415824539 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (7956900230748923490647171 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 71612102076740311415824539 + (124245222064352473410481 : Int) * 9) * (7956900230748923490647171 : Int) = (897905050312586218228628 : Int) * 9 * 71612102076740311415824539 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G037082P06LogY ^ 2) * q11EdgeS005G037082P06LogH5)) = N3.frac (897905050312586218228628) (7956900230748923490647171) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7956900230748923490647171 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (7956900230748923490647171 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (897905050312586218228628 : Int) * 7956900230748923490647171 = (897905050312586218228628 : Int) * 7956900230748923490647171 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G037082P06LogY ^ 2) * q11EdgeS005G037082P06LogH5)) = q11EdgeS005G037082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G037082P06LogY ^ 2) 4 1 q11EdgeS005G037082P06LogH5 q11EdgeS005G037082P06LogH4 q11EdgeS005G037082P06LogH5_exact hBridge32
theorem q11EdgeS005G037082P06LogH3_exact : hsum (q11EdgeS005G037082P06LogY ^ 2) 3 3 = q11EdgeS005G037082P06LogH3 := by
  have hBridge1 : q11EdgeS005G037082P06LogY = N3.frac (352484357191) (2551507612743) := by simp only [q11EdgeS005G037082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2551507612743 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2551507612743 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6510191097885482855984049 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (352484357191 : Int) * (352484357191 : Int) * (6510191097885482855984049 : Int) = (124245222064352473410481 : Int) * 2551507612743 * 2551507612743 := by decide +kernel
  have hBridge6 : (q11EdgeS005G037082P06LogY * q11EdgeS005G037082P06LogY) = N3.frac (124245222064352473410481) (6510191097885482855984049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082P06LogY ^ 2) = (q11EdgeS005G037082P06LogY * q11EdgeS005G037082P06LogY) := pow_two q11EdgeS005G037082P06LogY
  have hBridge8 : (q11EdgeS005G037082P06LogY ^ 2) = N3.frac (124245222064352473410481) (6510191097885482855984049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G037082P06LogH3 = N3.frac (52581863935566122076922406180470203349293309125855) (362606587342892102645743494817957600307607440827653) := by simp only [q11EdgeS005G037082P06LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G037082P06LogH4 = N3.frac (897905050312586218228628) (7956900230748923490647171) := by simp only [q11EdgeS005G037082P06LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6510191097885482855984049 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (7956900230748923490647171 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (51800941048984586092249070688279657186801062975379 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (124245222064352473410481 : Int) * (897905050312586218228628 : Int) * (51800941048984586092249070688279657186801062975379 : Int) = (111560412368790854953333641741506594641749450068 : Int) * 6510191097885482855984049 * 7956900230748923490647171 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G037082P06LogY ^ 2) * q11EdgeS005G037082P06LogH4) = N3.frac (111560412368790854953333641741506594641749450068) (51800941048984586092249070688279657186801062975379) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (51800941048984586092249070688279657186801062975379 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (362606587342892102645743494817957600307607440827653 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 51800941048984586092249070688279657186801062975379 + (111560412368790854953333641741506594641749450068 : Int) * 7) * (362606587342892102645743494817957600307607440827653 : Int) = (52581863935566122076922406180470203349293309125855 : Int) * 7 * 51800941048984586092249070688279657186801062975379 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G037082P06LogY ^ 2) * q11EdgeS005G037082P06LogH4)) = N3.frac (52581863935566122076922406180470203349293309125855) (362606587342892102645743494817957600307607440827653) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (362606587342892102645743494817957600307607440827653 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (362606587342892102645743494817957600307607440827653 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (52581863935566122076922406180470203349293309125855 : Int) * 362606587342892102645743494817957600307607440827653 = (52581863935566122076922406180470203349293309125855 : Int) * 362606587342892102645743494817957600307607440827653 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G037082P06LogY ^ 2) * q11EdgeS005G037082P06LogH4)) = q11EdgeS005G037082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G037082P06LogY ^ 2) 3 2 q11EdgeS005G037082P06LogH4 q11EdgeS005G037082P06LogH3 q11EdgeS005G037082P06LogH4_exact hBridge32
theorem q11EdgeS005G037082P06LogH2_exact : hsum (q11EdgeS005G037082P06LogY ^ 2) 2 4 = q11EdgeS005G037082P06LogH2 := by
  have hBridge1 : q11EdgeS005G037082P06LogY = N3.frac (352484357191) (2551507612743) := by simp only [q11EdgeS005G037082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2551507612743 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2551507612743 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6510191097885482855984049 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (352484357191 : Int) * (352484357191 : Int) * (6510191097885482855984049 : Int) = (124245222064352473410481 : Int) * 2551507612743 * 2551507612743 := by decide +kernel
  have hBridge6 : (q11EdgeS005G037082P06LogY * q11EdgeS005G037082P06LogY) = N3.frac (124245222064352473410481) (6510191097885482855984049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082P06LogY ^ 2) = (q11EdgeS005G037082P06LogY * q11EdgeS005G037082P06LogY) := pow_two q11EdgeS005G037082P06LogY
  have hBridge8 : (q11EdgeS005G037082P06LogY ^ 2) = N3.frac (124245222064352473410481) (6510191097885482855984049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G037082P06LogH2 = N3.frac (2393303403760490867104509928252783153864589558344396231555923057491851538272) (11803190884771654847174715287927124196757972320842931727768777679641630534985) := by simp only [q11EdgeS005G037082P06LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G037082P06LogH3 = N3.frac (52581863935566122076922406180470203349293309125855) (362606587342892102645743494817957600307607440827653) := by simp only [q11EdgeS005G037082P06LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6510191097885482855984049 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (362606587342892102645743494817957600307607440827653 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2360638176954330969434943057585424839351594464168586345553755535928326106997 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (124245222064352473410481 : Int) * (52581863935566122076922406180470203349293309125855 : Int) * (2360638176954330969434943057585424839351594464168586345553755535928326106997 : Int) = (6533045361231979533913374133471662902599018835161977200433504312705086255 : Int) * 6510191097885482855984049 * 362606587342892102645743494817957600307607440827653 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G037082P06LogY ^ 2) * q11EdgeS005G037082P06LogH3) = N3.frac (6533045361231979533913374133471662902599018835161977200433504312705086255) (2360638176954330969434943057585424839351594464168586345553755535928326106997) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2360638176954330969434943057585424839351594464168586345553755535928326106997 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11803190884771654847174715287927124196757972320842931727768777679641630534985 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 2360638176954330969434943057585424839351594464168586345553755535928326106997 + (6533045361231979533913374133471662902599018835161977200433504312705086255 : Int) * 5) * (11803190884771654847174715287927124196757972320842931727768777679641630534985 : Int) = (2393303403760490867104509928252783153864589558344396231555923057491851538272 : Int) * 5 * 2360638176954330969434943057585424839351594464168586345553755535928326106997 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G037082P06LogY ^ 2) * q11EdgeS005G037082P06LogH3)) = N3.frac (2393303403760490867104509928252783153864589558344396231555923057491851538272) (11803190884771654847174715287927124196757972320842931727768777679641630534985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11803190884771654847174715287927124196757972320842931727768777679641630534985 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11803190884771654847174715287927124196757972320842931727768777679641630534985 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2393303403760490867104509928252783153864589558344396231555923057491851538272 : Int) * 11803190884771654847174715287927124196757972320842931727768777679641630534985 = (2393303403760490867104509928252783153864589558344396231555923057491851538272 : Int) * 11803190884771654847174715287927124196757972320842931727768777679641630534985 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G037082P06LogY ^ 2) * q11EdgeS005G037082P06LogH3)) = q11EdgeS005G037082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G037082P06LogY ^ 2) 2 3 q11EdgeS005G037082P06LogH3 q11EdgeS005G037082P06LogH2 q11EdgeS005G037082P06LogH3_exact hBridge32
theorem q11EdgeS005G037082P06LogH1_exact : hsum (q11EdgeS005G037082P06LogY ^ 2) 1 5 = q11EdgeS005G037082P06LogH1 := by
  have hBridge1 : q11EdgeS005G037082P06LogY = N3.frac (352484357191) (2551507612743) := by simp only [q11EdgeS005G037082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2551507612743 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2551507612743 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6510191097885482855984049 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (352484357191 : Int) * (352484357191 : Int) * (6510191097885482855984049 : Int) = (124245222064352473410481 : Int) * 2551507612743 * 2551507612743 := by decide +kernel
  have hBridge6 : (q11EdgeS005G037082P06LogY * q11EdgeS005G037082P06LogY) = N3.frac (124245222064352473410481) (6510191097885482855984049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082P06LogY ^ 2) = (q11EdgeS005G037082P06LogY * q11EdgeS005G037082P06LogY) := pow_two q11EdgeS005G037082P06LogY
  have hBridge8 : (q11EdgeS005G037082P06LogY ^ 2) = N3.frac (124245222064352473410481) (6510191097885482855984049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G037082P06LogH1 = N3.frac (25911032587762093962401491733072228492765916938217875116858421075985333394580000918913757414102913587) (76841028224683503438406226215092473288220316036978311382865585221803207422831178318392362068496454265) := by simp only [q11EdgeS005G037082P06LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G037082P06LogH2 = N3.frac (2393303403760490867104509928252783153864589558344396231555923057491851538272) (11803190884771654847174715287927124196757972320842931727768777679641630534985) := by simp only [q11EdgeS005G037082P06LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6510191097885482855984049 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11803190884771654847174715287927124196757972320842931727768777679641630534985 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (76841028224683503438406226215092473288220316036978311382865585221803207422831178318392362068496454265 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (124245222064352473410481 : Int) * (2393303403760490867104509928252783153864589558344396231555923057491851538272 : Int) * (76841028224683503438406226215092473288220316036978311382865585221803207422831178318392362068496454265 : Int) = (297356512867592816266082994708070730025811592558437989236559335384264253636274812782970057937428832 : Int) * 6510191097885482855984049 * 11803190884771654847174715287927124196757972320842931727768777679641630534985 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G037082P06LogY ^ 2) * q11EdgeS005G037082P06LogH2) = N3.frac (297356512867592816266082994708070730025811592558437989236559335384264253636274812782970057937428832) (76841028224683503438406226215092473288220316036978311382865585221803207422831178318392362068496454265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (76841028224683503438406226215092473288220316036978311382865585221803207422831178318392362068496454265 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (76841028224683503438406226215092473288220316036978311382865585221803207422831178318392362068496454265 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 76841028224683503438406226215092473288220316036978311382865585221803207422831178318392362068496454265 + (297356512867592816266082994708070730025811592558437989236559335384264253636274812782970057937428832 : Int) * 3) * (76841028224683503438406226215092473288220316036978311382865585221803207422831178318392362068496454265 : Int) = (25911032587762093962401491733072228492765916938217875116858421075985333394580000918913757414102913587 : Int) * 3 * 76841028224683503438406226215092473288220316036978311382865585221803207422831178318392362068496454265 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G037082P06LogY ^ 2) * q11EdgeS005G037082P06LogH2)) = N3.frac (25911032587762093962401491733072228492765916938217875116858421075985333394580000918913757414102913587) (76841028224683503438406226215092473288220316036978311382865585221803207422831178318392362068496454265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (76841028224683503438406226215092473288220316036978311382865585221803207422831178318392362068496454265 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (76841028224683503438406226215092473288220316036978311382865585221803207422831178318392362068496454265 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (25911032587762093962401491733072228492765916938217875116858421075985333394580000918913757414102913587 : Int) * 76841028224683503438406226215092473288220316036978311382865585221803207422831178318392362068496454265 = (25911032587762093962401491733072228492765916938217875116858421075985333394580000918913757414102913587 : Int) * 76841028224683503438406226215092473288220316036978311382865585221803207422831178318392362068496454265 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G037082P06LogY ^ 2) * q11EdgeS005G037082P06LogH2)) = q11EdgeS005G037082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G037082P06LogY ^ 2) 1 4 q11EdgeS005G037082P06LogH2 q11EdgeS005G037082P06LogH1 q11EdgeS005G037082P06LogH2_exact hBridge32
theorem q11EdgeS005G037082P06LogH0_exact : hsum (q11EdgeS005G037082P06LogY ^ 2) 0 6 = q11EdgeS005G037082P06LogH0 := by
  have hBridge1 : q11EdgeS005G037082P06LogY = N3.frac (352484357191) (2551507612743) := by simp only [q11EdgeS005G037082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2551507612743 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2551507612743 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6510191097885482855984049 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (352484357191 : Int) * (352484357191 : Int) * (6510191097885482855984049 : Int) = (124245222064352473410481 : Int) * 2551507612743 * 2551507612743 := by decide +kernel
  have hBridge6 : (q11EdgeS005G037082P06LogY * q11EdgeS005G037082P06LogY) = N3.frac (124245222064352473410481) (6510191097885482855984049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082P06LogY ^ 2) = (q11EdgeS005G037082P06LogY * q11EdgeS005G037082P06LogY) := pow_two q11EdgeS005G037082P06LogY
  have hBridge8 : (q11EdgeS005G037082P06LogY ^ 2) = N3.frac (124245222064352473410481) (6510191097885482855984049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G037082P06LogH0 = N3.frac (503469099898484847739810268697679666221269559538698833074339351067376189670917204719566242594124215249692187023018122621124332) (500249777900701672856624768854376865346458352275462622107051045770929298071605460251273355312739886699712310086090993898018985) := by simp only [q11EdgeS005G037082P06LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G037082P06LogH1 = N3.frac (25911032587762093962401491733072228492765916938217875116858421075985333394580000918913757414102913587) (76841028224683503438406226215092473288220316036978311382865585221803207422831178318392362068496454265) := by simp only [q11EdgeS005G037082P06LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6510191097885482855984049 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (76841028224683503438406226215092473288220316036978311382865585221803207422831178318392362068496454265 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (500249777900701672856624768854376865346458352275462622107051045770929298071605460251273355312739886699712310086090993898018985 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (124245222064352473410481 : Int) * (25911032587762093962401491733072228492765916938217875116858421075985333394580000918913757414102913587 : Int) * (500249777900701672856624768854376865346458352275462622107051045770929298071605460251273355312739886699712310086090993898018985 : Int) = (3219321997783174883185499843302800874811207263236210967288305296446891599311744468292887281384328549979876936927128723105347 : Int) * 6510191097885482855984049 * 76841028224683503438406226215092473288220316036978311382865585221803207422831178318392362068496454265 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G037082P06LogY ^ 2) * q11EdgeS005G037082P06LogH1) = N3.frac (3219321997783174883185499843302800874811207263236210967288305296446891599311744468292887281384328549979876936927128723105347) (500249777900701672856624768854376865346458352275462622107051045770929298071605460251273355312739886699712310086090993898018985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (500249777900701672856624768854376865346458352275462622107051045770929298071605460251273355312739886699712310086090993898018985 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (500249777900701672856624768854376865346458352275462622107051045770929298071605460251273355312739886699712310086090993898018985 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 500249777900701672856624768854376865346458352275462622107051045770929298071605460251273355312739886699712310086090993898018985 + (3219321997783174883185499843302800874811207263236210967288305296446891599311744468292887281384328549979876936927128723105347 : Int) * 1) * (500249777900701672856624768854376865346458352275462622107051045770929298071605460251273355312739886699712310086090993898018985 : Int) = (503469099898484847739810268697679666221269559538698833074339351067376189670917204719566242594124215249692187023018122621124332 : Int) * 1 * 500249777900701672856624768854376865346458352275462622107051045770929298071605460251273355312739886699712310086090993898018985 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G037082P06LogY ^ 2) * q11EdgeS005G037082P06LogH1)) = N3.frac (503469099898484847739810268697679666221269559538698833074339351067376189670917204719566242594124215249692187023018122621124332) (500249777900701672856624768854376865346458352275462622107051045770929298071605460251273355312739886699712310086090993898018985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (500249777900701672856624768854376865346458352275462622107051045770929298071605460251273355312739886699712310086090993898018985 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (500249777900701672856624768854376865346458352275462622107051045770929298071605460251273355312739886699712310086090993898018985 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (503469099898484847739810268697679666221269559538698833074339351067376189670917204719566242594124215249692187023018122621124332 : Int) * 500249777900701672856624768854376865346458352275462622107051045770929298071605460251273355312739886699712310086090993898018985 = (503469099898484847739810268697679666221269559538698833074339351067376189670917204719566242594124215249692187023018122621124332 : Int) * 500249777900701672856624768854376865346458352275462622107051045770929298071605460251273355312739886699712310086090993898018985 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G037082P06LogY ^ 2) * q11EdgeS005G037082P06LogH1)) = q11EdgeS005G037082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G037082P06LogY ^ 2) 0 5 q11EdgeS005G037082P06LogH1 q11EdgeS005G037082P06LogH0 q11EdgeS005G037082P06LogH1_exact hBridge32
theorem q11EdgeS005G037082P06LogP0_exact : (q11EdgeS005G037082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G037082P06LogP0 := by
  have hBridge1 : q11EdgeS005G037082P06LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G037082P06LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G037082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G037082P06LogP1_exact : (q11EdgeS005G037082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G037082P06LogP1 := by
  have hBridge1 : q11EdgeS005G037082P06LogP1 = N3.frac (124245222064352473410481) (6510191097885482855984049) := by simp only [q11EdgeS005G037082P06LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G037082P06LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G037082P06LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G037082P06LogY = N3.frac (352484357191) (2551507612743) := by simp only [q11EdgeS005G037082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2551507612743 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2551507612743 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6510191097885482855984049 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (352484357191 : Int) * (352484357191 : Int) * (6510191097885482855984049 : Int) = (124245222064352473410481 : Int) * 2551507612743 * 2551507612743 := by decide +kernel
  have hBridge8 : (q11EdgeS005G037082P06LogY * q11EdgeS005G037082P06LogY) = N3.frac (124245222064352473410481) (6510191097885482855984049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G037082P06LogY ^ 2) = (q11EdgeS005G037082P06LogY * q11EdgeS005G037082P06LogY) := pow_two q11EdgeS005G037082P06LogY
  have hBridge10 : (q11EdgeS005G037082P06LogY ^ 2) = N3.frac (124245222064352473410481) (6510191097885482855984049) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6510191097885482855984049 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (6510191097885482855984049 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (124245222064352473410481 : Int) * (6510191097885482855984049 : Int) = (124245222064352473410481 : Int) * 1 * 6510191097885482855984049 := by decide +kernel
  have hBridge15 : (q11EdgeS005G037082P06LogP0 * (q11EdgeS005G037082P06LogY ^ 2)) = N3.frac (124245222064352473410481) (6510191097885482855984049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6510191097885482855984049 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (6510191097885482855984049 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (124245222064352473410481 : Int) * 6510191097885482855984049 = (124245222064352473410481 : Int) * 6510191097885482855984049 := by decide +kernel
  have hBridge19 : (q11EdgeS005G037082P06LogP0 * (q11EdgeS005G037082P06LogY ^ 2)) = q11EdgeS005G037082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G037082P06LogY ^ 2) 0 q11EdgeS005G037082P06LogP0 q11EdgeS005G037082P06LogP1 q11EdgeS005G037082P06LogP0_exact hBridge19
theorem q11EdgeS005G037082P06LogP2_exact : (q11EdgeS005G037082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G037082P06LogP2 := by
  have hBridge1 : q11EdgeS005G037082P06LogP2 = N3.frac (15436875205820258694409858777610664107520651361) (42382588130987388620931057835865174061928142434401) := by simp only [q11EdgeS005G037082P06LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G037082P06LogP1 = N3.frac (124245222064352473410481) (6510191097885482855984049) := by simp only [q11EdgeS005G037082P06LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G037082P06LogY = N3.frac (352484357191) (2551507612743) := by simp only [q11EdgeS005G037082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2551507612743 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2551507612743 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6510191097885482855984049 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (352484357191 : Int) * (352484357191 : Int) * (6510191097885482855984049 : Int) = (124245222064352473410481 : Int) * 2551507612743 * 2551507612743 := by decide +kernel
  have hBridge8 : (q11EdgeS005G037082P06LogY * q11EdgeS005G037082P06LogY) = N3.frac (124245222064352473410481) (6510191097885482855984049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G037082P06LogY ^ 2) = (q11EdgeS005G037082P06LogY * q11EdgeS005G037082P06LogY) := pow_two q11EdgeS005G037082P06LogY
  have hBridge10 : (q11EdgeS005G037082P06LogY ^ 2) = N3.frac (124245222064352473410481) (6510191097885482855984049) := hBridge9.trans hBridge8
  have hInt11 : (6510191097885482855984049 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6510191097885482855984049 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (42382588130987388620931057835865174061928142434401 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (124245222064352473410481 : Int) * (124245222064352473410481 : Int) * (42382588130987388620931057835865174061928142434401 : Int) = (15436875205820258694409858777610664107520651361 : Int) * 6510191097885482855984049 * 6510191097885482855984049 := by decide +kernel
  have hBridge15 : (q11EdgeS005G037082P06LogP1 * (q11EdgeS005G037082P06LogY ^ 2)) = N3.frac (15436875205820258694409858777610664107520651361) (42382588130987388620931057835865174061928142434401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (42382588130987388620931057835865174061928142434401 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (42382588130987388620931057835865174061928142434401 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (15436875205820258694409858777610664107520651361 : Int) * 42382588130987388620931057835865174061928142434401 = (15436875205820258694409858777610664107520651361 : Int) * 42382588130987388620931057835865174061928142434401 := by decide +kernel
  have hBridge19 : (q11EdgeS005G037082P06LogP1 * (q11EdgeS005G037082P06LogY ^ 2)) = q11EdgeS005G037082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G037082P06LogY ^ 2) 1 q11EdgeS005G037082P06LogP1 q11EdgeS005G037082P06LogP2 q11EdgeS005G037082P06LogP1_exact hBridge19
theorem q11EdgeS005G037082P06LogP3_exact : (q11EdgeS005G037082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G037082P06LogP3 := by
  have hBridge1 : q11EdgeS005G037082P06LogP3 = N3.frac (1917957987926834834807844674658216888666391705315741969170350244314641) (275918747955701022401486850886608098106030521785938663766023374329284869649) := by simp only [q11EdgeS005G037082P06LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G037082P06LogP2 = N3.frac (15436875205820258694409858777610664107520651361) (42382588130987388620931057835865174061928142434401) := by simp only [q11EdgeS005G037082P06LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G037082P06LogY = N3.frac (352484357191) (2551507612743) := by simp only [q11EdgeS005G037082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2551507612743 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2551507612743 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6510191097885482855984049 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (352484357191 : Int) * (352484357191 : Int) * (6510191097885482855984049 : Int) = (124245222064352473410481 : Int) * 2551507612743 * 2551507612743 := by decide +kernel
  have hBridge8 : (q11EdgeS005G037082P06LogY * q11EdgeS005G037082P06LogY) = N3.frac (124245222064352473410481) (6510191097885482855984049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G037082P06LogY ^ 2) = (q11EdgeS005G037082P06LogY * q11EdgeS005G037082P06LogY) := pow_two q11EdgeS005G037082P06LogY
  have hBridge10 : (q11EdgeS005G037082P06LogY ^ 2) = N3.frac (124245222064352473410481) (6510191097885482855984049) := hBridge9.trans hBridge8
  have hInt11 : (42382588130987388620931057835865174061928142434401 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6510191097885482855984049 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (275918747955701022401486850886608098106030521785938663766023374329284869649 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (15436875205820258694409858777610664107520651361 : Int) * (124245222064352473410481 : Int) * (275918747955701022401486850886608098106030521785938663766023374329284869649 : Int) = (1917957987926834834807844674658216888666391705315741969170350244314641 : Int) * 42382588130987388620931057835865174061928142434401 * 6510191097885482855984049 := by decide +kernel
  have hBridge15 : (q11EdgeS005G037082P06LogP2 * (q11EdgeS005G037082P06LogY ^ 2)) = N3.frac (1917957987926834834807844674658216888666391705315741969170350244314641) (275918747955701022401486850886608098106030521785938663766023374329284869649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (275918747955701022401486850886608098106030521785938663766023374329284869649 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (275918747955701022401486850886608098106030521785938663766023374329284869649 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1917957987926834834807844674658216888666391705315741969170350244314641 : Int) * 275918747955701022401486850886608098106030521785938663766023374329284869649 = (1917957987926834834807844674658216888666391705315741969170350244314641 : Int) * 275918747955701022401486850886608098106030521785938663766023374329284869649 := by decide +kernel
  have hBridge19 : (q11EdgeS005G037082P06LogP2 * (q11EdgeS005G037082P06LogY ^ 2)) = q11EdgeS005G037082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G037082P06LogY ^ 2) 2 q11EdgeS005G037082P06LogP2 q11EdgeS005G037082P06LogP3 q11EdgeS005G037082P06LogP2_exact hBridge19
theorem q11EdgeS005G037082P06LogP4_exact : (q11EdgeS005G037082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G037082P06LogP4 := by
  have hBridge1 : q11EdgeS005G037082P06LogP4 = N3.frac (238297116120068254228515266469054305897400697820340445954711697058339684640117877093711152321) (1796283776680913067391314379054109765179176219046246240118935758431763290403845726923457814588228801) := by simp only [q11EdgeS005G037082P06LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G037082P06LogP3 = N3.frac (1917957987926834834807844674658216888666391705315741969170350244314641) (275918747955701022401486850886608098106030521785938663766023374329284869649) := by simp only [q11EdgeS005G037082P06LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G037082P06LogY = N3.frac (352484357191) (2551507612743) := by simp only [q11EdgeS005G037082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2551507612743 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2551507612743 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6510191097885482855984049 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (352484357191 : Int) * (352484357191 : Int) * (6510191097885482855984049 : Int) = (124245222064352473410481 : Int) * 2551507612743 * 2551507612743 := by decide +kernel
  have hBridge8 : (q11EdgeS005G037082P06LogY * q11EdgeS005G037082P06LogY) = N3.frac (124245222064352473410481) (6510191097885482855984049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G037082P06LogY ^ 2) = (q11EdgeS005G037082P06LogY * q11EdgeS005G037082P06LogY) := pow_two q11EdgeS005G037082P06LogY
  have hBridge10 : (q11EdgeS005G037082P06LogY ^ 2) = N3.frac (124245222064352473410481) (6510191097885482855984049) := hBridge9.trans hBridge8
  have hInt11 : (275918747955701022401486850886608098106030521785938663766023374329284869649 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6510191097885482855984049 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1796283776680913067391314379054109765179176219046246240118935758431763290403845726923457814588228801 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1917957987926834834807844674658216888666391705315741969170350244314641 : Int) * (124245222064352473410481 : Int) * (1796283776680913067391314379054109765179176219046246240118935758431763290403845726923457814588228801 : Int) = (238297116120068254228515266469054305897400697820340445954711697058339684640117877093711152321 : Int) * 275918747955701022401486850886608098106030521785938663766023374329284869649 * 6510191097885482855984049 := by decide +kernel
  have hBridge15 : (q11EdgeS005G037082P06LogP3 * (q11EdgeS005G037082P06LogY ^ 2)) = N3.frac (238297116120068254228515266469054305897400697820340445954711697058339684640117877093711152321) (1796283776680913067391314379054109765179176219046246240118935758431763290403845726923457814588228801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1796283776680913067391314379054109765179176219046246240118935758431763290403845726923457814588228801 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1796283776680913067391314379054109765179176219046246240118935758431763290403845726923457814588228801 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (238297116120068254228515266469054305897400697820340445954711697058339684640117877093711152321 : Int) * 1796283776680913067391314379054109765179176219046246240118935758431763290403845726923457814588228801 = (238297116120068254228515266469054305897400697820340445954711697058339684640117877093711152321 : Int) * 1796283776680913067391314379054109765179176219046246240118935758431763290403845726923457814588228801 := by decide +kernel
  have hBridge19 : (q11EdgeS005G037082P06LogP3 * (q11EdgeS005G037082P06LogY ^ 2)) = q11EdgeS005G037082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G037082P06LogY ^ 2) 3 q11EdgeS005G037082P06LogP3 q11EdgeS005G037082P06LogP4 q11EdgeS005G037082P06LogP3_exact hBridge19
theorem q11EdgeS005G037082P06LogP5_exact : (q11EdgeS005G037082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G037082P06LogP5 := by
  have hBridge1 : q11EdgeS005G037082P06LogP5 = N3.frac (29607278109632667730685313623316209945791256574923214538957709988109871373188431846512889417249051968839687348876401) (11694150652224194949895124466725692956150974468777048308995998472567178396479088681198597916401711637136131924090438818395249) := by simp only [q11EdgeS005G037082P06LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G037082P06LogP4 = N3.frac (238297116120068254228515266469054305897400697820340445954711697058339684640117877093711152321) (1796283776680913067391314379054109765179176219046246240118935758431763290403845726923457814588228801) := by simp only [q11EdgeS005G037082P06LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G037082P06LogY = N3.frac (352484357191) (2551507612743) := by simp only [q11EdgeS005G037082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2551507612743 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2551507612743 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6510191097885482855984049 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (352484357191 : Int) * (352484357191 : Int) * (6510191097885482855984049 : Int) = (124245222064352473410481 : Int) * 2551507612743 * 2551507612743 := by decide +kernel
  have hBridge8 : (q11EdgeS005G037082P06LogY * q11EdgeS005G037082P06LogY) = N3.frac (124245222064352473410481) (6510191097885482855984049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G037082P06LogY ^ 2) = (q11EdgeS005G037082P06LogY * q11EdgeS005G037082P06LogY) := pow_two q11EdgeS005G037082P06LogY
  have hBridge10 : (q11EdgeS005G037082P06LogY ^ 2) = N3.frac (124245222064352473410481) (6510191097885482855984049) := hBridge9.trans hBridge8
  have hInt11 : (1796283776680913067391314379054109765179176219046246240118935758431763290403845726923457814588228801 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6510191097885482855984049 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (11694150652224194949895124466725692956150974468777048308995998472567178396479088681198597916401711637136131924090438818395249 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (238297116120068254228515266469054305897400697820340445954711697058339684640117877093711152321 : Int) * (124245222064352473410481 : Int) * (11694150652224194949895124466725692956150974468777048308995998472567178396479088681198597916401711637136131924090438818395249 : Int) = (29607278109632667730685313623316209945791256574923214538957709988109871373188431846512889417249051968839687348876401 : Int) * 1796283776680913067391314379054109765179176219046246240118935758431763290403845726923457814588228801 * 6510191097885482855984049 := by decide +kernel
  have hBridge15 : (q11EdgeS005G037082P06LogP4 * (q11EdgeS005G037082P06LogY ^ 2)) = N3.frac (29607278109632667730685313623316209945791256574923214538957709988109871373188431846512889417249051968839687348876401) (11694150652224194949895124466725692956150974468777048308995998472567178396479088681198597916401711637136131924090438818395249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11694150652224194949895124466725692956150974468777048308995998472567178396479088681198597916401711637136131924090438818395249 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (11694150652224194949895124466725692956150974468777048308995998472567178396479088681198597916401711637136131924090438818395249 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (29607278109632667730685313623316209945791256574923214538957709988109871373188431846512889417249051968839687348876401 : Int) * 11694150652224194949895124466725692956150974468777048308995998472567178396479088681198597916401711637136131924090438818395249 = (29607278109632667730685313623316209945791256574923214538957709988109871373188431846512889417249051968839687348876401 : Int) * 11694150652224194949895124466725692956150974468777048308995998472567178396479088681198597916401711637136131924090438818395249 := by decide +kernel
  have hBridge19 : (q11EdgeS005G037082P06LogP4 * (q11EdgeS005G037082P06LogY ^ 2)) = q11EdgeS005G037082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G037082P06LogY ^ 2) 4 q11EdgeS005G037082P06LogP4 q11EdgeS005G037082P06LogP5 q11EdgeS005G037082P06LogP4_exact hBridge19
theorem q11EdgeS005G037082P06LogP6_exact : (q11EdgeS005G037082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G037082P06LogP6 := by
  have hBridge1 : q11EdgeS005G037082P06LogP6 = N3.frac (3678562843452352717958085419045571880113869431221618900478587756906867836470812134807773466960380644321986749053900815474315878343806958881) (76131155473441667128638809886464762603915651811529550490616873634880728053652526885752468171343943418302178657606268672952368393782876831758921383201) := by simp only [q11EdgeS005G037082P06LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G037082P06LogP5 = N3.frac (29607278109632667730685313623316209945791256574923214538957709988109871373188431846512889417249051968839687348876401) (11694150652224194949895124466725692956150974468777048308995998472567178396479088681198597916401711637136131924090438818395249) := by simp only [q11EdgeS005G037082P06LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G037082P06LogY = N3.frac (352484357191) (2551507612743) := by simp only [q11EdgeS005G037082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2551507612743 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2551507612743 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6510191097885482855984049 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (352484357191 : Int) * (352484357191 : Int) * (6510191097885482855984049 : Int) = (124245222064352473410481 : Int) * 2551507612743 * 2551507612743 := by decide +kernel
  have hBridge8 : (q11EdgeS005G037082P06LogY * q11EdgeS005G037082P06LogY) = N3.frac (124245222064352473410481) (6510191097885482855984049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G037082P06LogY ^ 2) = (q11EdgeS005G037082P06LogY * q11EdgeS005G037082P06LogY) := pow_two q11EdgeS005G037082P06LogY
  have hBridge10 : (q11EdgeS005G037082P06LogY ^ 2) = N3.frac (124245222064352473410481) (6510191097885482855984049) := hBridge9.trans hBridge8
  have hInt11 : (11694150652224194949895124466725692956150974468777048308995998472567178396479088681198597916401711637136131924090438818395249 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6510191097885482855984049 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (76131155473441667128638809886464762603915651811529550490616873634880728053652526885752468171343943418302178657606268672952368393782876831758921383201 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (29607278109632667730685313623316209945791256574923214538957709988109871373188431846512889417249051968839687348876401 : Int) * (124245222064352473410481 : Int) * (76131155473441667128638809886464762603915651811529550490616873634880728053652526885752468171343943418302178657606268672952368393782876831758921383201 : Int) = (3678562843452352717958085419045571880113869431221618900478587756906867836470812134807773466960380644321986749053900815474315878343806958881 : Int) * 11694150652224194949895124466725692956150974468777048308995998472567178396479088681198597916401711637136131924090438818395249 * 6510191097885482855984049 := by decide +kernel
  have hBridge15 : (q11EdgeS005G037082P06LogP5 * (q11EdgeS005G037082P06LogY ^ 2)) = N3.frac (3678562843452352717958085419045571880113869431221618900478587756906867836470812134807773466960380644321986749053900815474315878343806958881) (76131155473441667128638809886464762603915651811529550490616873634880728053652526885752468171343943418302178657606268672952368393782876831758921383201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (76131155473441667128638809886464762603915651811529550490616873634880728053652526885752468171343943418302178657606268672952368393782876831758921383201 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (76131155473441667128638809886464762603915651811529550490616873634880728053652526885752468171343943418302178657606268672952368393782876831758921383201 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3678562843452352717958085419045571880113869431221618900478587756906867836470812134807773466960380644321986749053900815474315878343806958881 : Int) * 76131155473441667128638809886464762603915651811529550490616873634880728053652526885752468171343943418302178657606268672952368393782876831758921383201 = (3678562843452352717958085419045571880113869431221618900478587756906867836470812134807773466960380644321986749053900815474315878343806958881 : Int) * 76131155473441667128638809886464762603915651811529550490616873634880728053652526885752468171343943418302178657606268672952368393782876831758921383201 := by decide +kernel
  have hBridge19 : (q11EdgeS005G037082P06LogP5 * (q11EdgeS005G037082P06LogY ^ 2)) = q11EdgeS005G037082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G037082P06LogY ^ 2) 5 q11EdgeS005G037082P06LogP5 q11EdgeS005G037082P06LogP6 q11EdgeS005G037082P06LogP5_exact hBridge19
def q11EdgeS005G037082P06LogPositive : QI := ⟨((305744546063 : Rat) / 1099511627776), ((305744546095 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G037082P06LogPositive_exact : logPos q11EdgeS005G037082P06LogArgument q11EdgeS005G037082P06LogK = q11EdgeS005G037082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G037082P06LogArgument q11EdgeS005G037082P06LogK q11EdgeS005G037082P06LogDown q11EdgeS005G037082P06LogUp q11EdgeS005G037082P06LogY q11EdgeS005G037082P06LogH0 q11EdgeS005G037082P06LogP6 q11EdgeS005G037082P06LogPositive
    q11EdgeS005G037082P06LogDown_exact q11EdgeS005G037082P06LogUp_exact q11EdgeS005G037082P06LogY_exact q11EdgeS005G037082P06LogH0_exact q11EdgeS005G037082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G037082P06LogDown = N3.frac (1451995984967) (1099511627776) := by simp only [q11EdgeS005G037082P06LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G037082P06LogUp = N3.frac (181499498121) (137438953472) := by simp only [q11EdgeS005G037082P06LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G037082P06LogY = N3.frac (352484357191) (2551507612743) := by simp only [q11EdgeS005G037082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G037082P06LogH0 = N3.frac (503469099898484847739810268697679666221269559538698833074339351067376189670917204719566242594124215249692187023018122621124332) (500249777900701672856624768854376865346458352275462622107051045770929298071605460251273355312739886699712310086090993898018985) := by simp only [q11EdgeS005G037082P06LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G037082P06LogP6 = N3.frac (3678562843452352717958085419045571880113869431221618900478587756906867836470812134807773466960380644321986749053900815474315878343806958881) (76131155473441667128638809886464762603915651811529550490616873634880728053652526885752468171343943418302178657606268672952368393782876831758921383201) := by simp only [q11EdgeS005G037082P06LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (1451995984967 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G037082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (2551507612743 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 2551507612743 ≤ (352484357191 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G037082P06LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2551507612743 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (500249777900701672856624768854376865346458352275462622107051045770929298071605460251273355312739886699712310086090993898018985 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1276391116586635283415033225292155294706989514024238956868288950382625439351318721359090255739932564487699253212651792649406600414241925855 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (352484357191 : Int) * (503469099898484847739810268697679666221269559538698833074339351067376189670917204719566242594124215249692187023018122621124332 : Int) * (1276391116586635283415033225292155294706989514024238956868288950382625439351318721359090255739932564487699253212651792649406600414241925855 : Int) = (177464982043248794910420531782202605861235636665933960664750316477980175947132144732958858441133038325895070103423494872850626202709271412 : Int) * 2551507612743 * 500249777900701672856624768854376865346458352275462622107051045770929298071605460251273355312739886699712310086090993898018985 := by decide +kernel
  have hBridge21 : (q11EdgeS005G037082P06LogY * q11EdgeS005G037082P06LogH0) = N3.frac (177464982043248794910420531782202605861235636665933960664750316477980175947132144732958858441133038325895070103423494872850626202709271412) (1276391116586635283415033225292155294706989514024238956868288950382625439351318721359090255739932564487699253212651792649406600414241925855) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1276391116586635283415033225292155294706989514024238956868288950382625439351318721359090255739932564487699253212651792649406600414241925855 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1276391116586635283415033225292155294706989514024238956868288950382625439351318721359090255739932564487699253212651792649406600414241925855 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (177464982043248794910420531782202605861235636665933960664750316477980175947132144732958858441133038325895070103423494872850626202709271412 : Int) * (1276391116586635283415033225292155294706989514024238956868288950382625439351318721359090255739932564487699253212651792649406600414241925855 : Int) = (354929964086497589820841063564405211722471273331867921329500632955960351894264289465917716882266076651790140206846989745701252405418542824 : Int) * 1 * 1276391116586635283415033225292155294706989514024238956868288950382625439351318721359090255739932564487699253212651792649406600414241925855 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G037082P06LogY * q11EdgeS005G037082P06LogH0)) = N3.frac (354929964086497589820841063564405211722471273331867921329500632955960351894264289465917716882266076651790140206846989745701252405418542824) (1276391116586635283415033225292155294706989514024238956868288950382625439351318721359090255739932564487699253212651792649406600414241925855) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2551507612743 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (76131155473441667128638809886464762603915651811529550490616873634880728053652526885752468171343943418302178657606268672952368393782876831758921383201 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (194249222757407326033459265300514333299307045217768566735713743669568623451712747695895904363085875753203858920864854960556564094168833428072008744143799013730343 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (352484357191 : Int) * (3678562843452352717958085419045571880113869431221618900478587756906867836470812134807773466960380644321986749053900815474315878343806958881 : Int) * (194249222757407326033459265300514333299307045217768566735713743669568623451712747695895904363085875753203858920864854960556564094168833428072008744143799013730343 : Int) = (1296635859260999711026057461013348272896922582347857123997571207752799879791607121371440466851475248078513903268284056353534938148501353596961853663271 : Int) * 2551507612743 * 76131155473441667128638809886464762603915651811529550490616873634880728053652526885752468171343943418302178657606268672952368393782876831758921383201 := by decide +kernel
  have hBridge31 : (q11EdgeS005G037082P06LogY * q11EdgeS005G037082P06LogP6) = N3.frac (1296635859260999711026057461013348272896922582347857123997571207752799879791607121371440466851475248078513903268284056353534938148501353596961853663271) (194249222757407326033459265300514333299307045217768566735713743669568623451712747695895904363085875753203858920864854960556564094168833428072008744143799013730343) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2551507612743 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2551507612743 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (6510191097885482855984049 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (352484357191 : Int) * (352484357191 : Int) * (6510191097885482855984049 : Int) = (124245222064352473410481 : Int) * 2551507612743 * 2551507612743 := by decide +kernel
  have hBridge36 : (q11EdgeS005G037082P06LogY * q11EdgeS005G037082P06LogY) = N3.frac (124245222064352473410481) (6510191097885482855984049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G037082P06LogY ^ 2) = (q11EdgeS005G037082P06LogY * q11EdgeS005G037082P06LogY) := pow_two q11EdgeS005G037082P06LogY
  have hBridge38 : (q11EdgeS005G037082P06LogY ^ 2) = N3.frac (124245222064352473410481) (6510191097885482855984049) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (6510191097885482855984049 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (6510191097885482855984049 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 6510191097885482855984049 - (124245222064352473410481 : Int) * 1) * (6510191097885482855984049 : Int) = (6385945875821130382573568 : Int) * 1 * 6510191097885482855984049 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G037082P06LogY ^ 2)) = N3.frac (6385945875821130382573568) (6510191097885482855984049) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (194249222757407326033459265300514333299307045217768566735713743669568623451712747695895904363085875753203858920864854960556564094168833428072008744143799013730343 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (6510191097885482855984049 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (190542029304182755187453956465698993440060470203002818186501612858357424001569879088558343502329463771121671690575635810090395379217429440239901208732856248958976 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (6385945875821130382573568 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (1296635859260999711026057461013348272896922582347857123997571207752799879791607121371440466851475248078513903268284056353534938148501353596961853663271 : Int) * 6510191097885482855984049 * (190542029304182755187453956465698993440060470203002818186501612858357424001569879088558343502329463771121671690575635810090395379217429440239901208732856248958976 : Int) = (1296635859260999711026057461013348272896922582347857123997571207752799879791607121371440466851475248078513903268284056353534938148501353596961853663271 : Int) * 194249222757407326033459265300514333299307045217768566735713743669568623451712747695895904363085875753203858920864854960556564094168833428072008744143799013730343 * (6385945875821130382573568 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G037082P06LogY * q11EdgeS005G037082P06LogP6) / ((1 : Rat) - (q11EdgeS005G037082P06LogY ^ 2))) = N3.frac (1296635859260999711026057461013348272896922582347857123997571207752799879791607121371440466851475248078513903268284056353534938148501353596961853663271) (190542029304182755187453956465698993440060470203002818186501612858357424001569879088558343502329463771121671690575635810090395379217429440239901208732856248958976) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (190542029304182755187453956465698993440060470203002818186501612858357424001569879088558343502329463771121671690575635810090395379217429440239901208732856248958976 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (95271014652091377593726978232849496720030235101501409093250806429178712000784939544279171751164731885560835845287817905045197689608714720119950604366428124479488 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (1296635859260999711026057461013348272896922582347857123997571207752799879791607121371440466851475248078513903268284056353534938148501353596961853663271 : Int) * (95271014652091377593726978232849496720030235101501409093250806429178712000784939544279171751164731885560835845287817905045197689608714720119950604366428124479488 : Int) = (1296635859260999711026057461013348272896922582347857123997571207752799879791607121371440466851475248078513903268284056353534938148501353596961853663271 : Int) * 1 * 190542029304182755187453956465698993440060470203002818186501612858357424001569879088558343502329463771121671690575635810090395379217429440239901208732856248958976 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G037082P06LogY * q11EdgeS005G037082P06LogP6) / ((1 : Rat) - (q11EdgeS005G037082P06LogY ^ 2)))) = N3.frac (1296635859260999711026057461013348272896922582347857123997571207752799879791607121371440466851475248078513903268284056353534938148501353596961853663271) (95271014652091377593726978232849496720030235101501409093250806429178712000784939544279171751164731885560835845287817905045197689608714720119950604366428124479488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS005G037082P06LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS005G037082P06LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS005G037082P06LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G037082P06LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((181499498121 : Int) * 1099511627776 - (1451995984967 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := by decide +kernel
  have hBridge70 : (q11EdgeS005G037082P06LogUp - q11EdgeS005G037082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1451995984967 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1451995984967 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 1099511627776 * (1451995984967 : Int) = (1 : Int) * 1099511627776 * (1451995984967 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G037082P06LogUp - q11EdgeS005G037082P06LogDown) / q11EdgeS005G037082P06LogDown) = N3.frac (1) (1451995984967) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (1276391116586635283415033225292155294706989514024238956868288950382625439351318721359090255739932564487699253212651792649406600414241925855 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (95271014652091377593726978232849496720030235101501409093250806429178712000784939544279171751164731885560835845287817905045197689608714720119950604366428124479488 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (3334485512823198215780444238149732385201058228552549318263778225021254920027472884049771011290765615994629254585073626676581919136305015204198271152824984356782080 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((354929964086497589820841063564405211722471273331867921329500632955960351894264289465917716882266076651790140206846989745701252405418542824 : Int) * 95271014652091377593726978232849496720030235101501409093250806429178712000784939544279171751164731885560835845287817905045197689608714720119950604366428124479488 - (1296635859260999711026057461013348272896922582347857123997571207752799879791607121371440466851475248078513903268284056353534938148501353596961853663271 : Int) * 1276391116586635283415033225292155294706989514024238956868288950382625439351318721359090255739932564487699253212651792649406600414241925855) * (3334485512823198215780444238149732385201058228552549318263778225021254920027472884049771011290765615994629254585073626676581919136305015204198271152824984356782080 : Int) = (927230539194235964789460212823770415264856999399312594732409520949644152963648643616922483275822172434871633827586349707819878919391478932935269210816800296616619 : Int) * 1276391116586635283415033225292155294706989514024238956868288950382625439351318721359090255739932564487699253212651792649406600414241925855 * 95271014652091377593726978232849496720030235101501409093250806429178712000784939544279171751164731885560835845287817905045197689608714720119950604366428124479488 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G037082P06LogY * q11EdgeS005G037082P06LogH0)) - ((2 : Rat) * ((q11EdgeS005G037082P06LogY * q11EdgeS005G037082P06LogP6) / ((1 : Rat) - (q11EdgeS005G037082P06LogY ^ 2))))) = N3.frac (927230539194235964789460212823770415264856999399312594732409520949644152963648643616922483275822172434871633827586349707819878919391478932935269210816800296616619) (3334485512823198215780444238149732385201058228552549318263778225021254920027472884049771011290765615994629254585073626676581919136305015204198271152824984356782080) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G037082P06LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (3334485512823198215780444238149732385201058228552549318263778225021254920027472884049771011290765615994629254585073626676581919136305015204198271152824984356782080 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (3334485512823198215780444238149732385201058228552549318263778225021254920027472884049771011290765615994629254585073626676581919136305015204198271152824984356782080 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((927230539194235964789460212823770415264856999399312594732409520949644152963648643616922483275822172434871633827586349707819878919391478932935269210816800296616619 : Int) * 1 + (0 : Int) * 3334485512823198215780444238149732385201058228552549318263778225021254920027472884049771011290765615994629254585073626676581919136305015204198271152824984356782080) * (3334485512823198215780444238149732385201058228552549318263778225021254920027472884049771011290765615994629254585073626676581919136305015204198271152824984356782080 : Int) = (927230539194235964789460212823770415264856999399312594732409520949644152963648643616922483275822172434871633827586349707819878919391478932935269210816800296616619 : Int) * 3334485512823198215780444238149732385201058228552549318263778225021254920027472884049771011290765615994629254585073626676581919136305015204198271152824984356782080 * 1 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G037082P06LogY * q11EdgeS005G037082P06LogH0)) - ((2 : Rat) * ((q11EdgeS005G037082P06LogY * q11EdgeS005G037082P06LogP6) / ((1 : Rat) - (q11EdgeS005G037082P06LogY ^ 2))))) + ((q11EdgeS005G037082P06LogK : Rat) * L2.lo)) = N3.frac (927230539194235964789460212823770415264856999399312594732409520949644152963648643616922483275822172434871633827586349707819878919391478932935269210816800296616619) (3334485512823198215780444238149732385201058228552549318263778225021254920027472884049771011290765615994629254585073626676581919136305015204198271152824984356782080) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (1276391116586635283415033225292155294706989514024238956868288950382625439351318721359090255739932564487699253212651792649406600414241925855 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (95271014652091377593726978232849496720030235101501409093250806429178712000784939544279171751164731885560835845287817905045197689608714720119950604366428124479488 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (3334485512823198215780444238149732385201058228552549318263778225021254920027472884049771011290765615994629254585073626676581919136305015204198271152824984356782080 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((354929964086497589820841063564405211722471273331867921329500632955960351894264289465917716882266076651790140206846989745701252405418542824 : Int) * 95271014652091377593726978232849496720030235101501409093250806429178712000784939544279171751164731885560835845287817905045197689608714720119950604366428124479488 + (1296635859260999711026057461013348272896922582347857123997571207752799879791607121371440466851475248078513903268284056353534938148501353596961853663271 : Int) * 1276391116586635283415033225292155294706989514024238956868288950382625439351318721359090255739932564487699253212651792649406600414241925855) * (3334485512823198215780444238149732385201058228552549318263778225021254920027472884049771011290765615994629254585073626676581919136305015204198271152824984356782080 : Int) = (927230539285000474937730192595594437535791378502097175496759519629474137506344635202334981771823005114474901193082322936599762864138924603330363962604130053045589 : Int) * 1276391116586635283415033225292155294706989514024238956868288950382625439351318721359090255739932564487699253212651792649406600414241925855 * 95271014652091377593726978232849496720030235101501409093250806429178712000784939544279171751164731885560835845287817905045197689608714720119950604366428124479488 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G037082P06LogY * q11EdgeS005G037082P06LogH0)) + ((2 : Rat) * ((q11EdgeS005G037082P06LogY * q11EdgeS005G037082P06LogP6) / ((1 : Rat) - (q11EdgeS005G037082P06LogY ^ 2))))) = N3.frac (927230539285000474937730192595594437535791378502097175496759519629474137506344635202334981771823005114474901193082322936599762864138924603330363962604130053045589) (3334485512823198215780444238149732385201058228552549318263778225021254920027472884049771011290765615994629254585073626676581919136305015204198271152824984356782080) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (3334485512823198215780444238149732385201058228552549318263778225021254920027472884049771011290765615994629254585073626676581919136305015204198271152824984356782080 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1451995984967 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (3334485512823198215780444238149732385201058228552549318263778225021254920027472884049771011290765615994629254585073626676581919136305015204198271152824984356782080 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((927230539285000474937730192595594437535791378502097175496759519629474137506344635202334981771823005114474901193082322936599762864138924603330363962604130053045589 : Int) * 1451995984967 + (1 : Int) * 3334485512823198215780444238149732385201058228552549318263778225021254920027472884049771011290765615994629254585073626676581919136305015204198271152824984356782080) * (3334485512823198215780444238149732385201058228552549318263778225021254920027472884049771011290765615994629254585073626676581919136305015204198271152824984356782080 : Int) = (927230539287296958913819824955694525626622452867773526649080280975305519643006459739361723683765449979007268544307607059665370378706361211715359202987596481215829 : Int) * 3334485512823198215780444238149732385201058228552549318263778225021254920027472884049771011290765615994629254585073626676581919136305015204198271152824984356782080 * 1451995984967 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G037082P06LogY * q11EdgeS005G037082P06LogH0)) + ((2 : Rat) * ((q11EdgeS005G037082P06LogY * q11EdgeS005G037082P06LogP6) / ((1 : Rat) - (q11EdgeS005G037082P06LogY ^ 2))))) + ((q11EdgeS005G037082P06LogUp - q11EdgeS005G037082P06LogDown) / q11EdgeS005G037082P06LogDown)) = N3.frac (927230539287296958913819824955694525626622452867773526649080280975305519643006459739361723683765449979007268544307607059665370378706361211715359202987596481215829) (3334485512823198215780444238149732385201058228552549318263778225021254920027472884049771011290765615994629254585073626676581919136305015204198271152824984356782080) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G037082P06LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (3334485512823198215780444238149732385201058228552549318263778225021254920027472884049771011290765615994629254585073626676581919136305015204198271152824984356782080 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (3334485512823198215780444238149732385201058228552549318263778225021254920027472884049771011290765615994629254585073626676581919136305015204198271152824984356782080 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((927230539287296958913819824955694525626622452867773526649080280975305519643006459739361723683765449979007268544307607059665370378706361211715359202987596481215829 : Int) * 1 + (0 : Int) * 3334485512823198215780444238149732385201058228552549318263778225021254920027472884049771011290765615994629254585073626676581919136305015204198271152824984356782080) * (3334485512823198215780444238149732385201058228552549318263778225021254920027472884049771011290765615994629254585073626676581919136305015204198271152824984356782080 : Int) = (927230539287296958913819824955694525626622452867773526649080280975305519643006459739361723683765449979007268544307607059665370378706361211715359202987596481215829 : Int) * 3334485512823198215780444238149732385201058228552549318263778225021254920027472884049771011290765615994629254585073626676581919136305015204198271152824984356782080 * 1 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G037082P06LogY * q11EdgeS005G037082P06LogH0)) + ((2 : Rat) * ((q11EdgeS005G037082P06LogY * q11EdgeS005G037082P06LogP6) / ((1 : Rat) - (q11EdgeS005G037082P06LogY ^ 2))))) + ((q11EdgeS005G037082P06LogUp - q11EdgeS005G037082P06LogDown) / q11EdgeS005G037082P06LogDown)) + ((q11EdgeS005G037082P06LogK : Rat) * L2.hi)) = N3.frac (927230539287296958913819824955694525626622452867773526649080280975305519643006459739361723683765449979007268544307607059665370378706361211715359202987596481215829) (3334485512823198215780444238149732385201058228552549318263778225021254920027472884049771011290765615994629254585073626676581919136305015204198271152824984356782080) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (3334485512823198215780444238149732385201058228552549318263778225021254920027472884049771011290765615994629254585073626676581919136305015204198271152824984356782080 : Nat) := by decide +kernel
  have hInt113 : (305744546063 : Int) * 3334485512823198215780444238149732385201058228552549318263778225021254920027472884049771011290765615994629254585073626676581919136305015204198271152824984356782080 ≤ (927230539194235964789460212823770415264856999399312594732409520949644152963648643616922483275822172434871633827586349707819878919391478932935269210816800296616619 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (927230539194235964789460212823770415264856999399312594732409520949644152963648643616922483275822172434871633827586349707819878919391478932935269210816800296616619 : Int) * 1099511627776 < ((305744546063 : Int)+1) * 3334485512823198215780444238149732385201058228552549318263778225021254920027472884049771011290765615994629254585073626676581919136305015204198271152824984356782080 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G037082P06LogY * q11EdgeS005G037082P06LogH0)) - ((2 : Rat) * ((q11EdgeS005G037082P06LogY * q11EdgeS005G037082P06LogP6) / ((1 : Rat) - (q11EdgeS005G037082P06LogY ^ 2))))) + ((q11EdgeS005G037082P06LogK : Rat) * L2.lo))) = N3.frac (305744546063) 1099511627776 := root129_rdn_cert (305744546063 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (3334485512823198215780444238149732385201058228552549318263778225021254920027472884049771011290765615994629254585073626676581919136305015204198271152824984356782080 : Nat) := by decide +kernel
  have hInt117 : ((305744546095 : Int)-1) * 3334485512823198215780444238149732385201058228552549318263778225021254920027472884049771011290765615994629254585073626676581919136305015204198271152824984356782080 < (927230539287296958913819824955694525626622452867773526649080280975305519643006459739361723683765449979007268544307607059665370378706361211715359202987596481215829 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (927230539287296958913819824955694525626622452867773526649080280975305519643006459739361723683765449979007268544307607059665370378706361211715359202987596481215829 : Int) * 1099511627776 ≤ (305744546095 : Int) * 3334485512823198215780444238149732385201058228552549318263778225021254920027472884049771011290765615994629254585073626676581919136305015204198271152824984356782080 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G037082P06LogY * q11EdgeS005G037082P06LogH0)) + ((2 : Rat) * ((q11EdgeS005G037082P06LogY * q11EdgeS005G037082P06LogP6) / ((1 : Rat) - (q11EdgeS005G037082P06LogY ^ 2))))) + ((q11EdgeS005G037082P06LogUp - q11EdgeS005G037082P06LogDown) / q11EdgeS005G037082P06LogDown)) + ((q11EdgeS005G037082P06LogK : Rat) * L2.hi))) = N3.frac (305744546095) 1099511627776 := root129_rup_cert (305744546095 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G037082P06LogPositive.lo = N3.frac (305744546063) (1099511627776) := by simp only [q11EdgeS005G037082P06LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G037082P06LogPositive.hi = N3.frac (305744546095) (1099511627776) := by simp only [q11EdgeS005G037082P06LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (305744546063 : Int) * 1099511627776 = (305744546063 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G037082P06LogY * q11EdgeS005G037082P06LogH0)) - ((2 : Rat) * ((q11EdgeS005G037082P06LogY * q11EdgeS005G037082P06LogP6) / ((1 : Rat) - (q11EdgeS005G037082P06LogY ^ 2))))) + ((q11EdgeS005G037082P06LogK : Rat) * L2.lo))) = q11EdgeS005G037082P06LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (305744546095 : Int) * 1099511627776 = (305744546095 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G037082P06LogY * q11EdgeS005G037082P06LogH0)) + ((2 : Rat) * ((q11EdgeS005G037082P06LogY * q11EdgeS005G037082P06LogP6) / ((1 : Rat) - (q11EdgeS005G037082P06LogY ^ 2))))) + ((q11EdgeS005G037082P06LogUp - q11EdgeS005G037082P06LogDown) / q11EdgeS005G037082P06LogDown)) + ((q11EdgeS005G037082P06LogK : Rat) * L2.hi))) = q11EdgeS005G037082P06LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G037082P06LogValue : QI := ⟨((305744546063 : Rat) / 1099511627776), ((305744546095 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G037082P06LogValue_exact : logI q11EdgeS005G037082P06LogArgument = q11EdgeS005G037082P06LogValue := by
  refine q11LogI082_exact q11EdgeS005G037082P06LogArgument q11EdgeS005G037082P06LogK q11EdgeS005G037082P06LogPositive q11EdgeS005G037082P06LogValue q11EdgeS005G037082P06LogK_exact q11EdgeS005G037082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G037082P06LogArgument = N3.frac (912086837609090169151050332658759844413201) (690670011401458990954349657763480025000000) := by simp only [q11EdgeS005G037082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (690670011401458990954349657763480025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 690670011401458990954349657763480025000000 < (912086837609090169151050332658759844413201 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G037082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G037082P06LogPositive.lo = N3.frac (305744546063) (1099511627776) := by simp only [q11EdgeS005G037082P06LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G037082P06LogPositive.hi = N3.frac (305744546095) (1099511627776) := by simp only [q11EdgeS005G037082P06LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G037082P06LogValue.lo = N3.frac (305744546063) (1099511627776) := by simp only [q11EdgeS005G037082P06LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G037082P06LogValue.hi = N3.frac (305744546095) (1099511627776) := by simp only [q11EdgeS005G037082P06LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (305744546063 : Int) * 1099511627776 = (305744546063 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G037082P06LogPositive.lo = q11EdgeS005G037082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (305744546095 : Int) * 1099511627776 = (305744546095 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G037082P06LogPositive.hi = q11EdgeS005G037082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G037082P06AtanMagnitude : Rat := ((315967421403140465117 : Rat) / 38827446071250000000)
def q11EdgeS005G037082P06AtanReduced : Rat := ((38827446071250000000 : Rat) / 315967421403140465117)
def q11EdgeS005G037082P06AtanRatio : Rat := ((38827446071250000000 : Rat) / 315967421403140465117)
def q11EdgeS005G037082P06AtanDown : Rat := ((16889094231 : Rat) / 137438953472)
def q11EdgeS005G037082P06AtanUp : Rat := ((135112753849 : Rat) / 1099511627776)
def q11EdgeS005G037082P06AtanIndex : Nat := 0
theorem q11EdgeS005G037082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G037082P06AtanArgument = q11EdgeS005G037082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS005G037082P06AtanArgument = N3.frac (-315967421403140465117) (38827446071250000000) := by simp only [q11EdgeS005G037082P06AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (38827446071250000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-315967421403140465117 : Int) * 1 < (0 : Int) * 38827446071250000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G037082P06AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G037082P06AtanArgument) = N3.frac (315967421403140465117) (38827446071250000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-315967421403140465117) (38827446071250000000))
  have hBridge8 : q11EdgeS005G037082P06AtanMagnitude = N3.frac (315967421403140465117) (38827446071250000000) := by simp only [q11EdgeS005G037082P06AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (38827446071250000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (38827446071250000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (315967421403140465117 : Int) * 38827446071250000000 = (315967421403140465117 : Int) * 38827446071250000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G037082P06AtanArgument) = q11EdgeS005G037082P06AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G037082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS005G037082P06AtanMagnitude = q11EdgeS005G037082P06AtanReduced := by
  have hBridge1 : q11EdgeS005G037082P06AtanMagnitude = N3.frac (315967421403140465117) (38827446071250000000) := by simp only [q11EdgeS005G037082P06AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (38827446071250000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 38827446071250000000 < (315967421403140465117 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G037082P06AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (38827446071250000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (315967421403140465117 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (315967421403140465117 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 38827446071250000000 * (315967421403140465117 : Int) = (38827446071250000000 : Int) * 1 * (315967421403140465117 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G037082P06AtanMagnitude) = N3.frac (38827446071250000000) (315967421403140465117) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G037082P06AtanReduced = N3.frac (38827446071250000000) (315967421403140465117) := by simp only [q11EdgeS005G037082P06AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (315967421403140465117 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (315967421403140465117 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (38827446071250000000 : Int) * 315967421403140465117 = (38827446071250000000 : Int) * 315967421403140465117 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G037082P06AtanMagnitude) = q11EdgeS005G037082P06AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G037082P06AtanIndex_exact : atIdx q11EdgeS005G037082P06AtanReduced = q11EdgeS005G037082P06AtanIndex := by
  have hBridge1 : q11EdgeS005G037082P06AtanReduced = N3.frac (38827446071250000000) (315967421403140465117) := by simp only [q11EdgeS005G037082P06AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (315967421403140465117 : Int) := by decide +kernel
  have hInt11 : 0 < (8 : Int) := by decide +kernel
  have hInt12 : (38827446071250000000 : Int) * 8 < (1 : Int) * 315967421403140465117 := by decide +kernel
  have hBridge13 : q11EdgeS005G037082P06AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS005G037082P06AtanIndex]
theorem q11EdgeS005G037082P06AtanRatio_exact : (q11EdgeS005G037082P06AtanReduced - (q11EdgeS005G037082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS005G037082P06AtanReduced * ((q11EdgeS005G037082P06AtanIndex : Rat) / 4)) = q11EdgeS005G037082P06AtanRatio := by
  have hBridge1 : q11EdgeS005G037082P06AtanReduced = N3.frac (38827446071250000000) (315967421403140465117) := by simp only [q11EdgeS005G037082P06AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS005G037082P06AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS005G037082P06AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS005G037082P06AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G037082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (315967421403140465117 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (315967421403140465117 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((38827446071250000000 : Int) * 1 - (0 : Int) * 315967421403140465117) * (315967421403140465117 : Int) = (38827446071250000000 : Int) * 315967421403140465117 * 1 := by decide +kernel
  have hBridge16 : (q11EdgeS005G037082P06AtanReduced - ((q11EdgeS005G037082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (38827446071250000000) (315967421403140465117) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (315967421403140465117 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (38827446071250000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 315967421403140465117 * 1 := by decide +kernel
  have hBridge22 : (q11EdgeS005G037082P06AtanReduced * ((q11EdgeS005G037082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G037082P06AtanReduced * ((q11EdgeS005G037082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (315967421403140465117 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (315967421403140465117 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (38827446071250000000 : Int) * 1 * (315967421403140465117 : Int) = (38827446071250000000 : Int) * 315967421403140465117 * (1 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G037082P06AtanReduced - ((q11EdgeS005G037082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G037082P06AtanReduced * ((q11EdgeS005G037082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (38827446071250000000) (315967421403140465117) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G037082P06AtanRatio = N3.frac (38827446071250000000) (315967421403140465117) := by simp only [q11EdgeS005G037082P06AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (315967421403140465117 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (315967421403140465117 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (38827446071250000000 : Int) * 315967421403140465117 = (38827446071250000000 : Int) * 315967421403140465117 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G037082P06AtanReduced - ((q11EdgeS005G037082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G037082P06AtanReduced * ((q11EdgeS005G037082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G037082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G037082P06AtanDown_exact : rdn q11EdgeS005G037082P06AtanRatio = q11EdgeS005G037082P06AtanDown := by
  have hBridge1 : q11EdgeS005G037082P06AtanRatio = N3.frac (38827446071250000000) (315967421403140465117) := by simp only [q11EdgeS005G037082P06AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (315967421403140465117 : Nat) := by decide +kernel
  have hInt3 : (135112753848 : Int) * 315967421403140465117 ≤ (38827446071250000000 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (38827446071250000000 : Int) * 1099511627776 < ((135112753848 : Int)+1) * 315967421403140465117 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G037082P06AtanRatio) = N3.frac (135112753848) 1099511627776 := root129_rdn_cert (135112753848 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G037082P06AtanDown = N3.frac (16889094231) (137438953472) := by simp only [q11EdgeS005G037082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (135112753848 : Int) * 137438953472 = (16889094231 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G037082P06AtanRatio) = q11EdgeS005G037082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G037082P06AtanUp_exact : rup q11EdgeS005G037082P06AtanRatio = q11EdgeS005G037082P06AtanUp := by
  have hBridge1 : q11EdgeS005G037082P06AtanRatio = N3.frac (38827446071250000000) (315967421403140465117) := by simp only [q11EdgeS005G037082P06AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (315967421403140465117 : Nat) := by decide +kernel
  have hInt3 : ((135112753849 : Int)-1) * 315967421403140465117 < (38827446071250000000 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (38827446071250000000 : Int) * 1099511627776 ≤ (135112753849 : Int) * 315967421403140465117 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G037082P06AtanRatio) = N3.frac (135112753849) 1099511627776 := root129_rup_cert (135112753849 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G037082P06AtanUp = N3.frac (135112753849) (1099511627776) := by simp only [q11EdgeS005G037082P06AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (135112753849 : Int) * 1099511627776 = (135112753849 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G037082P06AtanRatio) = q11EdgeS005G037082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G037082P06AtanH0 : Rat := ((921270720411063196957195190827860692196589329843434389662441151329046948457650592924730780034014358689915146087533 : Rat) / (385 * 2 ^ 370))
def q11EdgeS005G037082P06AtanH1 : Rat := ((48576809733194713607528133081108297917344307603305463171936260958710538249866886910810773161 : Rat) / (1155 * 2 ^ 296))
def q11EdgeS005G037082P06AtanH2 : Rat := ((513446139825823768995046822119291072740047577270041288512288746280653 : Rat) / (385 * 2 ^ 222))
def q11EdgeS005G037082P06AtanH3 : Rat := ((3879402850098622050525721931266906293099279591 : Rat) / (77 * 2 ^ 148))
def q11EdgeS005G037082P06AtanH4 : Rat := ((205216951710772012070375 : Rat) / (99 * 2 ^ 74))
def q11EdgeS005G037082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G037082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G037082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G037082P06AtanP1 : Rat := ((285241503943597481361 : Rat) / (1 * 2 ^ 74))
def q11EdgeS005G037082P06AtanP2 : Rat := ((81362715572005337511228457996822742412321 : Rat) / (1 * 2 ^ 148))
def q11EdgeS005G037082P06AtanP3 : Rat := ((23208023354693960686160735651029997293142006839093968974248881 : Rat) / (1 * 2 ^ 222))
def q11EdgeS005G037082P06AtanP4 : Rat := ((6619891485251039835999886797104301455104583694486888119928225027814463778372607041 : Rat) / (1 * 2 ^ 296))
def q11EdgeS005G037082P06AtanP5 : Rat := ((1888267803196421867499491885891658673647854556260705372085427090258880101623033518082378330282974862801 : Rat) / (1 * 2 ^ 370))
def q11EdgeS005G037082P06AtanP6 : Rat := ((538612348032020320938834016607785821708925660526007081702671330815450977784024901473169428671561408148315704860498129752161 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS005G037082P06AtanH6_exact : hsum (-q11EdgeS005G037082P06AtanDown ^ 2) 6 0 = q11EdgeS005G037082P06AtanH6 := by
  have hBridge1 : q11EdgeS005G037082P06AtanDown = N3.frac (16889094231) (137438953472) := by simp only [q11EdgeS005G037082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16889094231 : Int) * (16889094231 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (285241503943597481361 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G037082P06AtanDown * q11EdgeS005G037082P06AtanDown) = N3.frac (285241503943597481361) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082P06AtanDown ^ 2) = (q11EdgeS005G037082P06AtanDown * q11EdgeS005G037082P06AtanDown) := pow_two q11EdgeS005G037082P06AtanDown
  have hBridge8 : (q11EdgeS005G037082P06AtanDown ^ 2) = N3.frac (285241503943597481361) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G037082P06AtanDown ^ 2)) = N3.frac (-285241503943597481361) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (285241503943597481361) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G037082P06AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G037082P06AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G037082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G037082P06AtanH5_exact : hsum (-q11EdgeS005G037082P06AtanDown ^ 2) 5 1 = q11EdgeS005G037082P06AtanH5 := by
  have hBridge1 : q11EdgeS005G037082P06AtanDown = N3.frac (16889094231) (137438953472) := by simp only [q11EdgeS005G037082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16889094231 : Int) * (16889094231 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (285241503943597481361 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G037082P06AtanDown * q11EdgeS005G037082P06AtanDown) = N3.frac (285241503943597481361) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082P06AtanDown ^ 2) = (q11EdgeS005G037082P06AtanDown * q11EdgeS005G037082P06AtanDown) := pow_two q11EdgeS005G037082P06AtanDown
  have hBridge8 : (q11EdgeS005G037082P06AtanDown ^ 2) = N3.frac (285241503943597481361) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G037082P06AtanDown ^ 2)) = N3.frac (-285241503943597481361) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (285241503943597481361) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G037082P06AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G037082P06AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G037082P06AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G037082P06AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-285241503943597481361 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G037082P06AtanDown ^ 2)) * q11EdgeS005G037082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G037082P06AtanDown ^ 2)) * q11EdgeS005G037082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G037082P06AtanDown ^ 2)) * q11EdgeS005G037082P06AtanH6)) = q11EdgeS005G037082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G037082P06AtanDown ^ 2) 5 0 q11EdgeS005G037082P06AtanH6 q11EdgeS005G037082P06AtanH5 q11EdgeS005G037082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_6de5bee6ae558e85 : q11EdgeS005G037082P06AtanH4 = N3.frac (205216951710772012070375) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS005G037082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082P06AtanH4_exact : hsum (-q11EdgeS005G037082P06AtanDown ^ 2) 4 2 = q11EdgeS005G037082P06AtanH4 := by
  have hBridge1 : q11EdgeS005G037082P06AtanDown = N3.frac (16889094231) (137438953472) := by simp only [q11EdgeS005G037082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16889094231 : Int) * (16889094231 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (285241503943597481361 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G037082P06AtanDown * q11EdgeS005G037082P06AtanDown) = N3.frac (285241503943597481361) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082P06AtanDown ^ 2) = (q11EdgeS005G037082P06AtanDown * q11EdgeS005G037082P06AtanDown) := pow_two q11EdgeS005G037082P06AtanDown
  have hBridge8 : (q11EdgeS005G037082P06AtanDown ^ 2) = N3.frac (285241503943597481361) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G037082P06AtanDown ^ 2)) = N3.frac (-285241503943597481361) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (285241503943597481361) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G037082P06AtanH4 = N3.frac (205216951710772012070375) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_6de5bee6ae558e85
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G037082P06AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G037082P06AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-285241503943597481361 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-285241503943597481361 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G037082P06AtanDown ^ 2)) * q11EdgeS005G037082P06AtanH5) = N3.frac (-285241503943597481361) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-285241503943597481361 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (205216951710772012070375 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G037082P06AtanDown ^ 2)) * q11EdgeS005G037082P06AtanH5)) = N3.frac (205216951710772012070375) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (205216951710772012070375 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (205216951710772012070375 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G037082P06AtanDown ^ 2)) * q11EdgeS005G037082P06AtanH5)) = q11EdgeS005G037082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G037082P06AtanDown ^ 2) 4 1 q11EdgeS005G037082P06AtanH5 q11EdgeS005G037082P06AtanH4 q11EdgeS005G037082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_73040b9cb80fe7bc : q11EdgeS005G037082P06AtanH3 = N3.frac (3879402850098622050525721931266906293099279591) (((77 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS005G037082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082P06AtanH3_exact : hsum (-q11EdgeS005G037082P06AtanDown ^ 2) 3 3 = q11EdgeS005G037082P06AtanH3 := by
  have hBridge1 : q11EdgeS005G037082P06AtanDown = N3.frac (16889094231) (137438953472) := by simp only [q11EdgeS005G037082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16889094231 : Int) * (16889094231 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (285241503943597481361 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G037082P06AtanDown * q11EdgeS005G037082P06AtanDown) = N3.frac (285241503943597481361) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082P06AtanDown ^ 2) = (q11EdgeS005G037082P06AtanDown * q11EdgeS005G037082P06AtanDown) := pow_two q11EdgeS005G037082P06AtanDown
  have hBridge8 : (q11EdgeS005G037082P06AtanDown ^ 2) = N3.frac (285241503943597481361) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G037082P06AtanDown ^ 2)) = N3.frac (-285241503943597481361) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (285241503943597481361) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G037082P06AtanH3 = N3.frac (3879402850098622050525721931266906293099279591) (((77 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_73040b9cb80fe7bc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G037082P06AtanH4 = N3.frac (205216951710772012070375) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_6de5bee6ae558e85
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-285241503943597481361 : Int) * (205216951710772012070375 : Int) * (((11 * 2 ^ 148 : Nat) : Int) : Int) = (-6504043548966803197794926388457904564753375 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G037082P06AtanDown ^ 2)) * q11EdgeS005G037082P06AtanH4) = N3.frac (-6504043548966803197794926388457904564753375) (((11 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 148 : Nat) : Int) + (-6504043548966803197794926388457904564753375 : Int) * 7) * (((77 * 2 ^ 148 : Nat) : Int) : Int) = (3879402850098622050525721931266906293099279591 : Int) * 7 * ((11 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G037082P06AtanDown ^ 2)) * q11EdgeS005G037082P06AtanH4)) = N3.frac (3879402850098622050525721931266906293099279591) (((77 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (3879402850098622050525721931266906293099279591 : Int) * ((77 * 2 ^ 148 : Nat) : Int) = (3879402850098622050525721931266906293099279591 : Int) * ((77 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G037082P06AtanDown ^ 2)) * q11EdgeS005G037082P06AtanH4)) = q11EdgeS005G037082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G037082P06AtanDown ^ 2) 3 2 q11EdgeS005G037082P06AtanH4 q11EdgeS005G037082P06AtanH3 q11EdgeS005G037082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_674a6bf305f8148e : q11EdgeS005G037082P06AtanH2 = N3.frac (513446139825823768995046822119291072740047577270041288512288746280653) (((385 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS005G037082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082P06AtanH2_exact : hsum (-q11EdgeS005G037082P06AtanDown ^ 2) 2 4 = q11EdgeS005G037082P06AtanH2 := by
  have hBridge1 : q11EdgeS005G037082P06AtanDown = N3.frac (16889094231) (137438953472) := by simp only [q11EdgeS005G037082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16889094231 : Int) * (16889094231 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (285241503943597481361 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G037082P06AtanDown * q11EdgeS005G037082P06AtanDown) = N3.frac (285241503943597481361) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082P06AtanDown ^ 2) = (q11EdgeS005G037082P06AtanDown * q11EdgeS005G037082P06AtanDown) := pow_two q11EdgeS005G037082P06AtanDown
  have hBridge8 : (q11EdgeS005G037082P06AtanDown ^ 2) = N3.frac (285241503943597481361) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G037082P06AtanDown ^ 2)) = N3.frac (-285241503943597481361) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (285241503943597481361) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G037082P06AtanH2 = N3.frac (513446139825823768995046822119291072740047577270041288512288746280653) (((385 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_674a6bf305f8148e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G037082P06AtanH3 = N3.frac (3879402850098622050525721931266906293099279591) (((77 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_73040b9cb80fe7bc
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-285241503943597481361 : Int) * (3879402850098622050525721931266906293099279591 : Int) * (((77 * 2 ^ 222 : Nat) : Int) : Int) = (-1106566703365209410458643661167363545493490572772946349791150203351 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((77 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G037082P06AtanDown ^ 2)) * q11EdgeS005G037082P06AtanH3) = N3.frac (-1106566703365209410458643661167363545493490572772946349791150203351) (((77 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 222 : Nat) : Int) + (-1106566703365209410458643661167363545493490572772946349791150203351 : Int) * 5) * (((385 * 2 ^ 222 : Nat) : Int) : Int) = (513446139825823768995046822119291072740047577270041288512288746280653 : Int) * 5 * ((77 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G037082P06AtanDown ^ 2)) * q11EdgeS005G037082P06AtanH3)) = N3.frac (513446139825823768995046822119291072740047577270041288512288746280653) (((385 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (513446139825823768995046822119291072740047577270041288512288746280653 : Int) * ((385 * 2 ^ 222 : Nat) : Int) = (513446139825823768995046822119291072740047577270041288512288746280653 : Int) * ((385 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G037082P06AtanDown ^ 2)) * q11EdgeS005G037082P06AtanH3)) = q11EdgeS005G037082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G037082P06AtanDown ^ 2) 2 3 q11EdgeS005G037082P06AtanH3 q11EdgeS005G037082P06AtanH2 q11EdgeS005G037082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_80bd665c5e236c15 : q11EdgeS005G037082P06AtanH1 = N3.frac (48576809733194713607528133081108297917344307603305463171936260958710538249866886910810773161) (((1155 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS005G037082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082P06AtanH1_exact : hsum (-q11EdgeS005G037082P06AtanDown ^ 2) 1 5 = q11EdgeS005G037082P06AtanH1 := by
  have hBridge1 : q11EdgeS005G037082P06AtanDown = N3.frac (16889094231) (137438953472) := by simp only [q11EdgeS005G037082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16889094231 : Int) * (16889094231 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (285241503943597481361 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G037082P06AtanDown * q11EdgeS005G037082P06AtanDown) = N3.frac (285241503943597481361) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082P06AtanDown ^ 2) = (q11EdgeS005G037082P06AtanDown * q11EdgeS005G037082P06AtanDown) := pow_two q11EdgeS005G037082P06AtanDown
  have hBridge8 : (q11EdgeS005G037082P06AtanDown ^ 2) = N3.frac (285241503943597481361) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G037082P06AtanDown ^ 2)) = N3.frac (-285241503943597481361) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (285241503943597481361) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G037082P06AtanH1 = N3.frac (48576809733194713607528133081108297917344307603305463171936260958710538249866886910810773161) (((1155 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_80bd665c5e236c15
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G037082P06AtanH2 = N3.frac (513446139825823768995046822119291072740047577270041288512288746280653) (((385 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_674a6bf305f8148e
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-285241503943597481361 : Int) * (513446139825823768995046822119291072740047577270041288512288746280653 : Int) * (((385 * 2 ^ 296 : Nat) : Int) : Int) = (-146456149117952614435447098747454694318883539760375952998622867959753925229467527242408733 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((385 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G037082P06AtanDown ^ 2)) * q11EdgeS005G037082P06AtanH2) = N3.frac (-146456149117952614435447098747454694318883539760375952998622867959753925229467527242408733) (((385 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 296 : Nat) : Int) + (-146456149117952614435447098747454694318883539760375952998622867959753925229467527242408733 : Int) * 3) * (((1155 * 2 ^ 296 : Nat) : Int) : Int) = (48576809733194713607528133081108297917344307603305463171936260958710538249866886910810773161 : Int) * 3 * ((385 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G037082P06AtanDown ^ 2)) * q11EdgeS005G037082P06AtanH2)) = N3.frac (48576809733194713607528133081108297917344307603305463171936260958710538249866886910810773161) (((1155 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (48576809733194713607528133081108297917344307603305463171936260958710538249866886910810773161 : Int) * ((1155 * 2 ^ 296 : Nat) : Int) = (48576809733194713607528133081108297917344307603305463171936260958710538249866886910810773161 : Int) * ((1155 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G037082P06AtanDown ^ 2)) * q11EdgeS005G037082P06AtanH2)) = q11EdgeS005G037082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G037082P06AtanDown ^ 2) 1 4 q11EdgeS005G037082P06AtanH2 q11EdgeS005G037082P06AtanH1 q11EdgeS005G037082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_a4dc1fa97b1e146a : q11EdgeS005G037082P06AtanH0 = N3.frac (921270720411063196957195190827860692196589329843434389662441151329046948457650592924730780034014358689915146087533) (((385 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS005G037082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082P06AtanH0_exact : hsum (-q11EdgeS005G037082P06AtanDown ^ 2) 0 6 = q11EdgeS005G037082P06AtanH0 := by
  have hBridge1 : q11EdgeS005G037082P06AtanDown = N3.frac (16889094231) (137438953472) := by simp only [q11EdgeS005G037082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16889094231 : Int) * (16889094231 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (285241503943597481361 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G037082P06AtanDown * q11EdgeS005G037082P06AtanDown) = N3.frac (285241503943597481361) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082P06AtanDown ^ 2) = (q11EdgeS005G037082P06AtanDown * q11EdgeS005G037082P06AtanDown) := pow_two q11EdgeS005G037082P06AtanDown
  have hBridge8 : (q11EdgeS005G037082P06AtanDown ^ 2) = N3.frac (285241503943597481361) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G037082P06AtanDown ^ 2)) = N3.frac (-285241503943597481361) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (285241503943597481361) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G037082P06AtanH0 = N3.frac (921270720411063196957195190827860692196589329843434389662441151329046948457650592924730780034014358689915146087533) (((385 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_a4dc1fa97b1e146a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G037082P06AtanH1 = N3.frac (48576809733194713607528133081108297917344307603305463171936260958710538249866886910810773161) (((1155 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_80bd665c5e236c15
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-285241503943597481361 : Int) * (48576809733194713607528133081108297917344307603305463171936260958710538249866886910810773161 : Int) * (((385 * 2 ^ 370 : Nat) : Int) : Int) = (-4618707421692814805953639650367537475999758238181636165201241287811137603532639826397913089196854793394898850707 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1155 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G037082P06AtanDown ^ 2)) * q11EdgeS005G037082P06AtanH1) = N3.frac (-4618707421692814805953639650367537475999758238181636165201241287811137603532639826397913089196854793394898850707) (((385 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 370 : Nat) : Int) + (-4618707421692814805953639650367537475999758238181636165201241287811137603532639826397913089196854793394898850707 : Int) * 1) * (((385 * 2 ^ 370 : Nat) : Int) : Int) = (921270720411063196957195190827860692196589329843434389662441151329046948457650592924730780034014358689915146087533 : Int) * 1 * ((385 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G037082P06AtanDown ^ 2)) * q11EdgeS005G037082P06AtanH1)) = N3.frac (921270720411063196957195190827860692196589329843434389662441151329046948457650592924730780034014358689915146087533) (((385 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (921270720411063196957195190827860692196589329843434389662441151329046948457650592924730780034014358689915146087533 : Int) * ((385 * 2 ^ 370 : Nat) : Int) = (921270720411063196957195190827860692196589329843434389662441151329046948457650592924730780034014358689915146087533 : Int) * ((385 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G037082P06AtanDown ^ 2)) * q11EdgeS005G037082P06AtanH1)) = q11EdgeS005G037082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G037082P06AtanDown ^ 2) 0 5 q11EdgeS005G037082P06AtanH1 q11EdgeS005G037082P06AtanH0 q11EdgeS005G037082P06AtanH1_exact hBridge33
theorem q11EdgeS005G037082P06AtanP0_exact : (q11EdgeS005G037082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G037082P06AtanP0 := by
  have hBridge1 : q11EdgeS005G037082P06AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G037082P06AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G037082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_b77a1bba5cda46de : q11EdgeS005G037082P06AtanP1 = N3.frac (285241503943597481361) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS005G037082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082P06AtanP1_exact : (q11EdgeS005G037082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G037082P06AtanP1 := by
  have hBridge1 : q11EdgeS005G037082P06AtanP1 = N3.frac (285241503943597481361) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_b77a1bba5cda46de
  have hBridge2 : q11EdgeS005G037082P06AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G037082P06AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G037082P06AtanDown = N3.frac (16889094231) (137438953472) := by simp only [q11EdgeS005G037082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16889094231 : Int) * (16889094231 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (285241503943597481361 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G037082P06AtanDown * q11EdgeS005G037082P06AtanDown) = N3.frac (285241503943597481361) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G037082P06AtanDown ^ 2) = (q11EdgeS005G037082P06AtanDown * q11EdgeS005G037082P06AtanDown) := pow_two q11EdgeS005G037082P06AtanDown
  have hBridge10 : (q11EdgeS005G037082P06AtanDown ^ 2) = N3.frac (285241503943597481361) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (285241503943597481361 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (285241503943597481361 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G037082P06AtanP0 * (q11EdgeS005G037082P06AtanDown ^ 2)) = N3.frac (285241503943597481361) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (285241503943597481361 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (285241503943597481361 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G037082P06AtanP0 * (q11EdgeS005G037082P06AtanDown ^ 2)) = q11EdgeS005G037082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G037082P06AtanDown ^ 2) 0 q11EdgeS005G037082P06AtanP0 q11EdgeS005G037082P06AtanP1 q11EdgeS005G037082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_161d817486b6f917 : q11EdgeS005G037082P06AtanP2 = N3.frac (81362715572005337511228457996822742412321) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS005G037082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082P06AtanP2_exact : (q11EdgeS005G037082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G037082P06AtanP2 := by
  have hBridge1 : q11EdgeS005G037082P06AtanP2 = N3.frac (81362715572005337511228457996822742412321) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_161d817486b6f917
  have hBridge2 : q11EdgeS005G037082P06AtanP1 = N3.frac (285241503943597481361) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_b77a1bba5cda46de
  have hBridge3 : q11EdgeS005G037082P06AtanDown = N3.frac (16889094231) (137438953472) := by simp only [q11EdgeS005G037082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16889094231 : Int) * (16889094231 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (285241503943597481361 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G037082P06AtanDown * q11EdgeS005G037082P06AtanDown) = N3.frac (285241503943597481361) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G037082P06AtanDown ^ 2) = (q11EdgeS005G037082P06AtanDown * q11EdgeS005G037082P06AtanDown) := pow_two q11EdgeS005G037082P06AtanDown
  have hBridge10 : (q11EdgeS005G037082P06AtanDown ^ 2) = N3.frac (285241503943597481361) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (285241503943597481361 : Int) * (285241503943597481361 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (81362715572005337511228457996822742412321 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G037082P06AtanP1 * (q11EdgeS005G037082P06AtanDown ^ 2)) = N3.frac (81362715572005337511228457996822742412321) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (81362715572005337511228457996822742412321 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (81362715572005337511228457996822742412321 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G037082P06AtanP1 * (q11EdgeS005G037082P06AtanDown ^ 2)) = q11EdgeS005G037082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G037082P06AtanDown ^ 2) 1 q11EdgeS005G037082P06AtanP1 q11EdgeS005G037082P06AtanP2 q11EdgeS005G037082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_829bec5a31b190ed : q11EdgeS005G037082P06AtanP3 = N3.frac (23208023354693960686160735651029997293142006839093968974248881) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS005G037082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082P06AtanP3_exact : (q11EdgeS005G037082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G037082P06AtanP3 := by
  have hBridge1 : q11EdgeS005G037082P06AtanP3 = N3.frac (23208023354693960686160735651029997293142006839093968974248881) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_829bec5a31b190ed
  have hBridge2 : q11EdgeS005G037082P06AtanP2 = N3.frac (81362715572005337511228457996822742412321) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_161d817486b6f917
  have hBridge3 : q11EdgeS005G037082P06AtanDown = N3.frac (16889094231) (137438953472) := by simp only [q11EdgeS005G037082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16889094231 : Int) * (16889094231 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (285241503943597481361 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G037082P06AtanDown * q11EdgeS005G037082P06AtanDown) = N3.frac (285241503943597481361) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G037082P06AtanDown ^ 2) = (q11EdgeS005G037082P06AtanDown * q11EdgeS005G037082P06AtanDown) := pow_two q11EdgeS005G037082P06AtanDown
  have hBridge10 : (q11EdgeS005G037082P06AtanDown ^ 2) = N3.frac (285241503943597481361) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (81362715572005337511228457996822742412321 : Int) * (285241503943597481361 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (23208023354693960686160735651029997293142006839093968974248881 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G037082P06AtanP2 * (q11EdgeS005G037082P06AtanDown ^ 2)) = N3.frac (23208023354693960686160735651029997293142006839093968974248881) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (23208023354693960686160735651029997293142006839093968974248881 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (23208023354693960686160735651029997293142006839093968974248881 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G037082P06AtanP2 * (q11EdgeS005G037082P06AtanDown ^ 2)) = q11EdgeS005G037082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G037082P06AtanDown ^ 2) 2 q11EdgeS005G037082P06AtanP2 q11EdgeS005G037082P06AtanP3 q11EdgeS005G037082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_6bbf83e7c1a09650 : q11EdgeS005G037082P06AtanP4 = N3.frac (6619891485251039835999886797104301455104583694486888119928225027814463778372607041) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS005G037082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082P06AtanP4_exact : (q11EdgeS005G037082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G037082P06AtanP4 := by
  have hBridge1 : q11EdgeS005G037082P06AtanP4 = N3.frac (6619891485251039835999886797104301455104583694486888119928225027814463778372607041) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_6bbf83e7c1a09650
  have hBridge2 : q11EdgeS005G037082P06AtanP3 = N3.frac (23208023354693960686160735651029997293142006839093968974248881) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_829bec5a31b190ed
  have hBridge3 : q11EdgeS005G037082P06AtanDown = N3.frac (16889094231) (137438953472) := by simp only [q11EdgeS005G037082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16889094231 : Int) * (16889094231 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (285241503943597481361 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G037082P06AtanDown * q11EdgeS005G037082P06AtanDown) = N3.frac (285241503943597481361) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G037082P06AtanDown ^ 2) = (q11EdgeS005G037082P06AtanDown * q11EdgeS005G037082P06AtanDown) := pow_two q11EdgeS005G037082P06AtanDown
  have hBridge10 : (q11EdgeS005G037082P06AtanDown ^ 2) = N3.frac (285241503943597481361) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (23208023354693960686160735651029997293142006839093968974248881 : Int) * (285241503943597481361 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (6619891485251039835999886797104301455104583694486888119928225027814463778372607041 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G037082P06AtanP3 * (q11EdgeS005G037082P06AtanDown ^ 2)) = N3.frac (6619891485251039835999886797104301455104583694486888119928225027814463778372607041) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6619891485251039835999886797104301455104583694486888119928225027814463778372607041 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (6619891485251039835999886797104301455104583694486888119928225027814463778372607041 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G037082P06AtanP3 * (q11EdgeS005G037082P06AtanDown ^ 2)) = q11EdgeS005G037082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G037082P06AtanDown ^ 2) 3 q11EdgeS005G037082P06AtanP3 q11EdgeS005G037082P06AtanP4 q11EdgeS005G037082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_aa73fab34f765bbf : q11EdgeS005G037082P06AtanP5 = N3.frac (1888267803196421867499491885891658673647854556260705372085427090258880101623033518082378330282974862801) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS005G037082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082P06AtanP5_exact : (q11EdgeS005G037082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G037082P06AtanP5 := by
  have hBridge1 : q11EdgeS005G037082P06AtanP5 = N3.frac (1888267803196421867499491885891658673647854556260705372085427090258880101623033518082378330282974862801) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_aa73fab34f765bbf
  have hBridge2 : q11EdgeS005G037082P06AtanP4 = N3.frac (6619891485251039835999886797104301455104583694486888119928225027814463778372607041) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_6bbf83e7c1a09650
  have hBridge3 : q11EdgeS005G037082P06AtanDown = N3.frac (16889094231) (137438953472) := by simp only [q11EdgeS005G037082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16889094231 : Int) * (16889094231 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (285241503943597481361 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G037082P06AtanDown * q11EdgeS005G037082P06AtanDown) = N3.frac (285241503943597481361) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G037082P06AtanDown ^ 2) = (q11EdgeS005G037082P06AtanDown * q11EdgeS005G037082P06AtanDown) := pow_two q11EdgeS005G037082P06AtanDown
  have hBridge10 : (q11EdgeS005G037082P06AtanDown ^ 2) = N3.frac (285241503943597481361) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6619891485251039835999886797104301455104583694486888119928225027814463778372607041 : Int) * (285241503943597481361 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (1888267803196421867499491885891658673647854556260705372085427090258880101623033518082378330282974862801 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G037082P06AtanP4 * (q11EdgeS005G037082P06AtanDown ^ 2)) = N3.frac (1888267803196421867499491885891658673647854556260705372085427090258880101623033518082378330282974862801) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1888267803196421867499491885891658673647854556260705372085427090258880101623033518082378330282974862801 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (1888267803196421867499491885891658673647854556260705372085427090258880101623033518082378330282974862801 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G037082P06AtanP4 * (q11EdgeS005G037082P06AtanDown ^ 2)) = q11EdgeS005G037082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G037082P06AtanDown ^ 2) 4 q11EdgeS005G037082P06AtanP4 q11EdgeS005G037082P06AtanP5 q11EdgeS005G037082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_c90975182121deb4 : q11EdgeS005G037082P06AtanP6 = N3.frac (538612348032020320938834016607785821708925660526007081702671330815450977784024901473169428671561408148315704860498129752161) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS005G037082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082P06AtanP6_exact : (q11EdgeS005G037082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G037082P06AtanP6 := by
  have hBridge1 : q11EdgeS005G037082P06AtanP6 = N3.frac (538612348032020320938834016607785821708925660526007081702671330815450977784024901473169428671561408148315704860498129752161) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_c90975182121deb4
  have hBridge2 : q11EdgeS005G037082P06AtanP5 = N3.frac (1888267803196421867499491885891658673647854556260705372085427090258880101623033518082378330282974862801) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_aa73fab34f765bbf
  have hBridge3 : q11EdgeS005G037082P06AtanDown = N3.frac (16889094231) (137438953472) := by simp only [q11EdgeS005G037082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16889094231 : Int) * (16889094231 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (285241503943597481361 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G037082P06AtanDown * q11EdgeS005G037082P06AtanDown) = N3.frac (285241503943597481361) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G037082P06AtanDown ^ 2) = (q11EdgeS005G037082P06AtanDown * q11EdgeS005G037082P06AtanDown) := pow_two q11EdgeS005G037082P06AtanDown
  have hBridge10 : (q11EdgeS005G037082P06AtanDown ^ 2) = N3.frac (285241503943597481361) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1888267803196421867499491885891658673647854556260705372085427090258880101623033518082378330282974862801 : Int) * (285241503943597481361 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (538612348032020320938834016607785821708925660526007081702671330815450977784024901473169428671561408148315704860498129752161 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G037082P06AtanP5 * (q11EdgeS005G037082P06AtanDown ^ 2)) = N3.frac (538612348032020320938834016607785821708925660526007081702671330815450977784024901473169428671561408148315704860498129752161) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (538612348032020320938834016607785821708925660526007081702671330815450977784024901473169428671561408148315704860498129752161 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (538612348032020320938834016607785821708925660526007081702671330815450977784024901473169428671561408148315704860498129752161 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G037082P06AtanP5 * (q11EdgeS005G037082P06AtanDown ^ 2)) = q11EdgeS005G037082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G037082P06AtanDown ^ 2) 5 q11EdgeS005G037082P06AtanP5 q11EdgeS005G037082P06AtanP6 q11EdgeS005G037082P06AtanP5_exact hBridge19
def q11EdgeS005G037082P06AtanSeries : QI := ⟨((3820820708827052735020602939334509676499002586643142391480426766371054479442100802032345465551157991062823443739573414744870777985833236851744595081 : Rat) / (5005 * 2 ^ 481)), ((3820820708862477704344985458767099699878066366501007710667413167446898229722034548685074724315589012202526413413102783506876921303634765012998529911 : Rat) / (5005 * 2 ^ 481))⟩
def q11EdgeS005G037082P06AtanShifted : QI := ⟨((3820820708827052735020602939334509676499002586643142391480426766371054479442100802032345465551157991062823443739573414744870777985833236851744595081 : Rat) / (5005 * 2 ^ 481)), ((3820820708862477704344985458767099699878066366501007710667413167446898229722034548685074724315589012202526413413102783506876921303634765012998529911 : Rat) / (5005 * 2 ^ 481))⟩
def q11EdgeS005G037082P06AtanPositive : QI := ⟨((863352339989360807132992391629762270338474721158202020497443917759246999413502886377751384875677022042509734075424184810371058802045042510786406478115144553702821 : Rat) / (95462799072265625 * 2 ^ 481)), ((863352339990036484804055357678497038911467288625109775257989719648976033005353826175762766297574152826100514145383007860270264605352154816182889060450585736403547 : Rat) / (95462799072265625 * 2 ^ 481))⟩
def q11EdgeS005G037082P06AtanValue : QI := ⟨((-99541879305 : Rat) / 68719476736), ((-796335034439 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_255630c070fb60a1 : q11EdgeS005G037082P06AtanSeries.lo = N3.frac (3820820708827052735020602939334509676499002586643142391480426766371054479442100802032345465551157991062823443739573414744870777985833236851744595081) (((5005 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G037082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_25964c7481411375 : q11EdgeS005G037082P06AtanSeries.hi = N3.frac (3820820708862477704344985458767099699878066366501007710667413167446898229722034548685074724315589012202526413413102783506876921303634765012998529911) (((5005 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G037082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082P06AtanSeries_exact : atser q11EdgeS005G037082P06AtanRatio = q11EdgeS005G037082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G037082P06AtanRatio q11EdgeS005G037082P06AtanDown q11EdgeS005G037082P06AtanUp q11EdgeS005G037082P06AtanH0 q11EdgeS005G037082P06AtanP6 q11EdgeS005G037082P06AtanSeries
    q11EdgeS005G037082P06AtanDown_exact q11EdgeS005G037082P06AtanUp_exact q11EdgeS005G037082P06AtanH0_exact q11EdgeS005G037082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G037082P06AtanDown = N3.frac (16889094231) (137438953472) := by simp only [q11EdgeS005G037082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G037082P06AtanUp = N3.frac (135112753849) (1099511627776) := by simp only [q11EdgeS005G037082P06AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G037082P06AtanH0 = N3.frac (921270720411063196957195190827860692196589329843434389662441151329046948457650592924730780034014358689915146087533) (((385 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_a4dc1fa97b1e146a
  have hBridge7 : q11EdgeS005G037082P06AtanP6 = N3.frac (538612348032020320938834016607785821708925660526007081702671330815450977784024901473169428671561408148315704860498129752161) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_c90975182121deb4
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (137438953472 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 137438953472 ≤ (16889094231 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G037082P06AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (16889094231 : Int) * (921270720411063196957195190827860692196589329843434389662441151329046948457650592924730780034014358689915146087533 : Int) * (((385 * 2 ^ 407 : Nat) : Int) : Int) = (15559428009283701388306182051351766130649083568534903883674940886288404799924260976778800034300601889121010611666475811322123 : Int) * 137438953472 * ((385 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G037082P06AtanDown * q11EdgeS005G037082P06AtanH0) = N3.frac (15559428009283701388306182051351766130649083568534903883674940886288404799924260976778800034300601889121010611666475811322123) (((385 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (16889094231 : Int) * (538612348032020320938834016607785821708925660526007081702671330815450977784024901473169428671561408148315704860498129752161 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (9096674699892958605642830093757113711107810934397650629049732030564325634555484127430849199062433772119955163326137622983511804883191 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G037082P06AtanDown * q11EdgeS005G037082P06AtanP6) = N3.frac (9096674699892958605642830093757113711107810934397650629049732030564325634555484127430849199062433772119955163326137622983511804883191) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (9096674699892958605642830093757113711107810934397650629049732030564325634555484127430849199062433772119955163326137622983511804883191 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (9096674699892958605642830093757113711107810934397650629049732030564325634555484127430849199062433772119955163326137622983511804883191 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G037082P06AtanDown * q11EdgeS005G037082P06AtanP6) / (13 : Rat)) = N3.frac (9096674699892958605642830093757113711107810934397650629049732030564325634555484127430849199062433772119955163326137622983511804883191) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((15559428009283701388306182051351766130649083568534903883674940886288404799924260976778800034300601889121010611666475811322123 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (9096674699892958605642830093757113711107810934397650629049732030564325634555484127430849199062433772119955163326137622983511804883191 : Int) * ((385 * 2 ^ 407 : Nat) : Int)) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (3820820708827052735020602939334509676499002586643142391480426766371054479442100802032345465551157991062823443739573414744870777985833236851744595081 : Int) * ((385 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G037082P06AtanDown * q11EdgeS005G037082P06AtanH0) - ((q11EdgeS005G037082P06AtanDown * q11EdgeS005G037082P06AtanP6) / (13 : Rat))) = N3.frac (3820820708827052735020602939334509676499002586643142391480426766371054479442100802032345465551157991062823443739573414744870777985833236851744595081) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((15559428009283701388306182051351766130649083568534903883674940886288404799924260976778800034300601889121010611666475811322123 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (9096674699892958605642830093757113711107810934397650629049732030564325634555484127430849199062433772119955163326137622983511804883191 : Int) * ((385 * 2 ^ 407 : Nat) : Int)) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (3820820708834057174539520517460854655671195564200695405899912957355422773105635332770953188329279744946101517744105780220631903955530540941504652151 : Int) * ((385 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G037082P06AtanDown * q11EdgeS005G037082P06AtanH0) + ((q11EdgeS005G037082P06AtanDown * q11EdgeS005G037082P06AtanP6) / (13 : Rat))) = N3.frac (3820820708834057174539520517460854655671195564200695405899912957355422773105635332770953188329279744946101517744105780220631903955530540941504652151) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((135112753849 : Int) * 137438953472 - (16889094231 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := by decide +kernel
  have hBridge43 : (q11EdgeS005G037082P06AtanUp - q11EdgeS005G037082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((3820820708834057174539520517460854655671195564200695405899912957355422773105635332770953188329279744946101517744105780220631903955530540941504652151 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 481 : Nat) : Int)) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (3820820708862477704344985458767099699878066366501007710667413167446898229722034548685074724315589012202526413413102783506876921303634765012998529911 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G037082P06AtanDown * q11EdgeS005G037082P06AtanH0) + ((q11EdgeS005G037082P06AtanDown * q11EdgeS005G037082P06AtanP6) / (13 : Rat))) + (q11EdgeS005G037082P06AtanUp - q11EdgeS005G037082P06AtanDown)) = N3.frac (3820820708862477704344985458767099699878066366501007710667413167446898229722034548685074724315589012202526413413102783506876921303634765012998529911) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G037082P06AtanSeries.lo = N3.frac (3820820708827052735020602939334509676499002586643142391480426766371054479442100802032345465551157991062823443739573414744870777985833236851744595081) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_255630c070fb60a1
  have hBridge52 : q11EdgeS005G037082P06AtanSeries.hi = N3.frac (3820820708862477704344985458767099699878066366501007710667413167446898229722034548685074724315589012202526413413102783506876921303634765012998529911) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_25964c7481411375
  have hInt53 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (3820820708827052735020602939334509676499002586643142391480426766371054479442100802032345465551157991062823443739573414744870777985833236851744595081 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) = (3820820708827052735020602939334509676499002586643142391480426766371054479442100802032345465551157991062823443739573414744870777985833236851744595081 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G037082P06AtanDown * q11EdgeS005G037082P06AtanH0) - ((q11EdgeS005G037082P06AtanDown * q11EdgeS005G037082P06AtanP6) / (13 : Rat))) = q11EdgeS005G037082P06AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (3820820708862477704344985458767099699878066366501007710667413167446898229722034548685074724315589012202526413413102783506876921303634765012998529911 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) = (3820820708862477704344985458767099699878066366501007710667413167446898229722034548685074724315589012202526413413102783506876921303634765012998529911 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G037082P06AtanDown * q11EdgeS005G037082P06AtanH0) + ((q11EdgeS005G037082P06AtanDown * q11EdgeS005G037082P06AtanP6) / (13 : Rat))) + (q11EdgeS005G037082P06AtanUp - q11EdgeS005G037082P06AtanDown)) = q11EdgeS005G037082P06AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_42967cfd059485e8 : q11EdgeS005G037082P06AtanShifted.lo = N3.frac (3820820708827052735020602939334509676499002586643142391480426766371054479442100802032345465551157991062823443739573414744870777985833236851744595081) (((5005 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G037082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a824e6811ce87d9c : q11EdgeS005G037082P06AtanShifted.hi = N3.frac (3820820708862477704344985458767099699878066366501007710667413167446898229722034548685074724315589012202526413413102783506876921303634765012998529911) (((5005 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G037082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082P06AtanShifted_exact : atanS q11EdgeS005G037082P06AtanReduced = q11EdgeS005G037082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G037082P06AtanReduced q11EdgeS005G037082P06AtanRatio q11EdgeS005G037082P06AtanIndex q11EdgeS005G037082P06AtanSeries q11EdgeS005G037082P06AtanShifted
    q11EdgeS005G037082P06AtanIndex_exact q11EdgeS005G037082P06AtanRatio_exact q11EdgeS005G037082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G037082P06AtanSeries.lo = N3.frac (3820820708827052735020602939334509676499002586643142391480426766371054479442100802032345465551157991062823443739573414744870777985833236851744595081) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_255630c070fb60a1
  have hBridge5 : q11EdgeS005G037082P06AtanSeries.hi = N3.frac (3820820708862477704344985458767099699878066366501007710667413167446898229722034548685074724315589012202526413413102783506876921303634765012998529911) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_25964c7481411375
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) + (3820820708827052735020602939334509676499002586643142391480426766371054479442100802032345465551157991062823443739573414744870777985833236851744595081 : Int) * 1) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (3820820708827052735020602939334509676499002586643142391480426766371054479442100802032345465551157991062823443739573414744870777985833236851744595081 : Int) * 1 * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS005G037082P06AtanSeries.lo) = N3.frac (3820820708827052735020602939334509676499002586643142391480426766371054479442100802032345465551157991062823443739573414744870777985833236851744595081) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) + (3820820708862477704344985458767099699878066366501007710667413167446898229722034548685074724315589012202526413413102783506876921303634765012998529911 : Int) * 1) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (3820820708862477704344985458767099699878066366501007710667413167446898229722034548685074724315589012202526413413102783506876921303634765012998529911 : Int) * 1 * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS005G037082P06AtanSeries.hi) = N3.frac (3820820708862477704344985458767099699878066366501007710667413167446898229722034548685074724315589012202526413413102783506876921303634765012998529911) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS005G037082P06AtanShifted.lo = N3.frac (3820820708827052735020602939334509676499002586643142391480426766371054479442100802032345465551157991062823443739573414744870777985833236851744595081) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_42967cfd059485e8
  have hBridge17 : q11EdgeS005G037082P06AtanShifted.hi = N3.frac (3820820708862477704344985458767099699878066366501007710667413167446898229722034548685074724315589012202526413413102783506876921303634765012998529911) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_a824e6811ce87d9c
  have hInt18 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (3820820708827052735020602939334509676499002586643142391480426766371054479442100802032345465551157991062823443739573414744870777985833236851744595081 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) = (3820820708827052735020602939334509676499002586643142391480426766371054479442100802032345465551157991062823443739573414744870777985833236851744595081 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS005G037082P06AtanSeries.lo) = q11EdgeS005G037082P06AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (3820820708862477704344985458767099699878066366501007710667413167446898229722034548685074724315589012202526413413102783506876921303634765012998529911 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) = (3820820708862477704344985458767099699878066366501007710667413167446898229722034548685074724315589012202526413413102783506876921303634765012998529911 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS005G037082P06AtanSeries.hi) = q11EdgeS005G037082P06AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS005G037082P06AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_e67362bf07b34b57 : q11EdgeS005G037082P06AtanPositive.lo = N3.frac (863352339989360807132992391629762270338474721158202020497443917759246999413502886377751384875677022042509734075424184810371058802045042510786406478115144553702821) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G037082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_cfd508035e1d377c : q11EdgeS005G037082P06AtanPositive.hi = N3.frac (863352339990036484804055357678497038911467288625109775257989719648976033005353826175762766297574152826100514145383007860270264605352154816182889060450585736403547) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G037082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082P06AtanPositive_exact : atanP q11EdgeS005G037082P06AtanMagnitude = q11EdgeS005G037082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G037082P06AtanMagnitude q11EdgeS005G037082P06AtanReduced q11EdgeS005G037082P06AtanShifted q11EdgeS005G037082P06AtanPositive
    q11EdgeS005G037082P06AtanReduced_exact q11EdgeS005G037082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G037082P06AtanMagnitude = N3.frac (315967421403140465117) (38827446071250000000) := by simp only [q11EdgeS005G037082P06AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (38827446071250000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 38827446071250000000 < (315967421403140465117 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G037082P06AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G037082P06AtanShifted.lo = N3.frac (3820820708827052735020602939334509676499002586643142391480426766371054479442100802032345465551157991062823443739573414744870777985833236851744595081) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_42967cfd059485e8
  have hBridge24 : q11EdgeS005G037082P06AtanShifted.hi = N3.frac (3820820708862477704344985458767099699878066366501007710667413167446898229722034548685074724315589012202526413413102783506876921303634765012998529911) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_a824e6811ce87d9c
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) - (3820820708862477704344985458767099699878066366501007710667413167446898229722034548685074724315589012202526413413102783506876921303634765012998529911 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) = (863352339989360807132992391629762270338474721158202020497443917759246999413502886377751384875677022042509734075424184810371058802045042510786406478115144553702821 : Int) * 100000000000000000000 * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G037082P06AtanShifted.hi) = N3.frac (863352339989360807132992391629762270338474721158202020497443917759246999413502886377751384875677022042509734075424184810371058802045042510786406478115144553702821) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) - (3820820708827052735020602939334509676499002586643142391480426766371054479442100802032345465551157991062823443739573414744870777985833236851744595081 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) = (863352339990036484804055357678497038911467288625109775257989719648976033005353826175762766297574152826100514145383007860270264605352154816182889060450585736403547 : Int) * 200000000000000000000 * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G037082P06AtanShifted.lo) = N3.frac (863352339990036484804055357678497038911467288625109775257989719648976033005353826175762766297574152826100514145383007860270264605352154816182889060450585736403547) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G037082P06AtanPositive.lo = N3.frac (863352339989360807132992391629762270338474721158202020497443917759246999413502886377751384875677022042509734075424184810371058802045042510786406478115144553702821) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_e67362bf07b34b57
  have hBridge46 : q11EdgeS005G037082P06AtanPositive.hi = N3.frac (863352339990036484804055357678497038911467288625109775257989719648976033005353826175762766297574152826100514145383007860270264605352154816182889060450585736403547) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_cfd508035e1d377c
  have hInt47 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (863352339989360807132992391629762270338474721158202020497443917759246999413502886377751384875677022042509734075424184810371058802045042510786406478115144553702821 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) = (863352339989360807132992391629762270338474721158202020497443917759246999413502886377751384875677022042509734075424184810371058802045042510786406478115144553702821 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G037082P06AtanShifted.hi) = q11EdgeS005G037082P06AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (863352339990036484804055357678497038911467288625109775257989719648976033005353826175762766297574152826100514145383007860270264605352154816182889060450585736403547 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) = (863352339990036484804055357678497038911467288625109775257989719648976033005353826175762766297574152826100514145383007860270264605352154816182889060450585736403547 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G037082P06AtanShifted.lo) = q11EdgeS005G037082P06AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G037082P06AtanValue_exact : atanI q11EdgeS005G037082P06AtanArgument = q11EdgeS005G037082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G037082P06AtanArgument q11EdgeS005G037082P06AtanMagnitude q11EdgeS005G037082P06AtanPositive q11EdgeS005G037082P06AtanValue
    q11EdgeS005G037082P06AtanMagnitude_exact q11EdgeS005G037082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G037082P06AtanArgument = N3.frac (-315967421403140465117) (38827446071250000000) := by simp only [q11EdgeS005G037082P06AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (38827446071250000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-315967421403140465117 : Int) * 1 < (0 : Int) * 38827446071250000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G037082P06AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G037082P06AtanPositive.lo = N3.frac (863352339989360807132992391629762270338474721158202020497443917759246999413502886377751384875677022042509734075424184810371058802045042510786406478115144553702821) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_e67362bf07b34b57
  have hBridge10 : q11EdgeS005G037082P06AtanPositive.hi = N3.frac (863352339990036484804055357678497038911467288625109775257989719648976033005353826175762766297574152826100514145383007860270264605352154816182889060450585736403547) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_cfd508035e1d377c
  have hBridge11 : (-q11EdgeS005G037082P06AtanPositive.hi) = N3.frac (-863352339990036484804055357678497038911467288625109775257989719648976033005353826175762766297574152826100514145383007860270264605352154816182889060450585736403547) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (863352339990036484804055357678497038911467288625109775257989719648976033005353826175762766297574152826100514145383007860270264605352154816182889060450585736403547) (((95462799072265625 * 2 ^ 481 : Nat) : Int)))
  have hInt12 : 0 < ((95462799072265625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt13 : (-1592670068880 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) ≤ (-863352339990036484804055357678497038911467288625109775257989719648976033005353826175762766297574152826100514145383007860270264605352154816182889060450585736403547 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 132460653263594601026528009890817852266650937770013916665087174447605003378984151633079073488760070827807738060589559689170797793077463926929212954288378009878528 rfl
  have hInt14 : (-863352339990036484804055357678497038911467288625109775257989719648976033005353826175762766297574152826100514145383007860270264605352154816182889060450585736403547 : Int) * 1099511627776 < ((-1592670068880 : Int)+1) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 463561055962309524876216059594457315590394567907712089272492193492343481148333922734525450964699757192476296296963546526943899406737823394465987045711621990121471 rfl
  have hBridge15 : (rdn (-q11EdgeS005G037082P06AtanPositive.hi)) = N3.frac (-1592670068880) 1099511627776 := root129_rdn_cert (-1592670068880 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G037082P06AtanPositive.lo) = N3.frac (-863352339989360807132992391629762270338474721158202020497443917759246999413502886377751384875677022042509734075424184810371058802045042510786406478115144553702821) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (863352339989360807132992391629762270338474721158202020497443917759246999413502886377751384875677022042509734075424184810371058802045042510786406478115144553702821) (((95462799072265625 * 2 ^ 481 : Nat) : Int)))
  have hInt17 : 0 < ((95462799072265625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt18 : ((-1592670068878 : Int)-1) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) < (-863352339989360807132992391629762270338474721158202020497443917759246999413502886377751384875677022042509734075424184810371058802045042510786406478115144553702821 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 279354400000028967558772279383249211498851882097415648706694386651067344918540712229994226925157227793568392590861098996884835537788769774006891400670234126843903 rfl
  have hInt19 : (-863352339989360807132992391629762270338474721158202020497443917759246999413502886377751384875677022042509734075424184810371058802045042510786406478115144553702821 : Int) * 1099511627776 ≤ (-1592670068878 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 316667309225875158343971790102025956358193623580310357230884981288881139608777362137610297528302600226715641766692007219229861662026517547388308599329765873156096 rfl
  have hBridge20 : (rup (-q11EdgeS005G037082P06AtanPositive.lo)) = N3.frac (-1592670068878) 1099511627776 := root129_rup_cert (-1592670068878 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G037082P06AtanValue.lo = N3.frac (-99541879305) (68719476736) := by simp only [q11EdgeS005G037082P06AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G037082P06AtanValue.hi = N3.frac (-796335034439) (549755813888) := by simp only [q11EdgeS005G037082P06AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-1592670068880 : Int) * 68719476736 = (-99541879305 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G037082P06AtanPositive.hi)) = q11EdgeS005G037082P06AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-1592670068878 : Int) * 549755813888 = (-796335034439 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G037082P06AtanPositive.lo)) = q11EdgeS005G037082P06AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G037082P06 : EV := ⟨⟨((856495160513 : Rat) / 1099511627776), ((214123790133 : Rat) / 274877906944)⟩, ⟨((305744546063 : Rat) / 2199023255552), ((305744546095 : Rat) / 2199023255552)⟩, ⟨((-99541879305 : Rat) / 68719476736), ((-796335034439 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS005G037082P06AtU_exact : edge q11EdgeS005G037082P06U q11EdgeS005G037082Y = q11EdgeS005G037082P06 := by
  refine q11Edge082_exact q11EdgeS005G037082P06U q11EdgeS005G037082Y q11EdgeS005G037082P06LogArgument q11EdgeS005G037082P06AtanArgument q11EdgeS005G037082P06LogValue q11EdgeS005G037082P06AtanValue q11EdgeS005G037082P06
    q11EdgeS005G037082P06LogArgument_exact q11EdgeS005G037082P06AtanArgument_exact q11EdgeS005G037082P06LogValue_exact q11EdgeS005G037082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G037082P06U = N3.frac (-947902264209421395351) (831065587905948005000) := by simp only [q11EdgeS005G037082P06U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (-947902264209421395351 : Int) * 1 < (0 : Int) * 831065587905948005000 := by decide +kernel
  have hBridge19 : q11EdgeS005G037082P06U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (166213117581189601 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 166213117581189601 ≤ (23296467642750000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G037082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G037082P06LogValue.lo = N3.frac (305744546063) (1099511627776) := by simp only [q11EdgeS005G037082P06LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G037082P06LogValue.hi = N3.frac (305744546095) (1099511627776) := by simp only [q11EdgeS005G037082P06LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (305744546063 : Int) * (2199023255552 : Int) = (305744546063 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082P06LogValue.lo) = N3.frac (305744546063) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (305744546095 : Int) * (2199023255552 : Int) = (305744546095 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082P06LogValue.hi) = N3.frac (305744546095) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G037082P06AtanValue.lo = N3.frac (-99541879305) (68719476736) := by simp only [q11EdgeS005G037082P06AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G037082P06AtanValue.hi = N3.frac (-796335034439) (549755813888) := by simp only [q11EdgeS005G037082P06AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((305744546095 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1893278709457 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082P06LogValue.hi) - (1 : Rat)) = N3.frac (-1893278709457) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (831065587905948005000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (1827532554694174620339939573760000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-947902264209421395351 : Int) * (-1893278709457 : Int) * (1827532554694174620339939573760000 : Int) = (1794643175473781579770825459534407 : Int) * 831065587905948005000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G037082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082P06LogValue.hi) - (1 : Rat))) = N3.frac (1794643175473781579770825459534407) (1827532554694174620339939573760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (166213117581189601 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (713879904177411961070288896 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (23296467642750000 : Int) * (-99541879305 : Int) * (713879904177411961070288896 : Int) = (-144935885645466147393046875 : Int) * 166213117581189601 * 68719476736 := by decide +kernel
  have hBridge52 : (q11EdgeS005G037082Y * q11EdgeS005G037082P06AtanValue.lo) = N3.frac (-144935885645466147393046875) (713879904177411961070288896) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1827532554694174620339939573760000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (713879904177411961070288896 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (1827532554694174620339939573760000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((1794643175473781579770825459534407 : Int) * 713879904177411961070288896 + (-144935885645466147393046875 : Int) * 1827532554694174620339939573760000) * (1827532554694174620339939573760000 : Int) = (1423607308221388242444625459534407 : Int) * 1827532554694174620339939573760000 * 713879904177411961070288896 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G037082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS005G037082Y * q11EdgeS005G037082P06AtanValue.lo)) = N3.frac (1423607308221388242444625459534407) (1827532554694174620339939573760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((305744546063 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1893278709489 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082P06LogValue.lo) - (1 : Rat)) = N3.frac (-1893278709489) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (831065587905948005000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (63018363954971538632411709440000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-947902264209421395351 : Int) * (-1893278709489 : Int) * (63018363954971538632411709440000 : Int) = (61884247431176360421569894627091 : Int) * 831065587905948005000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G037082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082P06LogValue.lo) - (1 : Rat))) = N3.frac (61884247431176360421569894627091) (63018363954971538632411709440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (166213117581189601 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (5711039233419295688562311168 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (23296467642750000 : Int) * (-796335034439 : Int) * (5711039233419295688562311168 : Int) = (-1159487085162273149916703125 : Int) * 166213117581189601 * 549755813888 := by decide +kernel
  have hBridge72 : (q11EdgeS005G037082Y * q11EdgeS005G037082P06AtanValue.hi) = N3.frac (-1159487085162273149916703125) (5711039233419295688562311168) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (63018363954971538632411709440000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (5711039233419295688562311168 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1827532554694174620339939573760000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((61884247431176360421569894627091 : Int) * 5711039233419295688562311168 + (-1159487085162273149916703125 : Int) * 63018363954971538632411709440000) * (1827532554694174620339939573760000 : Int) = (1423607308252187044252181944185639 : Int) * 63018363954971538632411709440000 * 5711039233419295688562311168 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G037082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS005G037082Y * q11EdgeS005G037082P06AtanValue.hi)) = N3.frac (1423607308252187044252181944185639) (1827532554694174620339939573760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1827532554694174620339939573760000 : Nat) := by decide +kernel
  have hInt79 : (856495160513 : Int) * 1827532554694174620339939573760000 ≤ (1423607308221388242444625459534407 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (1423607308221388242444625459534407 : Int) * 1099511627776 < ((856495160513 : Int)+1) * 1827532554694174620339939573760000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G037082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS005G037082Y * q11EdgeS005G037082P06AtanValue.lo))) = N3.frac (856495160513) 1099511627776 := root129_rdn_cert (856495160513 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1827532554694174620339939573760000 : Nat) := by decide +kernel
  have hInt83 : ((856495160532 : Int)-1) * 1827532554694174620339939573760000 < (1423607308252187044252181944185639 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (1423607308252187044252181944185639 : Int) * 1099511627776 ≤ (856495160532 : Int) * 1827532554694174620339939573760000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G037082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS005G037082Y * q11EdgeS005G037082P06AtanValue.hi))) = N3.frac (856495160532) 1099511627776 := root129_rup_cert (856495160532 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G037082P06.g.lo = N3.frac (856495160513) (1099511627776) := by simp only [q11EdgeS005G037082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (856495160513 : Int) * 1099511627776 = (856495160513 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G037082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS005G037082Y * q11EdgeS005G037082P06AtanValue.lo))) = q11EdgeS005G037082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G037082P06.g.hi = N3.frac (214123790133) (274877906944) := by simp only [q11EdgeS005G037082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (856495160532 : Int) * 274877906944 = (214123790133 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G037082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS005G037082Y * q11EdgeS005G037082P06AtanValue.hi))) = q11EdgeS005G037082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G037082P06.l.lo = N3.frac (305744546063) (2199023255552) := by simp only [q11EdgeS005G037082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (305744546063 : Int) * 2199023255552 = (305744546063 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082P06LogValue.lo) = q11EdgeS005G037082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G037082P06.l.hi = N3.frac (305744546095) (2199023255552) := by simp only [q11EdgeS005G037082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (305744546095 : Int) * 2199023255552 = (305744546095 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082P06LogValue.hi) = q11EdgeS005G037082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G037082P06.a.lo = N3.frac (-99541879305) (68719476736) := by simp only [q11EdgeS005G037082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-99541879305 : Int) * 68719476736 = (-99541879305 : Int) * 68719476736 := by decide +kernel
  have hBridge110 : q11EdgeS005G037082P06AtanValue.lo = q11EdgeS005G037082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G037082P06.a.hi = N3.frac (-796335034439) (549755813888) := by simp only [q11EdgeS005G037082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-796335034439 : Int) * 549755813888 = (-796335034439 : Int) * 549755813888 := by decide +kernel
  have hBridge115 : q11EdgeS005G037082P06AtanValue.hi = q11EdgeS005G037082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G037082P06_exact : edge (q11EdgeS005G037082X - pinnedEdge 6) q11EdgeS005G037082Y = q11EdgeS005G037082P06 := by
  rw [q11EdgeS005G037082P06U_exact]
  exact q11EdgeS005G037082P06AtU_exact

end Li2Lean.P0.Q11Data
end
