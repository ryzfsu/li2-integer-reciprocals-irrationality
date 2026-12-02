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

def q11EdgeS005G037082E2U : Rat := ((-1778967852115369400351 : Rat) / 831065587905948005000)
def q11EdgeS005G037082E2LogArgument : Rat := ((3178294753975713256211892193141349318923201 : Rat) / 690670011401458990954349657763480025000000)
def q11EdgeS005G037082E2AtanArgument : Rat := ((-1778967852115369400351 : Rat) / 116482338213750000000)
theorem q11EdgeS005G037082E2U_exact : q11EdgeS005G037082X - 2 = q11EdgeS005G037082E2U := by
  have hBridge1 : q11EdgeS005G037082X = N3.frac (-116836676303473390351) (831065587905948005000) := by simp only [q11EdgeS005G037082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (831065587905948005000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (831065587905948005000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((-116836676303473390351 : Int) * 1 - (2 : Int) * 831065587905948005000) * (831065587905948005000 : Int) = (-1778967852115369400351 : Int) * 831065587905948005000 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G037082X - (2 : Rat)) = N3.frac (-1778967852115369400351) (831065587905948005000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G037082E2U = N3.frac (-1778967852115369400351) (831065587905948005000) := by simp only [q11EdgeS005G037082E2U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (831065587905948005000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (831065587905948005000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-1778967852115369400351 : Int) * 831065587905948005000 = (-1778967852115369400351 : Int) * 831065587905948005000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G037082X - (2 : Rat)) = q11EdgeS005G037082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G037082E2LogArgument_exact : q11EdgeS005G037082E2U ^ 2 + q11EdgeS005G037082Y ^ 2 = q11EdgeS005G037082E2LogArgument := by
  have hBridge1 : q11EdgeS005G037082E2U = N3.frac (-1778967852115369400351) (831065587905948005000) := by simp only [q11EdgeS005G037082E2U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (831065587905948005000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (831065587905948005000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (690670011401458990954349657763480025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-1778967852115369400351 : Int) * (-1778967852115369400351 : Int) * (690670011401458990954349657763480025000000 : Int) = (3164726618859970812671203130641349318923201 : Int) * 831065587905948005000 * 831065587905948005000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G037082E2U * q11EdgeS005G037082E2U) = N3.frac (3164726618859970812671203130641349318923201) (690670011401458990954349657763480025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082E2U ^ 2) = (q11EdgeS005G037082E2U * q11EdgeS005G037082E2U) := pow_two q11EdgeS005G037082E2U
  have hBridge8 : (q11EdgeS005G037082E2U ^ 2) = N3.frac (3164726618859970812671203130641349318923201) (690670011401458990954349657763480025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((3164726618859970812671203130641349318923201 : Int) * 27626800456058359638173986310539201 + (542725404629697741627562500000000 : Int) * 690670011401458990954349657763480025000000) * (690670011401458990954349657763480025000000 : Int) = (3178294753975713256211892193141349318923201 : Int) * 690670011401458990954349657763480025000000 * 27626800456058359638173986310539201 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G037082E2U ^ 2) + (q11EdgeS005G037082Y ^ 2)) = N3.frac (3178294753975713256211892193141349318923201) (690670011401458990954349657763480025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G037082E2LogArgument = N3.frac (3178294753975713256211892193141349318923201) (690670011401458990954349657763480025000000) := by simp only [q11EdgeS005G037082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (690670011401458990954349657763480025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (690670011401458990954349657763480025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (3178294753975713256211892193141349318923201 : Int) * 690670011401458990954349657763480025000000 = (3178294753975713256211892193141349318923201 : Int) * 690670011401458990954349657763480025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G037082E2U ^ 2) + (q11EdgeS005G037082Y ^ 2)) = q11EdgeS005G037082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G037082E2AtanArgument_exact : q11EdgeS005G037082E2U / q11EdgeS005G037082Y = q11EdgeS005G037082E2AtanArgument := by
  have hBridge1 : q11EdgeS005G037082E2U = N3.frac (-1778967852115369400351) (831065587905948005000) := by simp only [q11EdgeS005G037082E2U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G037082Y = N3.frac (23296467642750000) (166213117581189601) := by simp only [q11EdgeS005G037082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (831065587905948005000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (166213117581189601 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (116482338213750000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (23296467642750000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-1778967852115369400351 : Int) * 166213117581189601 * (116482338213750000000 : Int) = (-1778967852115369400351 : Int) * 831065587905948005000 * (23296467642750000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G037082E2U / q11EdgeS005G037082Y) = N3.frac (-1778967852115369400351) (116482338213750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G037082E2AtanArgument = N3.frac (-1778967852115369400351) (116482338213750000000) := by simp only [q11EdgeS005G037082E2AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (116482338213750000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (116482338213750000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-1778967852115369400351 : Int) * 116482338213750000000 = (-1778967852115369400351 : Int) * 116482338213750000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G037082E2U / q11EdgeS005G037082Y) = q11EdgeS005G037082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G037082E2LogK : Int := 2
def q11EdgeS005G037082E2LogDown : Rat := ((632460505887 : Rat) / 549755813888)
def q11EdgeS005G037082E2LogUp : Rat := ((1264921011775 : Rat) / 1099511627776)
def q11EdgeS005G037082E2LogY : Rat := ((82704691999 : Rat) / 1182216319775)
theorem q11EdgeS005G037082E2LogK_exact : logRed q11EdgeS005G037082E2LogArgument = q11EdgeS005G037082E2LogK := by
  have hBridge1 : q11EdgeS005G037082E2LogArgument = N3.frac (3178294753975713256211892193141349318923201) (690670011401458990954349657763480025000000) := by simp only [q11EdgeS005G037082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (690670011401458990954349657763480025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-165073342612769786573562660233526913683199 : Int) * 3178294753975713256211892193141349318923201 + (759627217320200972112777307236635163498701 : Int) * 690670011401458990954349657763480025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G037082E2LogArgument.num = (3178294753975713256211892193141349318923201 : Int) ∧ q11EdgeS005G037082E2LogArgument.den = (690670011401458990954349657763480025000000 : Nat) := N3.canonical hInt2 (-165073342612769786573562660233526913683199) (759627217320200972112777307236635163498701) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 3178294753975713256211892193141349318923201 := by decide +kernel
  have hInt6 : (3178294753975713256211892193141349318923201 : Nat) < 2 ^ (141 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 3178294753975713256211892193141349318923201 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 138 ≤ 690670011401458990954349657763480025000000 := by decide +kernel
  have hInt9 : (690670011401458990954349657763480025000000 : Nat) < 2 ^ (138 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 690670011401458990954349657763480025000000 = 138 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 3) = 8 := by decide +kernel
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (690670011401458990954349657763480025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (5525360091211671927634797262107840200000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3178294753975713256211892193141349318923201 : Int) * 1 * (5525360091211671927634797262107840200000000 : Int) = (3178294753975713256211892193141349318923201 : Int) * 690670011401458990954349657763480025000000 * (8 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G037082E2LogArgument / pow2z (3 : Int)) = N3.frac (3178294753975713256211892193141349318923201) (5525360091211671927634797262107840200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (5525360091211671927634797262107840200000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (3178294753975713256211892193141349318923201 : Int) * 3 ≤ (4 : Int) * 5525360091211671927634797262107840200000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G037082E2LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (5525360091211671927634797262107840200000000 : Int) := by decide +kernel
  have hInt44 : 0 < (3 : Int) := by decide +kernel
  have hInt45 : (3178294753975713256211892193141349318923201 : Int) * 3 < (2 : Int) * 5525360091211671927634797262107840200000000 := by decide +kernel
  have hBridge46 : (q11EdgeS005G037082E2LogArgument / pow2z (3 : Int)) < ((2 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge38] using N3.lt hInt43 hInt44 hInt45
  have hInt47 : (141 : Int) - 138 = 3 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G037082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G037082E2LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 3178294753975713256211892193141349318923201 : Int) - (Nat.log2 690670011401458990954349657763480025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_lower q11EdgeS005G037082E2LogArgument 3 he hBridge42 hBridge46
theorem q11EdgeS005G037082E2LogDown_exact : rdn (q11EdgeS005G037082E2LogArgument / pow2z q11EdgeS005G037082E2LogK) = q11EdgeS005G037082E2LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G037082E2LogK = pow2z (2 : Int) := by simp only [q11EdgeS005G037082E2LogK]
  have hBridge8 : pow2z q11EdgeS005G037082E2LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G037082E2LogArgument = N3.frac (3178294753975713256211892193141349318923201) (690670011401458990954349657763480025000000) := by simp only [q11EdgeS005G037082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (690670011401458990954349657763480025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (2762680045605835963817398631053920100000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3178294753975713256211892193141349318923201 : Int) * 1 * (2762680045605835963817398631053920100000000 : Int) = (3178294753975713256211892193141349318923201 : Int) * 690670011401458990954349657763480025000000 * (4 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G037082E2LogArgument / pow2z q11EdgeS005G037082E2LogK) = N3.frac (3178294753975713256211892193141349318923201) (2762680045605835963817398631053920100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (2762680045605835963817398631053920100000000 : Nat) := by decide +kernel
  have hInt17 : (1264921011774 : Int) * 2762680045605835963817398631053920100000000 ≤ (3178294753975713256211892193141349318923201 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (3178294753975713256211892193141349318923201 : Int) * 1099511627776 < ((1264921011774 : Int)+1) * 2762680045605835963817398631053920100000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G037082E2LogArgument / pow2z q11EdgeS005G037082E2LogK)) = N3.frac (1264921011774) 1099511627776 := root129_rdn_cert (1264921011774 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G037082E2LogDown = N3.frac (632460505887) (549755813888) := by simp only [q11EdgeS005G037082E2LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1264921011774 : Int) * 549755813888 = (632460505887 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G037082E2LogArgument / pow2z q11EdgeS005G037082E2LogK)) = q11EdgeS005G037082E2LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G037082E2LogUp_exact : rup (q11EdgeS005G037082E2LogArgument / pow2z q11EdgeS005G037082E2LogK) = q11EdgeS005G037082E2LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G037082E2LogK = pow2z (2 : Int) := by simp only [q11EdgeS005G037082E2LogK]
  have hBridge8 : pow2z q11EdgeS005G037082E2LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G037082E2LogArgument = N3.frac (3178294753975713256211892193141349318923201) (690670011401458990954349657763480025000000) := by simp only [q11EdgeS005G037082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (690670011401458990954349657763480025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (2762680045605835963817398631053920100000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3178294753975713256211892193141349318923201 : Int) * 1 * (2762680045605835963817398631053920100000000 : Int) = (3178294753975713256211892193141349318923201 : Int) * 690670011401458990954349657763480025000000 * (4 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G037082E2LogArgument / pow2z q11EdgeS005G037082E2LogK) = N3.frac (3178294753975713256211892193141349318923201) (2762680045605835963817398631053920100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (2762680045605835963817398631053920100000000 : Nat) := by decide +kernel
  have hInt17 : ((1264921011775 : Int)-1) * 2762680045605835963817398631053920100000000 < (3178294753975713256211892193141349318923201 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (3178294753975713256211892193141349318923201 : Int) * 1099511627776 ≤ (1264921011775 : Int) * 2762680045605835963817398631053920100000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G037082E2LogArgument / pow2z q11EdgeS005G037082E2LogK)) = N3.frac (1264921011775) 1099511627776 := root129_rup_cert (1264921011775 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G037082E2LogUp = N3.frac (1264921011775) (1099511627776) := by simp only [q11EdgeS005G037082E2LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1264921011775 : Int) * 1099511627776 = (1264921011775 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G037082E2LogArgument / pow2z q11EdgeS005G037082E2LogK)) = q11EdgeS005G037082E2LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G037082E2LogY_exact : logCoordinate q11EdgeS005G037082E2LogDown = q11EdgeS005G037082E2LogY := by
  have hBridge1 : q11EdgeS005G037082E2LogDown = N3.frac (632460505887) (549755813888) := by simp only [q11EdgeS005G037082E2LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((632460505887 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (82704691999 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G037082E2LogDown - (1 : Rat)) = N3.frac (82704691999) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((632460505887 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1182216319775 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G037082E2LogDown + (1 : Rat)) = N3.frac (1182216319775) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1182216319775 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1182216319775 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (82704691999 : Int) * 549755813888 * (1182216319775 : Int) = (82704691999 : Int) * 549755813888 * (1182216319775 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G037082E2LogDown - (1 : Rat)) / (q11EdgeS005G037082E2LogDown + (1 : Rat))) = N3.frac (82704691999) (1182216319775) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G037082E2LogDown = ((q11EdgeS005G037082E2LogDown - (1 : Rat)) / (q11EdgeS005G037082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G037082E2LogDown = N3.frac (82704691999) (1182216319775) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G037082E2LogY = N3.frac (82704691999) (1182216319775) := by simp only [q11EdgeS005G037082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1182216319775 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1182216319775 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (82704691999 : Int) * 1182216319775 = (82704691999 : Int) * 1182216319775 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G037082E2LogDown = q11EdgeS005G037082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G037082E2LogH0 : Rat := ((3701798089294204743730213396242569182339555220831896141681491743750765931950524985310552276397748358792184000680533273688188 : Rat) / 3695751287383816461574265098326643894800789185044663470521636650458662674745638124517633579407591992808431042957305908203125)
def q11EdgeS005G037082E2LogH1 : Rat := ((884026826767468963716559115377607940804962376844929652237493669850698960320673502803869264692677063 : Rat) / 2644288500898976187056374360280133973716218611826753205522625120252969775220092085625740509033203125)
def q11EdgeS005G037082E2LogH2 : Rat := ((379722423430603328898363069418169082676374917898832843647654897231695134688 : Rat) / 1891973006910944871251996634308832379296948779767880528648533376712158203125)
def q11EdgeS005G037082E2LogH3 : Rat := ((194124155109993927071864010811198975892771046686063 : Rat) / 1353695656757083082881996275419836762035336083203125)
def q11EdgeS005G037082E2LogH4 : Rat := ((15435550288873640708100884 : Rat) / 138365907247492160549011875)
def q11EdgeS005G037082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G037082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G037082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G037082E2LogP1 : Rat := ((6840066078649454616001 : Rat) / 1397635426742345056050625)
def q11EdgeS005G037082E2LogP2 : Rat := ((46786503960290927060639703526401006365232001 : Rat) / 1953384786085256973855694481125305572922562890625)
def q11EdgeS005G037082E2LogP3 : Rat := ((320022778677384340162213894857324559359038739794633783966731848001 : Rat) / 2730119779092272541489172632480277603603100692305743908583742246337890625)
def q11EdgeS005G037082E2LogP4 : Rat := ((2188976952826318601749465936896985755442648617137894267585429635800427632980426554464001 : Rat) / 3815712122509345147267495469379702703775207232073236948806096854621890007532600412158355712890625)
def q11EdgeS005G037082E2LogP5 : Rat := ((14972747001972749279779769248731243493106726261853892281483417008114833775824621723808525003336679281833080001 : Rat) / 5332974440669287823339487876373223513421052215071664459627181313793164032821988635667580922666077911700477695465087890625)
def q11EdgeS005G037082E2LogP6 : Rat := ((102414578872394121083666866821879742507240683136605412781743289982772555634281223200994701461295205054124082459801701505428567696001 : Rat) / 7453554008190839022164890858472678510827612289692391576103334922365701153679604049351622178177503989970440089176470746487731580793857574462890625)
theorem q11EdgeS005G037082E2LogH6_exact : hsum (q11EdgeS005G037082E2LogY ^ 2) 6 0 = q11EdgeS005G037082E2LogH6 := by
  have hBridge1 : q11EdgeS005G037082E2LogY = N3.frac (82704691999) (1182216319775) := by simp only [q11EdgeS005G037082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1182216319775 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1182216319775 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1397635426742345056050625 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (82704691999 : Int) * (82704691999 : Int) * (1397635426742345056050625 : Int) = (6840066078649454616001 : Int) * 1182216319775 * 1182216319775 := by decide +kernel
  have hBridge6 : (q11EdgeS005G037082E2LogY * q11EdgeS005G037082E2LogY) = N3.frac (6840066078649454616001) (1397635426742345056050625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082E2LogY ^ 2) = (q11EdgeS005G037082E2LogY * q11EdgeS005G037082E2LogY) := pow_two q11EdgeS005G037082E2LogY
  have hBridge8 : (q11EdgeS005G037082E2LogY ^ 2) = N3.frac (6840066078649454616001) (1397635426742345056050625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G037082E2LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G037082E2LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G037082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G037082E2LogH5_exact : hsum (q11EdgeS005G037082E2LogY ^ 2) 5 1 = q11EdgeS005G037082E2LogH5 := by
  have hBridge1 : q11EdgeS005G037082E2LogY = N3.frac (82704691999) (1182216319775) := by simp only [q11EdgeS005G037082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1182216319775 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1182216319775 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1397635426742345056050625 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (82704691999 : Int) * (82704691999 : Int) * (1397635426742345056050625 : Int) = (6840066078649454616001 : Int) * 1182216319775 * 1182216319775 := by decide +kernel
  have hBridge6 : (q11EdgeS005G037082E2LogY * q11EdgeS005G037082E2LogY) = N3.frac (6840066078649454616001) (1397635426742345056050625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082E2LogY ^ 2) = (q11EdgeS005G037082E2LogY * q11EdgeS005G037082E2LogY) := pow_two q11EdgeS005G037082E2LogY
  have hBridge8 : (q11EdgeS005G037082E2LogY ^ 2) = N3.frac (6840066078649454616001) (1397635426742345056050625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G037082E2LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G037082E2LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G037082E2LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G037082E2LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1397635426742345056050625 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (6840066078649454616001 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1397635426742345056050625 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G037082E2LogY ^ 2) * q11EdgeS005G037082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G037082E2LogY ^ 2) * q11EdgeS005G037082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G037082E2LogY ^ 2) * q11EdgeS005G037082E2LogH6)) = q11EdgeS005G037082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G037082E2LogY ^ 2) 5 0 q11EdgeS005G037082E2LogH6 q11EdgeS005G037082E2LogH5 q11EdgeS005G037082E2LogH6_exact hBridge32
theorem q11EdgeS005G037082E2LogH4_exact : hsum (q11EdgeS005G037082E2LogY ^ 2) 4 2 = q11EdgeS005G037082E2LogH4 := by
  have hBridge1 : q11EdgeS005G037082E2LogY = N3.frac (82704691999) (1182216319775) := by simp only [q11EdgeS005G037082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1182216319775 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1182216319775 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1397635426742345056050625 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (82704691999 : Int) * (82704691999 : Int) * (1397635426742345056050625 : Int) = (6840066078649454616001 : Int) * 1182216319775 * 1182216319775 := by decide +kernel
  have hBridge6 : (q11EdgeS005G037082E2LogY * q11EdgeS005G037082E2LogY) = N3.frac (6840066078649454616001) (1397635426742345056050625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082E2LogY ^ 2) = (q11EdgeS005G037082E2LogY * q11EdgeS005G037082E2LogY) := pow_two q11EdgeS005G037082E2LogY
  have hBridge8 : (q11EdgeS005G037082E2LogY ^ 2) = N3.frac (6840066078649454616001) (1397635426742345056050625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G037082E2LogH4 = N3.frac (15435550288873640708100884) (138365907247492160549011875) := by simp only [q11EdgeS005G037082E2LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G037082E2LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G037082E2LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1397635426742345056050625 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (15373989694165795616556875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (6840066078649454616001 : Int) * (1 : Int) * (15373989694165795616556875 : Int) = (6840066078649454616001 : Int) * 1397635426742345056050625 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G037082E2LogY ^ 2) * q11EdgeS005G037082E2LogH5) = N3.frac (6840066078649454616001) (15373989694165795616556875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (15373989694165795616556875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (138365907247492160549011875 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 15373989694165795616556875 + (6840066078649454616001 : Int) * 9) * (138365907247492160549011875 : Int) = (15435550288873640708100884 : Int) * 9 * 15373989694165795616556875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G037082E2LogY ^ 2) * q11EdgeS005G037082E2LogH5)) = N3.frac (15435550288873640708100884) (138365907247492160549011875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (138365907247492160549011875 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (138365907247492160549011875 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (15435550288873640708100884 : Int) * 138365907247492160549011875 = (15435550288873640708100884 : Int) * 138365907247492160549011875 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G037082E2LogY ^ 2) * q11EdgeS005G037082E2LogH5)) = q11EdgeS005G037082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G037082E2LogY ^ 2) 4 1 q11EdgeS005G037082E2LogH5 q11EdgeS005G037082E2LogH4 q11EdgeS005G037082E2LogH5_exact hBridge32
theorem q11EdgeS005G037082E2LogH3_exact : hsum (q11EdgeS005G037082E2LogY ^ 2) 3 3 = q11EdgeS005G037082E2LogH3 := by
  have hBridge1 : q11EdgeS005G037082E2LogY = N3.frac (82704691999) (1182216319775) := by simp only [q11EdgeS005G037082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1182216319775 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1182216319775 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1397635426742345056050625 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (82704691999 : Int) * (82704691999 : Int) * (1397635426742345056050625 : Int) = (6840066078649454616001 : Int) * 1182216319775 * 1182216319775 := by decide +kernel
  have hBridge6 : (q11EdgeS005G037082E2LogY * q11EdgeS005G037082E2LogY) = N3.frac (6840066078649454616001) (1397635426742345056050625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082E2LogY ^ 2) = (q11EdgeS005G037082E2LogY * q11EdgeS005G037082E2LogY) := pow_two q11EdgeS005G037082E2LogY
  have hBridge8 : (q11EdgeS005G037082E2LogY ^ 2) = N3.frac (6840066078649454616001) (1397635426742345056050625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G037082E2LogH3 = N3.frac (194124155109993927071864010811198975892771046686063) (1353695656757083082881996275419836762035336083203125) := by simp only [q11EdgeS005G037082E2LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G037082E2LogH4 = N3.frac (15435550288873640708100884) (138365907247492160549011875) := by simp only [q11EdgeS005G037082E2LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1397635426742345056050625 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (138365907247492160549011875 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (193385093822440440411713753631405251719333726171875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (6840066078649454616001 : Int) * (15435550288873640708100884 : Int) * (193385093822440440411713753631405251719333726171875 : Int) = (105580183936212380021465311399103453348188644884 : Int) * 1397635426742345056050625 * 138365907247492160549011875 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G037082E2LogY ^ 2) * q11EdgeS005G037082E2LogH4) = N3.frac (105580183936212380021465311399103453348188644884) (193385093822440440411713753631405251719333726171875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (193385093822440440411713753631405251719333726171875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1353695656757083082881996275419836762035336083203125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 193385093822440440411713753631405251719333726171875 + (105580183936212380021465311399103453348188644884 : Int) * 7) * (1353695656757083082881996275419836762035336083203125 : Int) = (194124155109993927071864010811198975892771046686063 : Int) * 7 * 193385093822440440411713753631405251719333726171875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G037082E2LogY ^ 2) * q11EdgeS005G037082E2LogH4)) = N3.frac (194124155109993927071864010811198975892771046686063) (1353695656757083082881996275419836762035336083203125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1353695656757083082881996275419836762035336083203125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1353695656757083082881996275419836762035336083203125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (194124155109993927071864010811198975892771046686063 : Int) * 1353695656757083082881996275419836762035336083203125 = (194124155109993927071864010811198975892771046686063 : Int) * 1353695656757083082881996275419836762035336083203125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G037082E2LogY ^ 2) * q11EdgeS005G037082E2LogH4)) = q11EdgeS005G037082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G037082E2LogY ^ 2) 3 2 q11EdgeS005G037082E2LogH4 q11EdgeS005G037082E2LogH3 q11EdgeS005G037082E2LogH4_exact hBridge32
theorem q11EdgeS005G037082E2LogH2_exact : hsum (q11EdgeS005G037082E2LogY ^ 2) 2 4 = q11EdgeS005G037082E2LogH2 := by
  have hBridge1 : q11EdgeS005G037082E2LogY = N3.frac (82704691999) (1182216319775) := by simp only [q11EdgeS005G037082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1182216319775 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1182216319775 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1397635426742345056050625 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (82704691999 : Int) * (82704691999 : Int) * (1397635426742345056050625 : Int) = (6840066078649454616001 : Int) * 1182216319775 * 1182216319775 := by decide +kernel
  have hBridge6 : (q11EdgeS005G037082E2LogY * q11EdgeS005G037082E2LogY) = N3.frac (6840066078649454616001) (1397635426742345056050625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082E2LogY ^ 2) = (q11EdgeS005G037082E2LogY * q11EdgeS005G037082E2LogY) := pow_two q11EdgeS005G037082E2LogY
  have hBridge8 : (q11EdgeS005G037082E2LogY ^ 2) = N3.frac (6840066078649454616001) (1397635426742345056050625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G037082E2LogH2 = N3.frac (379722423430603328898363069418169082676374917898832843647654897231695134688) (1891973006910944871251996634308832379296948779767880528648533376712158203125) := by simp only [q11EdgeS005G037082E2LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G037082E2LogH3 = N3.frac (194124155109993927071864010811198975892771046686063) (1353695656757083082881996275419836762035336083203125) := by simp only [q11EdgeS005G037082E2LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1397635426742345056050625 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1353695656757083082881996275419836762035336083203125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1891973006910944871251996634308832379296948779767880528648533376712158203125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (6840066078649454616001 : Int) * (194124155109993927071864010811198975892771046686063 : Int) * (1891973006910944871251996634308832379296948779767880528648533376712158203125 : Int) = (1327822048414354647963742556402606816985161945256737917948221889263494063 : Int) * 1397635426742345056050625 * 1353695656757083082881996275419836762035336083203125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G037082E2LogY ^ 2) * q11EdgeS005G037082E2LogH3) = N3.frac (1327822048414354647963742556402606816985161945256737917948221889263494063) (1891973006910944871251996634308832379296948779767880528648533376712158203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1891973006910944871251996634308832379296948779767880528648533376712158203125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1891973006910944871251996634308832379296948779767880528648533376712158203125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1891973006910944871251996634308832379296948779767880528648533376712158203125 + (1327822048414354647963742556402606816985161945256737917948221889263494063 : Int) * 5) * (1891973006910944871251996634308832379296948779767880528648533376712158203125 : Int) = (379722423430603328898363069418169082676374917898832843647654897231695134688 : Int) * 5 * 1891973006910944871251996634308832379296948779767880528648533376712158203125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G037082E2LogY ^ 2) * q11EdgeS005G037082E2LogH3)) = N3.frac (379722423430603328898363069418169082676374917898832843647654897231695134688) (1891973006910944871251996634308832379296948779767880528648533376712158203125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1891973006910944871251996634308832379296948779767880528648533376712158203125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1891973006910944871251996634308832379296948779767880528648533376712158203125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (379722423430603328898363069418169082676374917898832843647654897231695134688 : Int) * 1891973006910944871251996634308832379296948779767880528648533376712158203125 = (379722423430603328898363069418169082676374917898832843647654897231695134688 : Int) * 1891973006910944871251996634308832379296948779767880528648533376712158203125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G037082E2LogY ^ 2) * q11EdgeS005G037082E2LogH3)) = q11EdgeS005G037082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G037082E2LogY ^ 2) 2 3 q11EdgeS005G037082E2LogH3 q11EdgeS005G037082E2LogH2 q11EdgeS005G037082E2LogH3_exact hBridge32
theorem q11EdgeS005G037082E2LogH1_exact : hsum (q11EdgeS005G037082E2LogY ^ 2) 1 5 = q11EdgeS005G037082E2LogH1 := by
  have hBridge1 : q11EdgeS005G037082E2LogY = N3.frac (82704691999) (1182216319775) := by simp only [q11EdgeS005G037082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1182216319775 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1182216319775 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1397635426742345056050625 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (82704691999 : Int) * (82704691999 : Int) * (1397635426742345056050625 : Int) = (6840066078649454616001 : Int) * 1182216319775 * 1182216319775 := by decide +kernel
  have hBridge6 : (q11EdgeS005G037082E2LogY * q11EdgeS005G037082E2LogY) = N3.frac (6840066078649454616001) (1397635426742345056050625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082E2LogY ^ 2) = (q11EdgeS005G037082E2LogY * q11EdgeS005G037082E2LogY) := pow_two q11EdgeS005G037082E2LogY
  have hBridge8 : (q11EdgeS005G037082E2LogY ^ 2) = N3.frac (6840066078649454616001) (1397635426742345056050625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G037082E2LogH1 = N3.frac (884026826767468963716559115377607940804962376844929652237493669850698960320673502803869264692677063) (2644288500898976187056374360280133973716218611826753205522625120252969775220092085625740509033203125) := by simp only [q11EdgeS005G037082E2LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G037082E2LogH2 = N3.frac (379722423430603328898363069418169082676374917898832843647654897231695134688) (1891973006910944871251996634308832379296948779767880528648533376712158203125) := by simp only [q11EdgeS005G037082E2LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1397635426742345056050625 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1891973006910944871251996634308832379296948779767880528648533376712158203125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2644288500898976187056374360280133973716218611826753205522625120252969775220092085625740509033203125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (6840066078649454616001 : Int) * (379722423430603328898363069418169082676374917898832843647654897231695134688 : Int) * (2644288500898976187056374360280133973716218611826753205522625120252969775220092085625740509033203125 : Int) = (2597326467810234697767661950896616232889506236011917063285296433042368580642807595289095014942688 : Int) * 1397635426742345056050625 * 1891973006910944871251996634308832379296948779767880528648533376712158203125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G037082E2LogY ^ 2) * q11EdgeS005G037082E2LogH2) = N3.frac (2597326467810234697767661950896616232889506236011917063285296433042368580642807595289095014942688) (2644288500898976187056374360280133973716218611826753205522625120252969775220092085625740509033203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2644288500898976187056374360280133973716218611826753205522625120252969775220092085625740509033203125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2644288500898976187056374360280133973716218611826753205522625120252969775220092085625740509033203125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 2644288500898976187056374360280133973716218611826753205522625120252969775220092085625740509033203125 + (2597326467810234697767661950896616232889506236011917063285296433042368580642807595289095014942688 : Int) * 3) * (2644288500898976187056374360280133973716218611826753205522625120252969775220092085625740509033203125 : Int) = (884026826767468963716559115377607940804962376844929652237493669850698960320673502803869264692677063 : Int) * 3 * 2644288500898976187056374360280133973716218611826753205522625120252969775220092085625740509033203125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G037082E2LogY ^ 2) * q11EdgeS005G037082E2LogH2)) = N3.frac (884026826767468963716559115377607940804962376844929652237493669850698960320673502803869264692677063) (2644288500898976187056374360280133973716218611826753205522625120252969775220092085625740509033203125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2644288500898976187056374360280133973716218611826753205522625120252969775220092085625740509033203125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2644288500898976187056374360280133973716218611826753205522625120252969775220092085625740509033203125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (884026826767468963716559115377607940804962376844929652237493669850698960320673502803869264692677063 : Int) * 2644288500898976187056374360280133973716218611826753205522625120252969775220092085625740509033203125 = (884026826767468963716559115377607940804962376844929652237493669850698960320673502803869264692677063 : Int) * 2644288500898976187056374360280133973716218611826753205522625120252969775220092085625740509033203125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G037082E2LogY ^ 2) * q11EdgeS005G037082E2LogH2)) = q11EdgeS005G037082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G037082E2LogY ^ 2) 1 4 q11EdgeS005G037082E2LogH2 q11EdgeS005G037082E2LogH1 q11EdgeS005G037082E2LogH2_exact hBridge32
theorem q11EdgeS005G037082E2LogH0_exact : hsum (q11EdgeS005G037082E2LogY ^ 2) 0 6 = q11EdgeS005G037082E2LogH0 := by
  have hBridge1 : q11EdgeS005G037082E2LogY = N3.frac (82704691999) (1182216319775) := by simp only [q11EdgeS005G037082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1182216319775 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1182216319775 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1397635426742345056050625 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (82704691999 : Int) * (82704691999 : Int) * (1397635426742345056050625 : Int) = (6840066078649454616001 : Int) * 1182216319775 * 1182216319775 := by decide +kernel
  have hBridge6 : (q11EdgeS005G037082E2LogY * q11EdgeS005G037082E2LogY) = N3.frac (6840066078649454616001) (1397635426742345056050625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082E2LogY ^ 2) = (q11EdgeS005G037082E2LogY * q11EdgeS005G037082E2LogY) := pow_two q11EdgeS005G037082E2LogY
  have hBridge8 : (q11EdgeS005G037082E2LogY ^ 2) = N3.frac (6840066078649454616001) (1397635426742345056050625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G037082E2LogH0 = N3.frac (3701798089294204743730213396242569182339555220831896141681491743750765931950524985310552276397748358792184000680533273688188) (3695751287383816461574265098326643894800789185044663470521636650458662674745638124517633579407591992808431042957305908203125) := by simp only [q11EdgeS005G037082E2LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G037082E2LogH1 = N3.frac (884026826767468963716559115377607940804962376844929652237493669850698960320673502803869264692677063) (2644288500898976187056374360280133973716218611826753205522625120252969775220092085625740509033203125) := by simp only [q11EdgeS005G037082E2LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1397635426742345056050625 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2644288500898976187056374360280133973716218611826753205522625120252969775220092085625740509033203125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3695751287383816461574265098326643894800789185044663470521636650458662674745638124517633579407591992808431042957305908203125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (6840066078649454616001 : Int) * (884026826767468963716559115377607940804962376844929652237493669850698960320673502803869264692677063 : Int) * (3695751287383816461574265098326643894800789185044663470521636650458662674745638124517633579407591992808431042957305908203125 : Int) = (6046801910388282155948297915925287538766035787232671159855093292103257204886860792918696990156365983752957723227365485063 : Int) * 1397635426742345056050625 * 2644288500898976187056374360280133973716218611826753205522625120252969775220092085625740509033203125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G037082E2LogY ^ 2) * q11EdgeS005G037082E2LogH1) = N3.frac (6046801910388282155948297915925287538766035787232671159855093292103257204886860792918696990156365983752957723227365485063) (3695751287383816461574265098326643894800789185044663470521636650458662674745638124517633579407591992808431042957305908203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (3695751287383816461574265098326643894800789185044663470521636650458662674745638124517633579407591992808431042957305908203125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (3695751287383816461574265098326643894800789185044663470521636650458662674745638124517633579407591992808431042957305908203125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 3695751287383816461574265098326643894800789185044663470521636650458662674745638124517633579407591992808431042957305908203125 + (6046801910388282155948297915925287538766035787232671159855093292103257204886860792918696990156365983752957723227365485063 : Int) * 1) * (3695751287383816461574265098326643894800789185044663470521636650458662674745638124517633579407591992808431042957305908203125 : Int) = (3701798089294204743730213396242569182339555220831896141681491743750765931950524985310552276397748358792184000680533273688188 : Int) * 1 * 3695751287383816461574265098326643894800789185044663470521636650458662674745638124517633579407591992808431042957305908203125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G037082E2LogY ^ 2) * q11EdgeS005G037082E2LogH1)) = N3.frac (3701798089294204743730213396242569182339555220831896141681491743750765931950524985310552276397748358792184000680533273688188) (3695751287383816461574265098326643894800789185044663470521636650458662674745638124517633579407591992808431042957305908203125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3695751287383816461574265098326643894800789185044663470521636650458662674745638124517633579407591992808431042957305908203125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (3695751287383816461574265098326643894800789185044663470521636650458662674745638124517633579407591992808431042957305908203125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (3701798089294204743730213396242569182339555220831896141681491743750765931950524985310552276397748358792184000680533273688188 : Int) * 3695751287383816461574265098326643894800789185044663470521636650458662674745638124517633579407591992808431042957305908203125 = (3701798089294204743730213396242569182339555220831896141681491743750765931950524985310552276397748358792184000680533273688188 : Int) * 3695751287383816461574265098326643894800789185044663470521636650458662674745638124517633579407591992808431042957305908203125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G037082E2LogY ^ 2) * q11EdgeS005G037082E2LogH1)) = q11EdgeS005G037082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G037082E2LogY ^ 2) 0 5 q11EdgeS005G037082E2LogH1 q11EdgeS005G037082E2LogH0 q11EdgeS005G037082E2LogH1_exact hBridge32
theorem q11EdgeS005G037082E2LogP0_exact : (q11EdgeS005G037082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G037082E2LogP0 := by
  have hBridge1 : q11EdgeS005G037082E2LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G037082E2LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G037082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G037082E2LogP1_exact : (q11EdgeS005G037082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G037082E2LogP1 := by
  have hBridge1 : q11EdgeS005G037082E2LogP1 = N3.frac (6840066078649454616001) (1397635426742345056050625) := by simp only [q11EdgeS005G037082E2LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G037082E2LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G037082E2LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G037082E2LogY = N3.frac (82704691999) (1182216319775) := by simp only [q11EdgeS005G037082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1182216319775 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1182216319775 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1397635426742345056050625 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (82704691999 : Int) * (82704691999 : Int) * (1397635426742345056050625 : Int) = (6840066078649454616001 : Int) * 1182216319775 * 1182216319775 := by decide +kernel
  have hBridge8 : (q11EdgeS005G037082E2LogY * q11EdgeS005G037082E2LogY) = N3.frac (6840066078649454616001) (1397635426742345056050625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G037082E2LogY ^ 2) = (q11EdgeS005G037082E2LogY * q11EdgeS005G037082E2LogY) := pow_two q11EdgeS005G037082E2LogY
  have hBridge10 : (q11EdgeS005G037082E2LogY ^ 2) = N3.frac (6840066078649454616001) (1397635426742345056050625) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1397635426742345056050625 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1397635426742345056050625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (6840066078649454616001 : Int) * (1397635426742345056050625 : Int) = (6840066078649454616001 : Int) * 1 * 1397635426742345056050625 := by decide +kernel
  have hBridge15 : (q11EdgeS005G037082E2LogP0 * (q11EdgeS005G037082E2LogY ^ 2)) = N3.frac (6840066078649454616001) (1397635426742345056050625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1397635426742345056050625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1397635426742345056050625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (6840066078649454616001 : Int) * 1397635426742345056050625 = (6840066078649454616001 : Int) * 1397635426742345056050625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G037082E2LogP0 * (q11EdgeS005G037082E2LogY ^ 2)) = q11EdgeS005G037082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G037082E2LogY ^ 2) 0 q11EdgeS005G037082E2LogP0 q11EdgeS005G037082E2LogP1 q11EdgeS005G037082E2LogP0_exact hBridge19
theorem q11EdgeS005G037082E2LogP2_exact : (q11EdgeS005G037082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G037082E2LogP2 := by
  have hBridge1 : q11EdgeS005G037082E2LogP2 = N3.frac (46786503960290927060639703526401006365232001) (1953384786085256973855694481125305572922562890625) := by simp only [q11EdgeS005G037082E2LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G037082E2LogP1 = N3.frac (6840066078649454616001) (1397635426742345056050625) := by simp only [q11EdgeS005G037082E2LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G037082E2LogY = N3.frac (82704691999) (1182216319775) := by simp only [q11EdgeS005G037082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1182216319775 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1182216319775 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1397635426742345056050625 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (82704691999 : Int) * (82704691999 : Int) * (1397635426742345056050625 : Int) = (6840066078649454616001 : Int) * 1182216319775 * 1182216319775 := by decide +kernel
  have hBridge8 : (q11EdgeS005G037082E2LogY * q11EdgeS005G037082E2LogY) = N3.frac (6840066078649454616001) (1397635426742345056050625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G037082E2LogY ^ 2) = (q11EdgeS005G037082E2LogY * q11EdgeS005G037082E2LogY) := pow_two q11EdgeS005G037082E2LogY
  have hBridge10 : (q11EdgeS005G037082E2LogY ^ 2) = N3.frac (6840066078649454616001) (1397635426742345056050625) := hBridge9.trans hBridge8
  have hInt11 : (1397635426742345056050625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1397635426742345056050625 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1953384786085256973855694481125305572922562890625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (6840066078649454616001 : Int) * (6840066078649454616001 : Int) * (1953384786085256973855694481125305572922562890625 : Int) = (46786503960290927060639703526401006365232001 : Int) * 1397635426742345056050625 * 1397635426742345056050625 := by decide +kernel
  have hBridge15 : (q11EdgeS005G037082E2LogP1 * (q11EdgeS005G037082E2LogY ^ 2)) = N3.frac (46786503960290927060639703526401006365232001) (1953384786085256973855694481125305572922562890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1953384786085256973855694481125305572922562890625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1953384786085256973855694481125305572922562890625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (46786503960290927060639703526401006365232001 : Int) * 1953384786085256973855694481125305572922562890625 = (46786503960290927060639703526401006365232001 : Int) * 1953384786085256973855694481125305572922562890625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G037082E2LogP1 * (q11EdgeS005G037082E2LogY ^ 2)) = q11EdgeS005G037082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G037082E2LogY ^ 2) 1 q11EdgeS005G037082E2LogP1 q11EdgeS005G037082E2LogP2 q11EdgeS005G037082E2LogP1_exact hBridge19
theorem q11EdgeS005G037082E2LogP3_exact : (q11EdgeS005G037082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G037082E2LogP3 := by
  have hBridge1 : q11EdgeS005G037082E2LogP3 = N3.frac (320022778677384340162213894857324559359038739794633783966731848001) (2730119779092272541489172632480277603603100692305743908583742246337890625) := by simp only [q11EdgeS005G037082E2LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G037082E2LogP2 = N3.frac (46786503960290927060639703526401006365232001) (1953384786085256973855694481125305572922562890625) := by simp only [q11EdgeS005G037082E2LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G037082E2LogY = N3.frac (82704691999) (1182216319775) := by simp only [q11EdgeS005G037082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1182216319775 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1182216319775 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1397635426742345056050625 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (82704691999 : Int) * (82704691999 : Int) * (1397635426742345056050625 : Int) = (6840066078649454616001 : Int) * 1182216319775 * 1182216319775 := by decide +kernel
  have hBridge8 : (q11EdgeS005G037082E2LogY * q11EdgeS005G037082E2LogY) = N3.frac (6840066078649454616001) (1397635426742345056050625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G037082E2LogY ^ 2) = (q11EdgeS005G037082E2LogY * q11EdgeS005G037082E2LogY) := pow_two q11EdgeS005G037082E2LogY
  have hBridge10 : (q11EdgeS005G037082E2LogY ^ 2) = N3.frac (6840066078649454616001) (1397635426742345056050625) := hBridge9.trans hBridge8
  have hInt11 : (1953384786085256973855694481125305572922562890625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1397635426742345056050625 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2730119779092272541489172632480277603603100692305743908583742246337890625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (46786503960290927060639703526401006365232001 : Int) * (6840066078649454616001 : Int) * (2730119779092272541489172632480277603603100692305743908583742246337890625 : Int) = (320022778677384340162213894857324559359038739794633783966731848001 : Int) * 1953384786085256973855694481125305572922562890625 * 1397635426742345056050625 := by decide +kernel
  have hBridge15 : (q11EdgeS005G037082E2LogP2 * (q11EdgeS005G037082E2LogY ^ 2)) = N3.frac (320022778677384340162213894857324559359038739794633783966731848001) (2730119779092272541489172632480277603603100692305743908583742246337890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2730119779092272541489172632480277603603100692305743908583742246337890625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2730119779092272541489172632480277603603100692305743908583742246337890625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (320022778677384340162213894857324559359038739794633783966731848001 : Int) * 2730119779092272541489172632480277603603100692305743908583742246337890625 = (320022778677384340162213894857324559359038739794633783966731848001 : Int) * 2730119779092272541489172632480277603603100692305743908583742246337890625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G037082E2LogP2 * (q11EdgeS005G037082E2LogY ^ 2)) = q11EdgeS005G037082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G037082E2LogY ^ 2) 2 q11EdgeS005G037082E2LogP2 q11EdgeS005G037082E2LogP3 q11EdgeS005G037082E2LogP2_exact hBridge19
theorem q11EdgeS005G037082E2LogP4_exact : (q11EdgeS005G037082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G037082E2LogP4 := by
  have hBridge1 : q11EdgeS005G037082E2LogP4 = N3.frac (2188976952826318601749465936896985755442648617137894267585429635800427632980426554464001) (3815712122509345147267495469379702703775207232073236948806096854621890007532600412158355712890625) := by simp only [q11EdgeS005G037082E2LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G037082E2LogP3 = N3.frac (320022778677384340162213894857324559359038739794633783966731848001) (2730119779092272541489172632480277603603100692305743908583742246337890625) := by simp only [q11EdgeS005G037082E2LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G037082E2LogY = N3.frac (82704691999) (1182216319775) := by simp only [q11EdgeS005G037082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1182216319775 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1182216319775 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1397635426742345056050625 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (82704691999 : Int) * (82704691999 : Int) * (1397635426742345056050625 : Int) = (6840066078649454616001 : Int) * 1182216319775 * 1182216319775 := by decide +kernel
  have hBridge8 : (q11EdgeS005G037082E2LogY * q11EdgeS005G037082E2LogY) = N3.frac (6840066078649454616001) (1397635426742345056050625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G037082E2LogY ^ 2) = (q11EdgeS005G037082E2LogY * q11EdgeS005G037082E2LogY) := pow_two q11EdgeS005G037082E2LogY
  have hBridge10 : (q11EdgeS005G037082E2LogY ^ 2) = N3.frac (6840066078649454616001) (1397635426742345056050625) := hBridge9.trans hBridge8
  have hInt11 : (2730119779092272541489172632480277603603100692305743908583742246337890625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1397635426742345056050625 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3815712122509345147267495469379702703775207232073236948806096854621890007532600412158355712890625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (320022778677384340162213894857324559359038739794633783966731848001 : Int) * (6840066078649454616001 : Int) * (3815712122509345147267495469379702703775207232073236948806096854621890007532600412158355712890625 : Int) = (2188976952826318601749465936896985755442648617137894267585429635800427632980426554464001 : Int) * 2730119779092272541489172632480277603603100692305743908583742246337890625 * 1397635426742345056050625 := by decide +kernel
  have hBridge15 : (q11EdgeS005G037082E2LogP3 * (q11EdgeS005G037082E2LogY ^ 2)) = N3.frac (2188976952826318601749465936896985755442648617137894267585429635800427632980426554464001) (3815712122509345147267495469379702703775207232073236948806096854621890007532600412158355712890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3815712122509345147267495469379702703775207232073236948806096854621890007532600412158355712890625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3815712122509345147267495469379702703775207232073236948806096854621890007532600412158355712890625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2188976952826318601749465936896985755442648617137894267585429635800427632980426554464001 : Int) * 3815712122509345147267495469379702703775207232073236948806096854621890007532600412158355712890625 = (2188976952826318601749465936896985755442648617137894267585429635800427632980426554464001 : Int) * 3815712122509345147267495469379702703775207232073236948806096854621890007532600412158355712890625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G037082E2LogP3 * (q11EdgeS005G037082E2LogY ^ 2)) = q11EdgeS005G037082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G037082E2LogY ^ 2) 3 q11EdgeS005G037082E2LogP3 q11EdgeS005G037082E2LogP4 q11EdgeS005G037082E2LogP3_exact hBridge19
theorem q11EdgeS005G037082E2LogP5_exact : (q11EdgeS005G037082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G037082E2LogP5 := by
  have hBridge1 : q11EdgeS005G037082E2LogP5 = N3.frac (14972747001972749279779769248731243493106726261853892281483417008114833775824621723808525003336679281833080001) (5332974440669287823339487876373223513421052215071664459627181313793164032821988635667580922666077911700477695465087890625) := by simp only [q11EdgeS005G037082E2LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G037082E2LogP4 = N3.frac (2188976952826318601749465936896985755442648617137894267585429635800427632980426554464001) (3815712122509345147267495469379702703775207232073236948806096854621890007532600412158355712890625) := by simp only [q11EdgeS005G037082E2LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G037082E2LogY = N3.frac (82704691999) (1182216319775) := by simp only [q11EdgeS005G037082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1182216319775 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1182216319775 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1397635426742345056050625 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (82704691999 : Int) * (82704691999 : Int) * (1397635426742345056050625 : Int) = (6840066078649454616001 : Int) * 1182216319775 * 1182216319775 := by decide +kernel
  have hBridge8 : (q11EdgeS005G037082E2LogY * q11EdgeS005G037082E2LogY) = N3.frac (6840066078649454616001) (1397635426742345056050625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G037082E2LogY ^ 2) = (q11EdgeS005G037082E2LogY * q11EdgeS005G037082E2LogY) := pow_two q11EdgeS005G037082E2LogY
  have hBridge10 : (q11EdgeS005G037082E2LogY ^ 2) = N3.frac (6840066078649454616001) (1397635426742345056050625) := hBridge9.trans hBridge8
  have hInt11 : (3815712122509345147267495469379702703775207232073236948806096854621890007532600412158355712890625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1397635426742345056050625 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (5332974440669287823339487876373223513421052215071664459627181313793164032821988635667580922666077911700477695465087890625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2188976952826318601749465936896985755442648617137894267585429635800427632980426554464001 : Int) * (6840066078649454616001 : Int) * (5332974440669287823339487876373223513421052215071664459627181313793164032821988635667580922666077911700477695465087890625 : Int) = (14972747001972749279779769248731243493106726261853892281483417008114833775824621723808525003336679281833080001 : Int) * 3815712122509345147267495469379702703775207232073236948806096854621890007532600412158355712890625 * 1397635426742345056050625 := by decide +kernel
  have hBridge15 : (q11EdgeS005G037082E2LogP4 * (q11EdgeS005G037082E2LogY ^ 2)) = N3.frac (14972747001972749279779769248731243493106726261853892281483417008114833775824621723808525003336679281833080001) (5332974440669287823339487876373223513421052215071664459627181313793164032821988635667580922666077911700477695465087890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5332974440669287823339487876373223513421052215071664459627181313793164032821988635667580922666077911700477695465087890625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (5332974440669287823339487876373223513421052215071664459627181313793164032821988635667580922666077911700477695465087890625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (14972747001972749279779769248731243493106726261853892281483417008114833775824621723808525003336679281833080001 : Int) * 5332974440669287823339487876373223513421052215071664459627181313793164032821988635667580922666077911700477695465087890625 = (14972747001972749279779769248731243493106726261853892281483417008114833775824621723808525003336679281833080001 : Int) * 5332974440669287823339487876373223513421052215071664459627181313793164032821988635667580922666077911700477695465087890625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G037082E2LogP4 * (q11EdgeS005G037082E2LogY ^ 2)) = q11EdgeS005G037082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G037082E2LogY ^ 2) 4 q11EdgeS005G037082E2LogP4 q11EdgeS005G037082E2LogP5 q11EdgeS005G037082E2LogP4_exact hBridge19
theorem q11EdgeS005G037082E2LogP6_exact : (q11EdgeS005G037082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G037082E2LogP6 := by
  have hBridge1 : q11EdgeS005G037082E2LogP6 = N3.frac (102414578872394121083666866821879742507240683136605412781743289982772555634281223200994701461295205054124082459801701505428567696001) (7453554008190839022164890858472678510827612289692391576103334922365701153679604049351622178177503989970440089176470746487731580793857574462890625) := by simp only [q11EdgeS005G037082E2LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G037082E2LogP5 = N3.frac (14972747001972749279779769248731243493106726261853892281483417008114833775824621723808525003336679281833080001) (5332974440669287823339487876373223513421052215071664459627181313793164032821988635667580922666077911700477695465087890625) := by simp only [q11EdgeS005G037082E2LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G037082E2LogY = N3.frac (82704691999) (1182216319775) := by simp only [q11EdgeS005G037082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1182216319775 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1182216319775 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1397635426742345056050625 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (82704691999 : Int) * (82704691999 : Int) * (1397635426742345056050625 : Int) = (6840066078649454616001 : Int) * 1182216319775 * 1182216319775 := by decide +kernel
  have hBridge8 : (q11EdgeS005G037082E2LogY * q11EdgeS005G037082E2LogY) = N3.frac (6840066078649454616001) (1397635426742345056050625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G037082E2LogY ^ 2) = (q11EdgeS005G037082E2LogY * q11EdgeS005G037082E2LogY) := pow_two q11EdgeS005G037082E2LogY
  have hBridge10 : (q11EdgeS005G037082E2LogY ^ 2) = N3.frac (6840066078649454616001) (1397635426742345056050625) := hBridge9.trans hBridge8
  have hInt11 : (5332974440669287823339487876373223513421052215071664459627181313793164032821988635667580922666077911700477695465087890625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1397635426742345056050625 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (7453554008190839022164890858472678510827612289692391576103334922365701153679604049351622178177503989970440089176470746487731580793857574462890625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (14972747001972749279779769248731243493106726261853892281483417008114833775824621723808525003336679281833080001 : Int) * (6840066078649454616001 : Int) * (7453554008190839022164890858472678510827612289692391576103334922365701153679604049351622178177503989970440089176470746487731580793857574462890625 : Int) = (102414578872394121083666866821879742507240683136605412781743289982772555634281223200994701461295205054124082459801701505428567696001 : Int) * 5332974440669287823339487876373223513421052215071664459627181313793164032821988635667580922666077911700477695465087890625 * 1397635426742345056050625 := by decide +kernel
  have hBridge15 : (q11EdgeS005G037082E2LogP5 * (q11EdgeS005G037082E2LogY ^ 2)) = N3.frac (102414578872394121083666866821879742507240683136605412781743289982772555634281223200994701461295205054124082459801701505428567696001) (7453554008190839022164890858472678510827612289692391576103334922365701153679604049351622178177503989970440089176470746487731580793857574462890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7453554008190839022164890858472678510827612289692391576103334922365701153679604049351622178177503989970440089176470746487731580793857574462890625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (7453554008190839022164890858472678510827612289692391576103334922365701153679604049351622178177503989970440089176470746487731580793857574462890625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (102414578872394121083666866821879742507240683136605412781743289982772555634281223200994701461295205054124082459801701505428567696001 : Int) * 7453554008190839022164890858472678510827612289692391576103334922365701153679604049351622178177503989970440089176470746487731580793857574462890625 = (102414578872394121083666866821879742507240683136605412781743289982772555634281223200994701461295205054124082459801701505428567696001 : Int) * 7453554008190839022164890858472678510827612289692391576103334922365701153679604049351622178177503989970440089176470746487731580793857574462890625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G037082E2LogP5 * (q11EdgeS005G037082E2LogY ^ 2)) = q11EdgeS005G037082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G037082E2LogY ^ 2) 5 q11EdgeS005G037082E2LogP5 q11EdgeS005G037082E2LogP6 q11EdgeS005G037082E2LogP5_exact hBridge19
def q11EdgeS005G037082E2LogPositive : QI := ⟨((839168128533 : Rat) / 549755813888), ((419584064267 : Rat) / 274877906944)⟩
theorem q11EdgeS005G037082E2LogPositive_exact : logPos q11EdgeS005G037082E2LogArgument q11EdgeS005G037082E2LogK = q11EdgeS005G037082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G037082E2LogArgument q11EdgeS005G037082E2LogK q11EdgeS005G037082E2LogDown q11EdgeS005G037082E2LogUp q11EdgeS005G037082E2LogY q11EdgeS005G037082E2LogH0 q11EdgeS005G037082E2LogP6 q11EdgeS005G037082E2LogPositive
    q11EdgeS005G037082E2LogDown_exact q11EdgeS005G037082E2LogUp_exact q11EdgeS005G037082E2LogY_exact q11EdgeS005G037082E2LogH0_exact q11EdgeS005G037082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G037082E2LogDown = N3.frac (632460505887) (549755813888) := by simp only [q11EdgeS005G037082E2LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G037082E2LogUp = N3.frac (1264921011775) (1099511627776) := by simp only [q11EdgeS005G037082E2LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G037082E2LogY = N3.frac (82704691999) (1182216319775) := by simp only [q11EdgeS005G037082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G037082E2LogH0 = N3.frac (3701798089294204743730213396242569182339555220831896141681491743750765931950524985310552276397748358792184000680533273688188) (3695751287383816461574265098326643894800789185044663470521636650458662674745638124517633579407591992808431042957305908203125) := by simp only [q11EdgeS005G037082E2LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G037082E2LogP6 = N3.frac (102414578872394121083666866821879742507240683136605412781743289982772555634281223200994701461295205054124082459801701505428567696001) (7453554008190839022164890858472678510827612289692391576103334922365701153679604049351622178177503989970440089176470746487731580793857574462890625) := by simp only [q11EdgeS005G037082E2LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 549755813888 < (632460505887 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G037082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (1182216319775 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 1182216319775 ≤ (82704691999 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G037082E2LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1182216319775 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3695751287383816461574265098326643894800789185044663470521636650458662674745638124517633579407591992808431042957305908203125 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4369177485774613885096390387393953456138361247109123517123468480414998253105946137801169967339203630432741614196851123244762420654296875 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (82704691999 : Int) * (3701798089294204743730213396242569182339555220831896141681491743750765931950524985310552276397748358792184000680533273688188 : Int) * (4369177485774613885096390387393953456138361247109123517123468480414998253105946137801169967339203630432741614196851123244762420654296875 : Int) = (306156070817563902625852025286785428117842184773554398952924240625768529422310362216463225384064095231015321424819110795452759304407812 : Int) * 1182216319775 * 3695751287383816461574265098326643894800789185044663470521636650458662674745638124517633579407591992808431042957305908203125 := by decide +kernel
  have hBridge21 : (q11EdgeS005G037082E2LogY * q11EdgeS005G037082E2LogH0) = N3.frac (306156070817563902625852025286785428117842184773554398952924240625768529422310362216463225384064095231015321424819110795452759304407812) (4369177485774613885096390387393953456138361247109123517123468480414998253105946137801169967339203630432741614196851123244762420654296875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (4369177485774613885096390387393953456138361247109123517123468480414998253105946137801169967339203630432741614196851123244762420654296875 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (4369177485774613885096390387393953456138361247109123517123468480414998253105946137801169967339203630432741614196851123244762420654296875 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (306156070817563902625852025286785428117842184773554398952924240625768529422310362216463225384064095231015321424819110795452759304407812 : Int) * (4369177485774613885096390387393953456138361247109123517123468480414998253105946137801169967339203630432741614196851123244762420654296875 : Int) = (612312141635127805251704050573570856235684369547108797905848481251537058844620724432926450768128190462030642849638221590905518608815624 : Int) * 1 * 4369177485774613885096390387393953456138361247109123517123468480414998253105946137801169967339203630432741614196851123244762420654296875 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G037082E2LogY * q11EdgeS005G037082E2LogH0)) = N3.frac (612312141635127805251704050573570856235684369547108797905848481251537058844620724432926450768128190462030642849638221590905518608815624) (4369177485774613885096390387393953456138361247109123517123468480414998253105946137801169967339203630432741614196851123244762420654296875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1182216319775 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (7453554008190839022164890858472678510827612289692391576103334922365701153679604049351622178177503989970440089176470746487731580793857574462890625 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (8811713188807573914653236923918110366457347290570700335919096447023414554590573198703662246411278083718232193263330056435673036634157374607026576995849609375 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (82704691999 : Int) * (102414578872394121083666866821879742507240683136605412781743289982772555634281223200994701461295205054124082459801701505428567696001 : Int) * (8811713188807573914653236923918110366457347290570700335919096447023414554590573198703662246411278083718232193263330056435673036634157374607026576995849609375 : Int) = (8470166201848648507962980330024916098278768726175303906510336608310146229803320650587239654787375153616880364566378021622604317793483768995999 : Int) * 1182216319775 * 7453554008190839022164890858472678510827612289692391576103334922365701153679604049351622178177503989970440089176470746487731580793857574462890625 := by decide +kernel
  have hBridge31 : (q11EdgeS005G037082E2LogY * q11EdgeS005G037082E2LogP6) = N3.frac (8470166201848648507962980330024916098278768726175303906510336608310146229803320650587239654787375153616880364566378021622604317793483768995999) (8811713188807573914653236923918110366457347290570700335919096447023414554590573198703662246411278083718232193263330056435673036634157374607026576995849609375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1182216319775 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1182216319775 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1397635426742345056050625 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (82704691999 : Int) * (82704691999 : Int) * (1397635426742345056050625 : Int) = (6840066078649454616001 : Int) * 1182216319775 * 1182216319775 := by decide +kernel
  have hBridge36 : (q11EdgeS005G037082E2LogY * q11EdgeS005G037082E2LogY) = N3.frac (6840066078649454616001) (1397635426742345056050625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G037082E2LogY ^ 2) = (q11EdgeS005G037082E2LogY * q11EdgeS005G037082E2LogY) := pow_two q11EdgeS005G037082E2LogY
  have hBridge38 : (q11EdgeS005G037082E2LogY ^ 2) = N3.frac (6840066078649454616001) (1397635426742345056050625) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1397635426742345056050625 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1397635426742345056050625 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 1397635426742345056050625 - (6840066078649454616001 : Int) * 1) * (1397635426742345056050625 : Int) = (1390795360663695601434624 : Int) * 1 * 1397635426742345056050625 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G037082E2LogY ^ 2)) = N3.frac (1390795360663695601434624) (1397635426742345056050625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (8811713188807573914653236923918110366457347290570700335919096447023414554590573198703662246411278083718232193263330056435673036634157374607026576995849609375 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (1397635426742345056050625 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (8768588422989325939941462643759614004533019738891297020574428389049755192853845363210356468262930749600361687373975531320191701048360960000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (1390795360663695601434624 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (8470166201848648507962980330024916098278768726175303906510336608310146229803320650587239654787375153616880364566378021622604317793483768995999 : Int) * 1397635426742345056050625 * (8768588422989325939941462643759614004533019738891297020574428389049755192853845363210356468262930749600361687373975531320191701048360960000000000000000000000 : Int) = (8470166201848648507962980330024916098278768726175303906510336608310146229803320650587239654787375153616880364566378021622604317793483768995999 : Int) * 8811713188807573914653236923918110366457347290570700335919096447023414554590573198703662246411278083718232193263330056435673036634157374607026576995849609375 * (1390795360663695601434624 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G037082E2LogY * q11EdgeS005G037082E2LogP6) / ((1 : Rat) - (q11EdgeS005G037082E2LogY ^ 2))) = N3.frac (8470166201848648507962980330024916098278768726175303906510336608310146229803320650587239654787375153616880364566378021622604317793483768995999) (8768588422989325939941462643759614004533019738891297020574428389049755192853845363210356468262930749600361687373975531320191701048360960000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (8768588422989325939941462643759614004533019738891297020574428389049755192853845363210356468262930749600361687373975531320191701048360960000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (4384294211494662969970731321879807002266509869445648510287214194524877596426922681605178234131465374800180843686987765660095850524180480000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (8470166201848648507962980330024916098278768726175303906510336608310146229803320650587239654787375153616880364566378021622604317793483768995999 : Int) * (4384294211494662969970731321879807002266509869445648510287214194524877596426922681605178234131465374800180843686987765660095850524180480000000000000000000000 : Int) = (8470166201848648507962980330024916098278768726175303906510336608310146229803320650587239654787375153616880364566378021622604317793483768995999 : Int) * 1 * 8768588422989325939941462643759614004533019738891297020574428389049755192853845363210356468262930749600361687373975531320191701048360960000000000000000000000 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G037082E2LogY * q11EdgeS005G037082E2LogP6) / ((1 : Rat) - (q11EdgeS005G037082E2LogY ^ 2)))) = N3.frac (8470166201848648507962980330024916098278768726175303906510336608310146229803320650587239654787375153616880364566378021622604317793483768995999) (4384294211494662969970731321879807002266509869445648510287214194524877596426922681605178234131465374800180843686987765660095850524180480000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS005G037082E2LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS005G037082E2LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS005G037082E2LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G037082E2LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((1264921011775 : Int) * 549755813888 - (632460505887 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge70 : (q11EdgeS005G037082E2LogUp - q11EdgeS005G037082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1264921011774 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (632460505887 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 549755813888 * (1264921011774 : Int) = (1 : Int) * 1099511627776 * (632460505887 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G037082E2LogUp - q11EdgeS005G037082E2LogDown) / q11EdgeS005G037082E2LogDown) = N3.frac (1) (1264921011774) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (4369177485774613885096390387393953456138361247109123517123468480414998253105946137801169967339203630432741614196851123244762420654296875 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (4384294211494662969970731321879807002266509869445648510287214194524877596426922681605178234131465374800180843686987765660095850524180480000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (48227236326441292669678044540677877024931608563902133613159356139773653560696149497656960575446119122801989280556865422261054355765985280000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((612312141635127805251704050573570856235684369547108797905848481251537058844620724432926450768128190462030642849638221590905518608815624 : Int) * 4384294211494662969970731321879807002266509869445648510287214194524877596426922681605178234131465374800180843686987765660095850524180480000000000000000000000 - (8470166201848648507962980330024916098278768726175303906510336608310146229803320650587239654787375153616880364566378021622604317793483768995999 : Int) * 4369177485774613885096390387393953456138361247109123517123468480414998253105946137801169967339203630432741614196851123244762420654296875) * (48227236326441292669678044540677877024931608563902133613159356139773653560696149497656960575446119122801989280556865422261054355765985280000000000000000000000 : Int) = (6758737189398219841340846722765572318590131733959101573671665559404941066212809185695231678809605967721531077012047183404559704038292323437622760477810137387 : Int) * 4369177485774613885096390387393953456138361247109123517123468480414998253105946137801169967339203630432741614196851123244762420654296875 * 4384294211494662969970731321879807002266509869445648510287214194524877596426922681605178234131465374800180843686987765660095850524180480000000000000000000000 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G037082E2LogY * q11EdgeS005G037082E2LogH0)) - ((2 : Rat) * ((q11EdgeS005G037082E2LogY * q11EdgeS005G037082E2LogP6) / ((1 : Rat) - (q11EdgeS005G037082E2LogY ^ 2))))) = N3.frac (6758737189398219841340846722765572318590131733959101573671665559404941066212809185695231678809605967721531077012047183404559704038292323437622760477810137387) (48227236326441292669678044540677877024931608563902133613159356139773653560696149497656960575446119122801989280556865422261054355765985280000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G037082E2LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (48227236326441292669678044540677877024931608563902133613159356139773653560696149497656960575446119122801989280556865422261054355765985280000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (48227236326441292669678044540677877024931608563902133613159356139773653560696149497656960575446119122801989280556865422261054355765985280000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((6758737189398219841340846722765572318590131733959101573671665559404941066212809185695231678809605967721531077012047183404559704038292323437622760477810137387 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 48227236326441292669678044540677877024931608563902133613159356139773653560696149497656960575446119122801989280556865422261054355765985280000000000000000000000) * (48227236326441292669678044540677877024931608563902133613159356139773653560696149497656960575446119122801989280556865422261054355765985280000000000000000000000 : Int) = (73615882961140132274696766970152757063229163059128338954716317203058512387227913194791047780064947203433971303486888393013140266953300078920724011784744900907 : Int) * 48227236326441292669678044540677877024931608563902133613159356139773653560696149497656960575446119122801989280556865422261054355765985280000000000000000000000 * 500000000000000000000 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G037082E2LogY * q11EdgeS005G037082E2LogH0)) - ((2 : Rat) * ((q11EdgeS005G037082E2LogY * q11EdgeS005G037082E2LogP6) / ((1 : Rat) - (q11EdgeS005G037082E2LogY ^ 2))))) + ((q11EdgeS005G037082E2LogK : Rat) * L2.lo)) = N3.frac (73615882961140132274696766970152757063229163059128338954716317203058512387227913194791047780064947203433971303486888393013140266953300078920724011784744900907) (48227236326441292669678044540677877024931608563902133613159356139773653560696149497656960575446119122801989280556865422261054355765985280000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (4369177485774613885096390387393953456138361247109123517123468480414998253105946137801169967339203630432741614196851123244762420654296875 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (4384294211494662969970731321879807002266509869445648510287214194524877596426922681605178234131465374800180843686987765660095850524180480000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (9645447265288258533935608908135575404986321712780426722631871227954730712139229899531392115089223824560397856111373084452210871153197056000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((612312141635127805251704050573570856235684369547108797905848481251537058844620724432926450768128190462030642849638221590905518608815624 : Int) * 4384294211494662969970731321879807002266509869445648510287214194524877596426922681605178234131465374800180843686987765660095850524180480000000000000000000000 + (8470166201848648507962980330024916098278768726175303906510336608310146229803320650587239654787375153616880364566378021622604317793483768995999 : Int) * 4369177485774613885096390387393953456138361247109123517123468480414998253105946137801169967339203630432741614196851123244762420654296875) * (9645447265288258533935608908135575404986321712780426722631871227954730712139229899531392115089223824560397856111373084452210871153197056000000000000000000000 : Int) = (1351747437879681236999457478606549500831478456422652741316728283218176858723638401782457470372783777398787279853085350954516032870953604146522843424145609873 : Int) * 4369177485774613885096390387393953456138361247109123517123468480414998253105946137801169967339203630432741614196851123244762420654296875 * 4384294211494662969970731321879807002266509869445648510287214194524877596426922681605178234131465374800180843686987765660095850524180480000000000000000000000 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G037082E2LogY * q11EdgeS005G037082E2LogH0)) + ((2 : Rat) * ((q11EdgeS005G037082E2LogY * q11EdgeS005G037082E2LogP6) / ((1 : Rat) - (q11EdgeS005G037082E2LogY ^ 2))))) = N3.frac (1351747437879681236999457478606549500831478456422652741316728283218176858723638401782457470372783777398787279853085350954516032870953604146522843424145609873) (9645447265288258533935608908135575404986321712780426722631871227954730712139229899531392115089223824560397856111373084452210871153197056000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (9645447265288258533935608908135575404986321712780426722631871227954730712139229899531392115089223824560397856111373084452210871153197056000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1264921011774 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (1377921037898322647705086986876510772140903101825775246090267318279247244591318557075913159298460546365771122301624726350315838736171008000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((1351747437879681236999457478606549500831478456422652741316728283218176858723638401782457470372783777398787279853085350954516032870953604146522843424145609873 : Int) * 1264921011774 + (1 : Int) * 9645447265288258533935608908135575404986321712780426722631871227954730712139229899531392115089223824560397856111373084452210871153197056000000000000000000000) * (1377921037898322647705086986876510772140903101825775246090267318279247244591318557075913159298460546365771122301624726350315838736171008000000000000000000000 : Int) = (193106776841043796090495353360359729964929005111430815787624691201828682093869459643588417601045833232984661869995556363913173305694592592360406203449372839 : Int) * 9645447265288258533935608908135575404986321712780426722631871227954730712139229899531392115089223824560397856111373084452210871153197056000000000000000000000 * 1264921011774 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G037082E2LogY * q11EdgeS005G037082E2LogH0)) + ((2 : Rat) * ((q11EdgeS005G037082E2LogY * q11EdgeS005G037082E2LogP6) / ((1 : Rat) - (q11EdgeS005G037082E2LogY ^ 2))))) + ((q11EdgeS005G037082E2LogUp - q11EdgeS005G037082E2LogDown) / q11EdgeS005G037082E2LogDown)) = N3.frac (193106776841043796090495353360359729964929005111430815787624691201828682093869459643588417601045833232984661869995556363913173305694592592360406203449372839) (1377921037898322647705086986876510772140903101825775246090267318279247244591318557075913159298460546365771122301624726350315838736171008000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G037082E2LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (1377921037898322647705086986876510772140903101825775246090267318279247244591318557075913159298460546365771122301624726350315838736171008000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1377921037898322647705086986876510772140903101825775246090267318279247244591318557075913159298460546365771122301624726350315838736171008000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((193106776841043796090495353360359729964929005111430815787624691201828682093869459643588417601045833232984661869995556363913173305694592592360406203449372839 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 1377921037898322647705086986876510772140903101825775246090267318279247244591318557075913159298460546365771122301624726350315838736171008000000000000000000000) * (1377921037898322647705086986876510772140903101825775246090267318279247244591318557075913159298460546365771122301624726350315838736171008000000000000000000000 : Int) = (2103310941747955579903420345361504510821454359804304905361753687224153698900767251682884514983238219938920494659302226302604160205012349344578216489691279527 : Int) * 1377921037898322647705086986876510772140903101825775246090267318279247244591318557075913159298460546365771122301624726350315838736171008000000000000000000000 * 250000000000000000000 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G037082E2LogY * q11EdgeS005G037082E2LogH0)) + ((2 : Rat) * ((q11EdgeS005G037082E2LogY * q11EdgeS005G037082E2LogP6) / ((1 : Rat) - (q11EdgeS005G037082E2LogY ^ 2))))) + ((q11EdgeS005G037082E2LogUp - q11EdgeS005G037082E2LogDown) / q11EdgeS005G037082E2LogDown)) + ((q11EdgeS005G037082E2LogK : Rat) * L2.hi)) = N3.frac (2103310941747955579903420345361504510821454359804304905361753687224153698900767251682884514983238219938920494659302226302604160205012349344578216489691279527) (1377921037898322647705086986876510772140903101825775246090267318279247244591318557075913159298460546365771122301624726350315838736171008000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (48227236326441292669678044540677877024931608563902133613159356139773653560696149497656960575446119122801989280556865422261054355765985280000000000000000000000 : Nat) := by decide +kernel
  have hInt113 : (1678336257066 : Int) * 48227236326441292669678044540677877024931608563902133613159356139773653560696149497656960575446119122801989280556865422261054355765985280000000000000000000000 ≤ (73615882961140132274696766970152757063229163059128338954716317203058512387227913194791047780064947203433971303486888393013140266953300078920724011784744900907 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (73615882961140132274696766970152757063229163059128338954716317203058512387227913194791047780064947203433971303486888393013140266953300078920724011784744900907 : Int) * 1099511627776 < ((1678336257066 : Int)+1) * 48227236326441292669678044540677877024931608563902133613159356139773653560696149497656960575446119122801989280556865422261054355765985280000000000000000000000 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G037082E2LogY * q11EdgeS005G037082E2LogH0)) - ((2 : Rat) * ((q11EdgeS005G037082E2LogY * q11EdgeS005G037082E2LogP6) / ((1 : Rat) - (q11EdgeS005G037082E2LogY ^ 2))))) + ((q11EdgeS005G037082E2LogK : Rat) * L2.lo))) = N3.frac (1678336257066) 1099511627776 := root129_rdn_cert (1678336257066 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (1377921037898322647705086986876510772140903101825775246090267318279247244591318557075913159298460546365771122301624726350315838736171008000000000000000000000 : Nat) := by decide +kernel
  have hInt117 : ((1678336257068 : Int)-1) * 1377921037898322647705086986876510772140903101825775246090267318279247244591318557075913159298460546365771122301624726350315838736171008000000000000000000000 < (2103310941747955579903420345361504510821454359804304905361753687224153698900767251682884514983238219938920494659302226302604160205012349344578216489691279527 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (2103310941747955579903420345361504510821454359804304905361753687224153698900767251682884514983238219938920494659302226302604160205012349344578216489691279527 : Int) * 1099511627776 ≤ (1678336257068 : Int) * 1377921037898322647705086986876510772140903101825775246090267318279247244591318557075913159298460546365771122301624726350315838736171008000000000000000000000 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G037082E2LogY * q11EdgeS005G037082E2LogH0)) + ((2 : Rat) * ((q11EdgeS005G037082E2LogY * q11EdgeS005G037082E2LogP6) / ((1 : Rat) - (q11EdgeS005G037082E2LogY ^ 2))))) + ((q11EdgeS005G037082E2LogUp - q11EdgeS005G037082E2LogDown) / q11EdgeS005G037082E2LogDown)) + ((q11EdgeS005G037082E2LogK : Rat) * L2.hi))) = N3.frac (1678336257068) 1099511627776 := root129_rup_cert (1678336257068 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G037082E2LogPositive.lo = N3.frac (839168128533) (549755813888) := by simp only [q11EdgeS005G037082E2LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G037082E2LogPositive.hi = N3.frac (419584064267) (274877906944) := by simp only [q11EdgeS005G037082E2LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1678336257066 : Int) * 549755813888 = (839168128533 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G037082E2LogY * q11EdgeS005G037082E2LogH0)) - ((2 : Rat) * ((q11EdgeS005G037082E2LogY * q11EdgeS005G037082E2LogP6) / ((1 : Rat) - (q11EdgeS005G037082E2LogY ^ 2))))) + ((q11EdgeS005G037082E2LogK : Rat) * L2.lo))) = q11EdgeS005G037082E2LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1678336257068 : Int) * 274877906944 = (419584064267 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G037082E2LogY * q11EdgeS005G037082E2LogH0)) + ((2 : Rat) * ((q11EdgeS005G037082E2LogY * q11EdgeS005G037082E2LogP6) / ((1 : Rat) - (q11EdgeS005G037082E2LogY ^ 2))))) + ((q11EdgeS005G037082E2LogUp - q11EdgeS005G037082E2LogDown) / q11EdgeS005G037082E2LogDown)) + ((q11EdgeS005G037082E2LogK : Rat) * L2.hi))) = q11EdgeS005G037082E2LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G037082E2LogValue : QI := ⟨((839168128533 : Rat) / 549755813888), ((419584064267 : Rat) / 274877906944)⟩
theorem q11EdgeS005G037082E2LogValue_exact : logI q11EdgeS005G037082E2LogArgument = q11EdgeS005G037082E2LogValue := by
  refine q11LogI082_exact q11EdgeS005G037082E2LogArgument q11EdgeS005G037082E2LogK q11EdgeS005G037082E2LogPositive q11EdgeS005G037082E2LogValue q11EdgeS005G037082E2LogK_exact q11EdgeS005G037082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G037082E2LogArgument = N3.frac (3178294753975713256211892193141349318923201) (690670011401458990954349657763480025000000) := by simp only [q11EdgeS005G037082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (690670011401458990954349657763480025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 690670011401458990954349657763480025000000 < (3178294753975713256211892193141349318923201 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G037082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G037082E2LogPositive.lo = N3.frac (839168128533) (549755813888) := by simp only [q11EdgeS005G037082E2LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G037082E2LogPositive.hi = N3.frac (419584064267) (274877906944) := by simp only [q11EdgeS005G037082E2LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G037082E2LogValue.lo = N3.frac (839168128533) (549755813888) := by simp only [q11EdgeS005G037082E2LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G037082E2LogValue.hi = N3.frac (419584064267) (274877906944) := by simp only [q11EdgeS005G037082E2LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (839168128533 : Int) * 549755813888 = (839168128533 : Int) * 549755813888 := by decide +kernel
  have hBridge16 : q11EdgeS005G037082E2LogPositive.lo = q11EdgeS005G037082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (419584064267 : Int) * 274877906944 = (419584064267 : Int) * 274877906944 := by decide +kernel
  have hBridge20 : q11EdgeS005G037082E2LogPositive.hi = q11EdgeS005G037082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G037082E2AtanMagnitude : Rat := ((1778967852115369400351 : Rat) / 116482338213750000000)
def q11EdgeS005G037082E2AtanReduced : Rat := ((116482338213750000000 : Rat) / 1778967852115369400351)
def q11EdgeS005G037082E2AtanRatio : Rat := ((116482338213750000000 : Rat) / 1778967852115369400351)
def q11EdgeS005G037082E2AtanDown : Rat := ((17998313621 : Rat) / 274877906944)
def q11EdgeS005G037082E2AtanUp : Rat := ((71993254485 : Rat) / 1099511627776)
def q11EdgeS005G037082E2AtanIndex : Nat := 0
theorem q11EdgeS005G037082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G037082E2AtanArgument = q11EdgeS005G037082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS005G037082E2AtanArgument = N3.frac (-1778967852115369400351) (116482338213750000000) := by simp only [q11EdgeS005G037082E2AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (116482338213750000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-1778967852115369400351 : Int) * 1 < (0 : Int) * 116482338213750000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G037082E2AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G037082E2AtanArgument) = N3.frac (1778967852115369400351) (116482338213750000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-1778967852115369400351) (116482338213750000000))
  have hBridge8 : q11EdgeS005G037082E2AtanMagnitude = N3.frac (1778967852115369400351) (116482338213750000000) := by simp only [q11EdgeS005G037082E2AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (116482338213750000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (116482338213750000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1778967852115369400351 : Int) * 116482338213750000000 = (1778967852115369400351 : Int) * 116482338213750000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G037082E2AtanArgument) = q11EdgeS005G037082E2AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G037082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS005G037082E2AtanMagnitude = q11EdgeS005G037082E2AtanReduced := by
  have hBridge1 : q11EdgeS005G037082E2AtanMagnitude = N3.frac (1778967852115369400351) (116482338213750000000) := by simp only [q11EdgeS005G037082E2AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (116482338213750000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 116482338213750000000 < (1778967852115369400351 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G037082E2AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (116482338213750000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1778967852115369400351 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1778967852115369400351 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 116482338213750000000 * (1778967852115369400351 : Int) = (116482338213750000000 : Int) * 1 * (1778967852115369400351 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G037082E2AtanMagnitude) = N3.frac (116482338213750000000) (1778967852115369400351) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G037082E2AtanReduced = N3.frac (116482338213750000000) (1778967852115369400351) := by simp only [q11EdgeS005G037082E2AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (1778967852115369400351 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1778967852115369400351 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (116482338213750000000 : Int) * 1778967852115369400351 = (116482338213750000000 : Int) * 1778967852115369400351 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G037082E2AtanMagnitude) = q11EdgeS005G037082E2AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G037082E2AtanIndex_exact : atIdx q11EdgeS005G037082E2AtanReduced = q11EdgeS005G037082E2AtanIndex := by
  have hBridge1 : q11EdgeS005G037082E2AtanReduced = N3.frac (116482338213750000000) (1778967852115369400351) := by simp only [q11EdgeS005G037082E2AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (1778967852115369400351 : Int) := by decide +kernel
  have hInt11 : 0 < (8 : Int) := by decide +kernel
  have hInt12 : (116482338213750000000 : Int) * 8 < (1 : Int) * 1778967852115369400351 := by decide +kernel
  have hBridge13 : q11EdgeS005G037082E2AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS005G037082E2AtanIndex]
theorem q11EdgeS005G037082E2AtanRatio_exact : (q11EdgeS005G037082E2AtanReduced - (q11EdgeS005G037082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS005G037082E2AtanReduced * ((q11EdgeS005G037082E2AtanIndex : Rat) / 4)) = q11EdgeS005G037082E2AtanRatio := by
  have hBridge1 : q11EdgeS005G037082E2AtanReduced = N3.frac (116482338213750000000) (1778967852115369400351) := by simp only [q11EdgeS005G037082E2AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS005G037082E2AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS005G037082E2AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS005G037082E2AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G037082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1778967852115369400351 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1778967852115369400351 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((116482338213750000000 : Int) * 1 - (0 : Int) * 1778967852115369400351) * (1778967852115369400351 : Int) = (116482338213750000000 : Int) * 1778967852115369400351 * 1 := by decide +kernel
  have hBridge16 : (q11EdgeS005G037082E2AtanReduced - ((q11EdgeS005G037082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (116482338213750000000) (1778967852115369400351) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1778967852115369400351 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (116482338213750000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1778967852115369400351 * 1 := by decide +kernel
  have hBridge22 : (q11EdgeS005G037082E2AtanReduced * ((q11EdgeS005G037082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G037082E2AtanReduced * ((q11EdgeS005G037082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1778967852115369400351 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1778967852115369400351 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (116482338213750000000 : Int) * 1 * (1778967852115369400351 : Int) = (116482338213750000000 : Int) * 1778967852115369400351 * (1 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G037082E2AtanReduced - ((q11EdgeS005G037082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G037082E2AtanReduced * ((q11EdgeS005G037082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (116482338213750000000) (1778967852115369400351) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G037082E2AtanRatio = N3.frac (116482338213750000000) (1778967852115369400351) := by simp only [q11EdgeS005G037082E2AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (1778967852115369400351 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (1778967852115369400351 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (116482338213750000000 : Int) * 1778967852115369400351 = (116482338213750000000 : Int) * 1778967852115369400351 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G037082E2AtanReduced - ((q11EdgeS005G037082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G037082E2AtanReduced * ((q11EdgeS005G037082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G037082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G037082E2AtanDown_exact : rdn q11EdgeS005G037082E2AtanRatio = q11EdgeS005G037082E2AtanDown := by
  have hBridge1 : q11EdgeS005G037082E2AtanRatio = N3.frac (116482338213750000000) (1778967852115369400351) := by simp only [q11EdgeS005G037082E2AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1778967852115369400351 : Nat) := by decide +kernel
  have hInt3 : (71993254484 : Int) * 1778967852115369400351 ≤ (116482338213750000000 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (116482338213750000000 : Int) * 1099511627776 < ((71993254484 : Int)+1) * 1778967852115369400351 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G037082E2AtanRatio) = N3.frac (71993254484) 1099511627776 := root129_rdn_cert (71993254484 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G037082E2AtanDown = N3.frac (17998313621) (274877906944) := by simp only [q11EdgeS005G037082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (71993254484 : Int) * 274877906944 = (17998313621 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G037082E2AtanRatio) = q11EdgeS005G037082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G037082E2AtanUp_exact : rup q11EdgeS005G037082E2AtanRatio = q11EdgeS005G037082E2AtanUp := by
  have hBridge1 : q11EdgeS005G037082E2AtanRatio = N3.frac (116482338213750000000) (1778967852115369400351) := by simp only [q11EdgeS005G037082E2AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1778967852115369400351 : Nat) := by decide +kernel
  have hInt3 : ((71993254485 : Int)-1) * 1778967852115369400351 < (116482338213750000000 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (116482338213750000000 : Int) * 1099511627776 ≤ (71993254485 : Int) * 1778967852115369400351 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G037082E2AtanRatio) = N3.frac (71993254485) 1099511627776 := root129_rup_cert (71993254485 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G037082E2AtanUp = N3.frac (71993254485) (1099511627776) := by simp only [q11EdgeS005G037082E2AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (71993254485 : Int) * 1099511627776 = (71993254485 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G037082E2AtanRatio) = q11EdgeS005G037082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G037082E2AtanH0 : Rat := ((8520833731702253883529634514816441440644322863332923373255935339585893176637857578759147492009391491992339686865135933 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS005G037082E2AtanH1 : Rat := ((37547884618370979918424859264357616092861756813812425989947681992608941604109661040845229345627 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS005G037082E2AtanH2 : Rat := ((298019494136379955035025722266511001464899092502205148520301066168870733 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS005G037082E2AtanH3 : Rat := ((563312032926725867195964001765870052834449767055 : Rat) / (693 * 2 ^ 152))
def q11EdgeS005G037082E2AtanH4 : Rat := ((828221047346258690425727 : Rat) / (99 * 2 ^ 76))
def q11EdgeS005G037082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G037082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G037082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G037082E2AtanP1 : Rat := ((323939293199874131641 : Rat) / (1 * 2 ^ 76))
def q11EdgeS005G037082E2AtanP2 : Rat := ((104936665678834018825498608125243797352881 : Rat) / (1 * 2 ^ 152))
def q11EdgeS005G037082E2AtanP3 : Rat := ((33993109310752982052539586794692312175014793620461464324607721 : Rat) / (1 * 2 ^ 228))
def q11EdgeS005G037082E2AtanP4 : Rat := ((11011703803791381509005706912387371507875660953712770978276709354665521782839000161 : Rat) / (1 * 2 ^ 304))
def q11EdgeS005G037082E2AtanP5 : Rat := ((3567123547126545581191280852796237958816362687604533281496145580931798734687677903328341505888534194201 : Rat) / (1 * 2 ^ 380))
def q11EdgeS005G037082E2AtanP6 : Rat := ((1155531480612801078541459655999863320211933654584215187169900425766247474610283715555787460550542905869965700097260532813841 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS005G037082E2AtanH6_exact : hsum (-q11EdgeS005G037082E2AtanDown ^ 2) 6 0 = q11EdgeS005G037082E2AtanH6 := by
  have hBridge1 : q11EdgeS005G037082E2AtanDown = N3.frac (17998313621) (274877906944) := by simp only [q11EdgeS005G037082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17998313621 : Int) * (17998313621 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (323939293199874131641 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G037082E2AtanDown * q11EdgeS005G037082E2AtanDown) = N3.frac (323939293199874131641) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082E2AtanDown ^ 2) = (q11EdgeS005G037082E2AtanDown * q11EdgeS005G037082E2AtanDown) := pow_two q11EdgeS005G037082E2AtanDown
  have hBridge8 : (q11EdgeS005G037082E2AtanDown ^ 2) = N3.frac (323939293199874131641) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G037082E2AtanDown ^ 2)) = N3.frac (-323939293199874131641) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (323939293199874131641) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G037082E2AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G037082E2AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G037082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G037082E2AtanH5_exact : hsum (-q11EdgeS005G037082E2AtanDown ^ 2) 5 1 = q11EdgeS005G037082E2AtanH5 := by
  have hBridge1 : q11EdgeS005G037082E2AtanDown = N3.frac (17998313621) (274877906944) := by simp only [q11EdgeS005G037082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17998313621 : Int) * (17998313621 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (323939293199874131641 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G037082E2AtanDown * q11EdgeS005G037082E2AtanDown) = N3.frac (323939293199874131641) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082E2AtanDown ^ 2) = (q11EdgeS005G037082E2AtanDown * q11EdgeS005G037082E2AtanDown) := pow_two q11EdgeS005G037082E2AtanDown
  have hBridge8 : (q11EdgeS005G037082E2AtanDown ^ 2) = N3.frac (323939293199874131641) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G037082E2AtanDown ^ 2)) = N3.frac (-323939293199874131641) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (323939293199874131641) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G037082E2AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G037082E2AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G037082E2AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G037082E2AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-323939293199874131641 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G037082E2AtanDown ^ 2)) * q11EdgeS005G037082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G037082E2AtanDown ^ 2)) * q11EdgeS005G037082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G037082E2AtanDown ^ 2)) * q11EdgeS005G037082E2AtanH6)) = q11EdgeS005G037082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G037082E2AtanDown ^ 2) 5 0 q11EdgeS005G037082E2AtanH6 q11EdgeS005G037082E2AtanH5 q11EdgeS005G037082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_fb95c9235f4b9117 : q11EdgeS005G037082E2AtanH4 = N3.frac (828221047346258690425727) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS005G037082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082E2AtanH4_exact : hsum (-q11EdgeS005G037082E2AtanDown ^ 2) 4 2 = q11EdgeS005G037082E2AtanH4 := by
  have hBridge1 : q11EdgeS005G037082E2AtanDown = N3.frac (17998313621) (274877906944) := by simp only [q11EdgeS005G037082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17998313621 : Int) * (17998313621 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (323939293199874131641 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G037082E2AtanDown * q11EdgeS005G037082E2AtanDown) = N3.frac (323939293199874131641) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082E2AtanDown ^ 2) = (q11EdgeS005G037082E2AtanDown * q11EdgeS005G037082E2AtanDown) := pow_two q11EdgeS005G037082E2AtanDown
  have hBridge8 : (q11EdgeS005G037082E2AtanDown ^ 2) = N3.frac (323939293199874131641) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G037082E2AtanDown ^ 2)) = N3.frac (-323939293199874131641) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (323939293199874131641) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G037082E2AtanH4 = N3.frac (828221047346258690425727) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_fb95c9235f4b9117
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G037082E2AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G037082E2AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-323939293199874131641 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-323939293199874131641 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G037082E2AtanDown ^ 2)) * q11EdgeS005G037082E2AtanH5) = N3.frac (-323939293199874131641) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-323939293199874131641 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (828221047346258690425727 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G037082E2AtanDown ^ 2)) * q11EdgeS005G037082E2AtanH5)) = N3.frac (828221047346258690425727) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (828221047346258690425727 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (828221047346258690425727 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G037082E2AtanDown ^ 2)) * q11EdgeS005G037082E2AtanH5)) = q11EdgeS005G037082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G037082E2AtanDown ^ 2) 4 1 q11EdgeS005G037082E2AtanH5 q11EdgeS005G037082E2AtanH4 q11EdgeS005G037082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_f55a4b25e89aa062 : q11EdgeS005G037082E2AtanH3 = N3.frac (563312032926725867195964001765870052834449767055) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS005G037082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082E2AtanH3_exact : hsum (-q11EdgeS005G037082E2AtanDown ^ 2) 3 3 = q11EdgeS005G037082E2AtanH3 := by
  have hBridge1 : q11EdgeS005G037082E2AtanDown = N3.frac (17998313621) (274877906944) := by simp only [q11EdgeS005G037082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17998313621 : Int) * (17998313621 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (323939293199874131641 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G037082E2AtanDown * q11EdgeS005G037082E2AtanDown) = N3.frac (323939293199874131641) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082E2AtanDown ^ 2) = (q11EdgeS005G037082E2AtanDown * q11EdgeS005G037082E2AtanDown) := pow_two q11EdgeS005G037082E2AtanDown
  have hBridge8 : (q11EdgeS005G037082E2AtanDown ^ 2) = N3.frac (323939293199874131641) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G037082E2AtanDown ^ 2)) = N3.frac (-323939293199874131641) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (323939293199874131641) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G037082E2AtanH3 = N3.frac (563312032926725867195964001765870052834449767055) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_f55a4b25e89aa062
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G037082E2AtanH4 = N3.frac (828221047346258690425727) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_fb95c9235f4b9117
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-323939293199874131641 : Int) * (828221047346258690425727 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-268293340690606529016748876590003024731128007 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G037082E2AtanDown ^ 2)) * q11EdgeS005G037082E2AtanH4) = N3.frac (-268293340690606529016748876590003024731128007) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-268293340690606529016748876590003024731128007 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (563312032926725867195964001765870052834449767055 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G037082E2AtanDown ^ 2)) * q11EdgeS005G037082E2AtanH4)) = N3.frac (563312032926725867195964001765870052834449767055) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (563312032926725867195964001765870052834449767055 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (563312032926725867195964001765870052834449767055 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G037082E2AtanDown ^ 2)) * q11EdgeS005G037082E2AtanH4)) = q11EdgeS005G037082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G037082E2AtanDown ^ 2) 3 2 q11EdgeS005G037082E2AtanH4 q11EdgeS005G037082E2AtanH3 q11EdgeS005G037082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_7f9a98e37f22ff94 : q11EdgeS005G037082E2AtanH2 = N3.frac (298019494136379955035025722266511001464899092502205148520301066168870733) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS005G037082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082E2AtanH2_exact : hsum (-q11EdgeS005G037082E2AtanDown ^ 2) 2 4 = q11EdgeS005G037082E2AtanH2 := by
  have hBridge1 : q11EdgeS005G037082E2AtanDown = N3.frac (17998313621) (274877906944) := by simp only [q11EdgeS005G037082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17998313621 : Int) * (17998313621 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (323939293199874131641 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G037082E2AtanDown * q11EdgeS005G037082E2AtanDown) = N3.frac (323939293199874131641) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082E2AtanDown ^ 2) = (q11EdgeS005G037082E2AtanDown * q11EdgeS005G037082E2AtanDown) := pow_two q11EdgeS005G037082E2AtanDown
  have hBridge8 : (q11EdgeS005G037082E2AtanDown ^ 2) = N3.frac (323939293199874131641) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G037082E2AtanDown ^ 2)) = N3.frac (-323939293199874131641) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (323939293199874131641) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G037082E2AtanH2 = N3.frac (298019494136379955035025722266511001464899092502205148520301066168870733) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_7f9a98e37f22ff94
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G037082E2AtanH3 = N3.frac (563312032926725867195964001765870052834449767055) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_f55a4b25e89aa062
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-323939293199874131641 : Int) * (563312032926725867195964001765870052834449767055 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-182478901797267801648428203672532688877912970984943830035152854887255 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G037082E2AtanDown ^ 2)) * q11EdgeS005G037082E2AtanH3) = N3.frac (-182478901797267801648428203672532688877912970984943830035152854887255) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-182478901797267801648428203672532688877912970984943830035152854887255 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (298019494136379955035025722266511001464899092502205148520301066168870733 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G037082E2AtanDown ^ 2)) * q11EdgeS005G037082E2AtanH3)) = N3.frac (298019494136379955035025722266511001464899092502205148520301066168870733) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (298019494136379955035025722266511001464899092502205148520301066168870733 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (298019494136379955035025722266511001464899092502205148520301066168870733 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G037082E2AtanDown ^ 2)) * q11EdgeS005G037082E2AtanH3)) = q11EdgeS005G037082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G037082E2AtanDown ^ 2) 2 3 q11EdgeS005G037082E2AtanH3 q11EdgeS005G037082E2AtanH2 q11EdgeS005G037082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_192b73561344fb5f : q11EdgeS005G037082E2AtanH1 = N3.frac (37547884618370979918424859264357616092861756813812425989947681992608941604109661040845229345627) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS005G037082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082E2AtanH1_exact : hsum (-q11EdgeS005G037082E2AtanDown ^ 2) 1 5 = q11EdgeS005G037082E2AtanH1 := by
  have hBridge1 : q11EdgeS005G037082E2AtanDown = N3.frac (17998313621) (274877906944) := by simp only [q11EdgeS005G037082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17998313621 : Int) * (17998313621 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (323939293199874131641 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G037082E2AtanDown * q11EdgeS005G037082E2AtanDown) = N3.frac (323939293199874131641) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082E2AtanDown ^ 2) = (q11EdgeS005G037082E2AtanDown * q11EdgeS005G037082E2AtanDown) := pow_two q11EdgeS005G037082E2AtanDown
  have hBridge8 : (q11EdgeS005G037082E2AtanDown ^ 2) = N3.frac (323939293199874131641) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G037082E2AtanDown ^ 2)) = N3.frac (-323939293199874131641) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (323939293199874131641) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G037082E2AtanH1 = N3.frac (37547884618370979918424859264357616092861756813812425989947681992608941604109661040845229345627) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_192b73561344fb5f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G037082E2AtanH2 = N3.frac (298019494136379955035025722266511001464899092502205148520301066168870733) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_7f9a98e37f22ff94
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-323939293199874131641 : Int) * (298019494136379955035025722266511001464899092502205148520301066168870733 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-96540224290322955816017057447692323369379101134075921808193511460024815516801289423954162853 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G037082E2AtanDown ^ 2)) * q11EdgeS005G037082E2AtanH2) = N3.frac (-96540224290322955816017057447692323369379101134075921808193511460024815516801289423954162853) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-96540224290322955816017057447692323369379101134075921808193511460024815516801289423954162853 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37547884618370979918424859264357616092861756813812425989947681992608941604109661040845229345627 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G037082E2AtanDown ^ 2)) * q11EdgeS005G037082E2AtanH2)) = N3.frac (37547884618370979918424859264357616092861756813812425989947681992608941604109661040845229345627) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37547884618370979918424859264357616092861756813812425989947681992608941604109661040845229345627 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37547884618370979918424859264357616092861756813812425989947681992608941604109661040845229345627 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G037082E2AtanDown ^ 2)) * q11EdgeS005G037082E2AtanH2)) = q11EdgeS005G037082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G037082E2AtanDown ^ 2) 1 4 q11EdgeS005G037082E2AtanH2 q11EdgeS005G037082E2AtanH1 q11EdgeS005G037082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_ea5aafdad294fcf6 : q11EdgeS005G037082E2AtanH0 = N3.frac (8520833731702253883529634514816441440644322863332923373255935339585893176637857578759147492009391491992339686865135933) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS005G037082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082E2AtanH0_exact : hsum (-q11EdgeS005G037082E2AtanDown ^ 2) 0 6 = q11EdgeS005G037082E2AtanH0 := by
  have hBridge1 : q11EdgeS005G037082E2AtanDown = N3.frac (17998313621) (274877906944) := by simp only [q11EdgeS005G037082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17998313621 : Int) * (17998313621 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (323939293199874131641 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G037082E2AtanDown * q11EdgeS005G037082E2AtanDown) = N3.frac (323939293199874131641) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082E2AtanDown ^ 2) = (q11EdgeS005G037082E2AtanDown * q11EdgeS005G037082E2AtanDown) := pow_two q11EdgeS005G037082E2AtanDown
  have hBridge8 : (q11EdgeS005G037082E2AtanDown ^ 2) = N3.frac (323939293199874131641) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G037082E2AtanDown ^ 2)) = N3.frac (-323939293199874131641) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (323939293199874131641) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G037082E2AtanH0 = N3.frac (8520833731702253883529634514816441440644322863332923373255935339585893176637857578759147492009391491992339686865135933) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_ea5aafdad294fcf6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G037082E2AtanH1 = N3.frac (37547884618370979918424859264357616092861756813812425989947681992608941604109661040845229345627) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_192b73561344fb5f
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-323939293199874131641 : Int) * (37547884618370979918424859264357616092861756813812425989947681992608941604109661040845229345627 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-12163235204425520879545106870909924018258172427249920771616950771070944502007094275254543814123051469845687285683907 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G037082E2AtanDown ^ 2)) * q11EdgeS005G037082E2AtanH1) = N3.frac (-12163235204425520879545106870909924018258172427249920771616950771070944502007094275254543814123051469845687285683907) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-12163235204425520879545106870909924018258172427249920771616950771070944502007094275254543814123051469845687285683907 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8520833731702253883529634514816441440644322863332923373255935339585893176637857578759147492009391491992339686865135933 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G037082E2AtanDown ^ 2)) * q11EdgeS005G037082E2AtanH1)) = N3.frac (8520833731702253883529634514816441440644322863332923373255935339585893176637857578759147492009391491992339686865135933) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8520833731702253883529634514816441440644322863332923373255935339585893176637857578759147492009391491992339686865135933 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8520833731702253883529634514816441440644322863332923373255935339585893176637857578759147492009391491992339686865135933 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G037082E2AtanDown ^ 2)) * q11EdgeS005G037082E2AtanH1)) = q11EdgeS005G037082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G037082E2AtanDown ^ 2) 0 5 q11EdgeS005G037082E2AtanH1 q11EdgeS005G037082E2AtanH0 q11EdgeS005G037082E2AtanH1_exact hBridge33
theorem q11EdgeS005G037082E2AtanP0_exact : (q11EdgeS005G037082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G037082E2AtanP0 := by
  have hBridge1 : q11EdgeS005G037082E2AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G037082E2AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G037082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_643051265e3b98fe : q11EdgeS005G037082E2AtanP1 = N3.frac (323939293199874131641) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS005G037082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082E2AtanP1_exact : (q11EdgeS005G037082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G037082E2AtanP1 := by
  have hBridge1 : q11EdgeS005G037082E2AtanP1 = N3.frac (323939293199874131641) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_643051265e3b98fe
  have hBridge2 : q11EdgeS005G037082E2AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G037082E2AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G037082E2AtanDown = N3.frac (17998313621) (274877906944) := by simp only [q11EdgeS005G037082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17998313621 : Int) * (17998313621 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (323939293199874131641 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G037082E2AtanDown * q11EdgeS005G037082E2AtanDown) = N3.frac (323939293199874131641) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G037082E2AtanDown ^ 2) = (q11EdgeS005G037082E2AtanDown * q11EdgeS005G037082E2AtanDown) := pow_two q11EdgeS005G037082E2AtanDown
  have hBridge10 : (q11EdgeS005G037082E2AtanDown ^ 2) = N3.frac (323939293199874131641) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (323939293199874131641 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (323939293199874131641 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G037082E2AtanP0 * (q11EdgeS005G037082E2AtanDown ^ 2)) = N3.frac (323939293199874131641) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (323939293199874131641 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (323939293199874131641 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G037082E2AtanP0 * (q11EdgeS005G037082E2AtanDown ^ 2)) = q11EdgeS005G037082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G037082E2AtanDown ^ 2) 0 q11EdgeS005G037082E2AtanP0 q11EdgeS005G037082E2AtanP1 q11EdgeS005G037082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_a874cfa074e5ba45 : q11EdgeS005G037082E2AtanP2 = N3.frac (104936665678834018825498608125243797352881) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS005G037082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082E2AtanP2_exact : (q11EdgeS005G037082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G037082E2AtanP2 := by
  have hBridge1 : q11EdgeS005G037082E2AtanP2 = N3.frac (104936665678834018825498608125243797352881) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_a874cfa074e5ba45
  have hBridge2 : q11EdgeS005G037082E2AtanP1 = N3.frac (323939293199874131641) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_643051265e3b98fe
  have hBridge3 : q11EdgeS005G037082E2AtanDown = N3.frac (17998313621) (274877906944) := by simp only [q11EdgeS005G037082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17998313621 : Int) * (17998313621 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (323939293199874131641 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G037082E2AtanDown * q11EdgeS005G037082E2AtanDown) = N3.frac (323939293199874131641) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G037082E2AtanDown ^ 2) = (q11EdgeS005G037082E2AtanDown * q11EdgeS005G037082E2AtanDown) := pow_two q11EdgeS005G037082E2AtanDown
  have hBridge10 : (q11EdgeS005G037082E2AtanDown ^ 2) = N3.frac (323939293199874131641) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (323939293199874131641 : Int) * (323939293199874131641 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (104936665678834018825498608125243797352881 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G037082E2AtanP1 * (q11EdgeS005G037082E2AtanDown ^ 2)) = N3.frac (104936665678834018825498608125243797352881) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (104936665678834018825498608125243797352881 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (104936665678834018825498608125243797352881 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G037082E2AtanP1 * (q11EdgeS005G037082E2AtanDown ^ 2)) = q11EdgeS005G037082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G037082E2AtanDown ^ 2) 1 q11EdgeS005G037082E2AtanP1 q11EdgeS005G037082E2AtanP2 q11EdgeS005G037082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_9678dedc86db3723 : q11EdgeS005G037082E2AtanP3 = N3.frac (33993109310752982052539586794692312175014793620461464324607721) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS005G037082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082E2AtanP3_exact : (q11EdgeS005G037082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G037082E2AtanP3 := by
  have hBridge1 : q11EdgeS005G037082E2AtanP3 = N3.frac (33993109310752982052539586794692312175014793620461464324607721) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_9678dedc86db3723
  have hBridge2 : q11EdgeS005G037082E2AtanP2 = N3.frac (104936665678834018825498608125243797352881) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_a874cfa074e5ba45
  have hBridge3 : q11EdgeS005G037082E2AtanDown = N3.frac (17998313621) (274877906944) := by simp only [q11EdgeS005G037082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17998313621 : Int) * (17998313621 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (323939293199874131641 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G037082E2AtanDown * q11EdgeS005G037082E2AtanDown) = N3.frac (323939293199874131641) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G037082E2AtanDown ^ 2) = (q11EdgeS005G037082E2AtanDown * q11EdgeS005G037082E2AtanDown) := pow_two q11EdgeS005G037082E2AtanDown
  have hBridge10 : (q11EdgeS005G037082E2AtanDown ^ 2) = N3.frac (323939293199874131641) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (104936665678834018825498608125243797352881 : Int) * (323939293199874131641 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (33993109310752982052539586794692312175014793620461464324607721 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G037082E2AtanP2 * (q11EdgeS005G037082E2AtanDown ^ 2)) = N3.frac (33993109310752982052539586794692312175014793620461464324607721) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (33993109310752982052539586794692312175014793620461464324607721 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (33993109310752982052539586794692312175014793620461464324607721 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G037082E2AtanP2 * (q11EdgeS005G037082E2AtanDown ^ 2)) = q11EdgeS005G037082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G037082E2AtanDown ^ 2) 2 q11EdgeS005G037082E2AtanP2 q11EdgeS005G037082E2AtanP3 q11EdgeS005G037082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_b88334ae82671c57 : q11EdgeS005G037082E2AtanP4 = N3.frac (11011703803791381509005706912387371507875660953712770978276709354665521782839000161) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS005G037082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082E2AtanP4_exact : (q11EdgeS005G037082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G037082E2AtanP4 := by
  have hBridge1 : q11EdgeS005G037082E2AtanP4 = N3.frac (11011703803791381509005706912387371507875660953712770978276709354665521782839000161) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_b88334ae82671c57
  have hBridge2 : q11EdgeS005G037082E2AtanP3 = N3.frac (33993109310752982052539586794692312175014793620461464324607721) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_9678dedc86db3723
  have hBridge3 : q11EdgeS005G037082E2AtanDown = N3.frac (17998313621) (274877906944) := by simp only [q11EdgeS005G037082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17998313621 : Int) * (17998313621 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (323939293199874131641 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G037082E2AtanDown * q11EdgeS005G037082E2AtanDown) = N3.frac (323939293199874131641) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G037082E2AtanDown ^ 2) = (q11EdgeS005G037082E2AtanDown * q11EdgeS005G037082E2AtanDown) := pow_two q11EdgeS005G037082E2AtanDown
  have hBridge10 : (q11EdgeS005G037082E2AtanDown ^ 2) = N3.frac (323939293199874131641) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (33993109310752982052539586794692312175014793620461464324607721 : Int) * (323939293199874131641 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (11011703803791381509005706912387371507875660953712770978276709354665521782839000161 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G037082E2AtanP3 * (q11EdgeS005G037082E2AtanDown ^ 2)) = N3.frac (11011703803791381509005706912387371507875660953712770978276709354665521782839000161) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11011703803791381509005706912387371507875660953712770978276709354665521782839000161 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (11011703803791381509005706912387371507875660953712770978276709354665521782839000161 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G037082E2AtanP3 * (q11EdgeS005G037082E2AtanDown ^ 2)) = q11EdgeS005G037082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G037082E2AtanDown ^ 2) 3 q11EdgeS005G037082E2AtanP3 q11EdgeS005G037082E2AtanP4 q11EdgeS005G037082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_544f95f8a430183e : q11EdgeS005G037082E2AtanP5 = N3.frac (3567123547126545581191280852796237958816362687604533281496145580931798734687677903328341505888534194201) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS005G037082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082E2AtanP5_exact : (q11EdgeS005G037082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G037082E2AtanP5 := by
  have hBridge1 : q11EdgeS005G037082E2AtanP5 = N3.frac (3567123547126545581191280852796237958816362687604533281496145580931798734687677903328341505888534194201) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_544f95f8a430183e
  have hBridge2 : q11EdgeS005G037082E2AtanP4 = N3.frac (11011703803791381509005706912387371507875660953712770978276709354665521782839000161) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_b88334ae82671c57
  have hBridge3 : q11EdgeS005G037082E2AtanDown = N3.frac (17998313621) (274877906944) := by simp only [q11EdgeS005G037082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17998313621 : Int) * (17998313621 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (323939293199874131641 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G037082E2AtanDown * q11EdgeS005G037082E2AtanDown) = N3.frac (323939293199874131641) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G037082E2AtanDown ^ 2) = (q11EdgeS005G037082E2AtanDown * q11EdgeS005G037082E2AtanDown) := pow_two q11EdgeS005G037082E2AtanDown
  have hBridge10 : (q11EdgeS005G037082E2AtanDown ^ 2) = N3.frac (323939293199874131641) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11011703803791381509005706912387371507875660953712770978276709354665521782839000161 : Int) * (323939293199874131641 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (3567123547126545581191280852796237958816362687604533281496145580931798734687677903328341505888534194201 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G037082E2AtanP4 * (q11EdgeS005G037082E2AtanDown ^ 2)) = N3.frac (3567123547126545581191280852796237958816362687604533281496145580931798734687677903328341505888534194201) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3567123547126545581191280852796237958816362687604533281496145580931798734687677903328341505888534194201 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (3567123547126545581191280852796237958816362687604533281496145580931798734687677903328341505888534194201 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G037082E2AtanP4 * (q11EdgeS005G037082E2AtanDown ^ 2)) = q11EdgeS005G037082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G037082E2AtanDown ^ 2) 4 q11EdgeS005G037082E2AtanP4 q11EdgeS005G037082E2AtanP5 q11EdgeS005G037082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_ac9f3e3d15201706 : q11EdgeS005G037082E2AtanP6 = N3.frac (1155531480612801078541459655999863320211933654584215187169900425766247474610283715555787460550542905869965700097260532813841) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS005G037082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082E2AtanP6_exact : (q11EdgeS005G037082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G037082E2AtanP6 := by
  have hBridge1 : q11EdgeS005G037082E2AtanP6 = N3.frac (1155531480612801078541459655999863320211933654584215187169900425766247474610283715555787460550542905869965700097260532813841) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_ac9f3e3d15201706
  have hBridge2 : q11EdgeS005G037082E2AtanP5 = N3.frac (3567123547126545581191280852796237958816362687604533281496145580931798734687677903328341505888534194201) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_544f95f8a430183e
  have hBridge3 : q11EdgeS005G037082E2AtanDown = N3.frac (17998313621) (274877906944) := by simp only [q11EdgeS005G037082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17998313621 : Int) * (17998313621 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (323939293199874131641 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G037082E2AtanDown * q11EdgeS005G037082E2AtanDown) = N3.frac (323939293199874131641) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G037082E2AtanDown ^ 2) = (q11EdgeS005G037082E2AtanDown * q11EdgeS005G037082E2AtanDown) := pow_two q11EdgeS005G037082E2AtanDown
  have hBridge10 : (q11EdgeS005G037082E2AtanDown ^ 2) = N3.frac (323939293199874131641) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3567123547126545581191280852796237958816362687604533281496145580931798734687677903328341505888534194201 : Int) * (323939293199874131641 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (1155531480612801078541459655999863320211933654584215187169900425766247474610283715555787460550542905869965700097260532813841 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G037082E2AtanP5 * (q11EdgeS005G037082E2AtanDown ^ 2)) = N3.frac (1155531480612801078541459655999863320211933654584215187169900425766247474610283715555787460550542905869965700097260532813841) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1155531480612801078541459655999863320211933654584215187169900425766247474610283715555787460550542905869965700097260532813841 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (1155531480612801078541459655999863320211933654584215187169900425766247474610283715555787460550542905869965700097260532813841 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G037082E2AtanP5 * (q11EdgeS005G037082E2AtanDown ^ 2)) = q11EdgeS005G037082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G037082E2AtanDown ^ 2) 5 q11EdgeS005G037082E2AtanP5 q11EdgeS005G037082E2AtanP6 q11EdgeS005G037082E2AtanP5_exact hBridge19
def q11EdgeS005G037082E2AtanSeries : QI := ⟨((150638828248848643981480707551952741027236434111659150360630891777936639279967337025924503451820040249126846462015799186858806041441290046738310160665459 : Rat) / (45045 * 2 ^ 494)), ((150638828250944176930470676707767872258892493467555162206028754483688754952508309193535256499407625935586464862206843978915966683326456905549869244003469 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS005G037082E2AtanShifted : QI := ⟨((150638828248848643981480707551952741027236434111659150360630891777936639279967337025924503451820040249126846462015799186858806041441290046738310160665459 : Rat) / (45045 * 2 ^ 494)), ((150638828250944176930470676707767872258892493467555162206028754483688754952508309193535256499407625935586464862206843978915966683326456905549869244003469 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS005G037082E2AtanPositive : QI := ⟨((66153062813444299094730485370563519222952487634836356400755638772180703647400881271868885475706096129116187843321947136357924427647718105350686934044935532043829321063 : Rat) / (859165191650390625 * 2 ^ 494)), ((66153062813484268214002898453173761873312269748938404314176869212912999360305214302184087929242144157155226049707419145088683671169790061733972080382438630785132978841 : Rat) / (859165191650390625 * 2 ^ 494))⟩
def q11EdgeS005G037082E2AtanValue : QI := ⟨((-1655218193423 : Rat) / 1099511627776), ((-1655218193421 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_373ef16f4c96e01e : q11EdgeS005G037082E2AtanSeries.lo = N3.frac (150638828248848643981480707551952741027236434111659150360630891777936639279967337025924503451820040249126846462015799186858806041441290046738310160665459) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G037082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_88c01d16b05d831a : q11EdgeS005G037082E2AtanSeries.hi = N3.frac (150638828250944176930470676707767872258892493467555162206028754483688754952508309193535256499407625935586464862206843978915966683326456905549869244003469) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G037082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082E2AtanSeries_exact : atser q11EdgeS005G037082E2AtanRatio = q11EdgeS005G037082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G037082E2AtanRatio q11EdgeS005G037082E2AtanDown q11EdgeS005G037082E2AtanUp q11EdgeS005G037082E2AtanH0 q11EdgeS005G037082E2AtanP6 q11EdgeS005G037082E2AtanSeries
    q11EdgeS005G037082E2AtanDown_exact q11EdgeS005G037082E2AtanUp_exact q11EdgeS005G037082E2AtanH0_exact q11EdgeS005G037082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G037082E2AtanDown = N3.frac (17998313621) (274877906944) := by simp only [q11EdgeS005G037082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G037082E2AtanUp = N3.frac (71993254485) (1099511627776) := by simp only [q11EdgeS005G037082E2AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G037082E2AtanH0 = N3.frac (8520833731702253883529634514816441440644322863332923373255935339585893176637857578759147492009391491992339686865135933) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_ea5aafdad294fcf6
  have hBridge7 : q11EdgeS005G037082E2AtanP6 = N3.frac (1155531480612801078541459655999863320211933654584215187169900425766247474610283715555787460550542905869965700097260532813841) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_ac9f3e3d15201706
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (274877906944 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 274877906944 ≤ (17998313621 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G037082E2AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (17998313621 : Int) * (8520833731702253883529634514816441440644322863332923373255935339585893176637857578759147492009391491992339686865135933 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (153360637815572935588331568445172484295897579207446676206621568141564041660532111044038844583780619550247239813763650852930443393 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G037082E2AtanDown * q11EdgeS005G037082E2AtanH0) = N3.frac (153360637815572935588331568445172484295897579207446676206621568141564041660532111044038844583780619550247239813763650852930443393) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (17998313621 : Int) * (1155531480612801078541459655999863320211933654584215187169900425766247474610283715555787460550542905869965700097260532813841 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (20797617987007675078876244139804314370308730102051389294835083274282351284335121064362219036607836541664324514863325272529071927628261 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G037082E2AtanDown * q11EdgeS005G037082E2AtanP6) = N3.frac (20797617987007675078876244139804314370308730102051389294835083274282351284335121064362219036607836541664324514863325272529071927628261) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (20797617987007675078876244139804314370308730102051389294835083274282351284335121064362219036607836541664324514863325272529071927628261 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (20797617987007675078876244139804314370308730102051389294835083274282351284335121064362219036607836541664324514863325272529071927628261 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G037082E2AtanDown * q11EdgeS005G037082E2AtanP6) / (13 : Rat)) = N3.frac (20797617987007675078876244139804314370308730102051389294835083274282351284335121064362219036607836541664324514863325272529071927628261) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((153360637815572935588331568445172484295897579207446676206621568141564041660532111044038844583780619550247239813763650852930443393 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (20797617987007675078876244139804314370308730102051389294835083274282351284335121064362219036607836541664324514863325272529071927628261 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (150638828248848643981480707551952741027236434111659150360630891777936639279967337025924503451820040249126846462015799186858806041441290046738310160665459 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G037082E2AtanDown * q11EdgeS005G037082E2AtanH0) - ((q11EdgeS005G037082E2AtanDown * q11EdgeS005G037082E2AtanP6) / (13 : Rat))) = N3.frac (150638828248848643981480707551952741027236434111659150360630891777936639279967337025924503451820040249126846462015799186858806041441290046738310160665459) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((153360637815572935588331568445172484295897579207446676206621568141564041660532111044038844583780619550247239813763650852930443393 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (20797617987007675078876244139804314370308730102051389294835083274282351284335121064362219036607836541664324514863325272529071927628261 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (150638828248848788108973357515141037639608322955557736600130498994064452487094427802618903894209016279304770154323032920627694044285428673206768624514189 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G037082E2AtanDown * q11EdgeS005G037082E2AtanH0) + ((q11EdgeS005G037082E2AtanDown * q11EdgeS005G037082E2AtanP6) / (13 : Rat))) = N3.frac (150638828248848788108973357515141037639608322955557736600130498994064452487094427802618903894209016279304770154323032920627694044285428673206768624514189) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((71993254485 : Int) * 274877906944 - (17998313621 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := by decide +kernel
  have hBridge43 : (q11EdgeS005G037082E2AtanUp - q11EdgeS005G037082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((150638828248848788108973357515141037639608322955557736600130498994064452487094427802618903894209016279304770154323032920627694044285428673206768624514189 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 494 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (150638828250944176930470676707767872258892493467555162206028754483688754952508309193535256499407625935586464862206843978915966683326456905549869244003469 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G037082E2AtanDown * q11EdgeS005G037082E2AtanH0) + ((q11EdgeS005G037082E2AtanDown * q11EdgeS005G037082E2AtanP6) / (13 : Rat))) + (q11EdgeS005G037082E2AtanUp - q11EdgeS005G037082E2AtanDown)) = N3.frac (150638828250944176930470676707767872258892493467555162206028754483688754952508309193535256499407625935586464862206843978915966683326456905549869244003469) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G037082E2AtanSeries.lo = N3.frac (150638828248848643981480707551952741027236434111659150360630891777936639279967337025924503451820040249126846462015799186858806041441290046738310160665459) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_373ef16f4c96e01e
  have hBridge52 : q11EdgeS005G037082E2AtanSeries.hi = N3.frac (150638828250944176930470676707767872258892493467555162206028754483688754952508309193535256499407625935586464862206843978915966683326456905549869244003469) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_88c01d16b05d831a
  have hInt53 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (150638828248848643981480707551952741027236434111659150360630891777936639279967337025924503451820040249126846462015799186858806041441290046738310160665459 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (150638828248848643981480707551952741027236434111659150360630891777936639279967337025924503451820040249126846462015799186858806041441290046738310160665459 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G037082E2AtanDown * q11EdgeS005G037082E2AtanH0) - ((q11EdgeS005G037082E2AtanDown * q11EdgeS005G037082E2AtanP6) / (13 : Rat))) = q11EdgeS005G037082E2AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (150638828250944176930470676707767872258892493467555162206028754483688754952508309193535256499407625935586464862206843978915966683326456905549869244003469 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (150638828250944176930470676707767872258892493467555162206028754483688754952508309193535256499407625935586464862206843978915966683326456905549869244003469 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G037082E2AtanDown * q11EdgeS005G037082E2AtanH0) + ((q11EdgeS005G037082E2AtanDown * q11EdgeS005G037082E2AtanP6) / (13 : Rat))) + (q11EdgeS005G037082E2AtanUp - q11EdgeS005G037082E2AtanDown)) = q11EdgeS005G037082E2AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_e80c8610430725ea : q11EdgeS005G037082E2AtanShifted.lo = N3.frac (150638828248848643981480707551952741027236434111659150360630891777936639279967337025924503451820040249126846462015799186858806041441290046738310160665459) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G037082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_108eec32a2e035ea : q11EdgeS005G037082E2AtanShifted.hi = N3.frac (150638828250944176930470676707767872258892493467555162206028754483688754952508309193535256499407625935586464862206843978915966683326456905549869244003469) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G037082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082E2AtanShifted_exact : atanS q11EdgeS005G037082E2AtanReduced = q11EdgeS005G037082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G037082E2AtanReduced q11EdgeS005G037082E2AtanRatio q11EdgeS005G037082E2AtanIndex q11EdgeS005G037082E2AtanSeries q11EdgeS005G037082E2AtanShifted
    q11EdgeS005G037082E2AtanIndex_exact q11EdgeS005G037082E2AtanRatio_exact q11EdgeS005G037082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G037082E2AtanSeries.lo = N3.frac (150638828248848643981480707551952741027236434111659150360630891777936639279967337025924503451820040249126846462015799186858806041441290046738310160665459) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_373ef16f4c96e01e
  have hBridge5 : q11EdgeS005G037082E2AtanSeries.hi = N3.frac (150638828250944176930470676707767872258892493467555162206028754483688754952508309193535256499407625935586464862206843978915966683326456905549869244003469) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_88c01d16b05d831a
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (150638828248848643981480707551952741027236434111659150360630891777936639279967337025924503451820040249126846462015799186858806041441290046738310160665459 : Int) * 1) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (150638828248848643981480707551952741027236434111659150360630891777936639279967337025924503451820040249126846462015799186858806041441290046738310160665459 : Int) * 1 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS005G037082E2AtanSeries.lo) = N3.frac (150638828248848643981480707551952741027236434111659150360630891777936639279967337025924503451820040249126846462015799186858806041441290046738310160665459) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (150638828250944176930470676707767872258892493467555162206028754483688754952508309193535256499407625935586464862206843978915966683326456905549869244003469 : Int) * 1) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (150638828250944176930470676707767872258892493467555162206028754483688754952508309193535256499407625935586464862206843978915966683326456905549869244003469 : Int) * 1 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS005G037082E2AtanSeries.hi) = N3.frac (150638828250944176930470676707767872258892493467555162206028754483688754952508309193535256499407625935586464862206843978915966683326456905549869244003469) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS005G037082E2AtanShifted.lo = N3.frac (150638828248848643981480707551952741027236434111659150360630891777936639279967337025924503451820040249126846462015799186858806041441290046738310160665459) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e80c8610430725ea
  have hBridge17 : q11EdgeS005G037082E2AtanShifted.hi = N3.frac (150638828250944176930470676707767872258892493467555162206028754483688754952508309193535256499407625935586464862206843978915966683326456905549869244003469) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_108eec32a2e035ea
  have hInt18 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (150638828248848643981480707551952741027236434111659150360630891777936639279967337025924503451820040249126846462015799186858806041441290046738310160665459 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (150638828248848643981480707551952741027236434111659150360630891777936639279967337025924503451820040249126846462015799186858806041441290046738310160665459 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS005G037082E2AtanSeries.lo) = q11EdgeS005G037082E2AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (150638828250944176930470676707767872258892493467555162206028754483688754952508309193535256499407625935586464862206843978915966683326456905549869244003469 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (150638828250944176930470676707767872258892493467555162206028754483688754952508309193535256499407625935586464862206843978915966683326456905549869244003469 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS005G037082E2AtanSeries.hi) = q11EdgeS005G037082E2AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS005G037082E2AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_65f1b7134eadf2e5 : q11EdgeS005G037082E2AtanPositive.lo = N3.frac (66153062813444299094730485370563519222952487634836356400755638772180703647400881271868885475706096129116187843321947136357924427647718105350686934044935532043829321063) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G037082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f48cf539ded49c08 : q11EdgeS005G037082E2AtanPositive.hi = N3.frac (66153062813484268214002898453173761873312269748938404314176869212912999360305214302184087929242144157155226049707419145088683671169790061733972080382438630785132978841) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G037082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082E2AtanPositive_exact : atanP q11EdgeS005G037082E2AtanMagnitude = q11EdgeS005G037082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G037082E2AtanMagnitude q11EdgeS005G037082E2AtanReduced q11EdgeS005G037082E2AtanShifted q11EdgeS005G037082E2AtanPositive
    q11EdgeS005G037082E2AtanReduced_exact q11EdgeS005G037082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G037082E2AtanMagnitude = N3.frac (1778967852115369400351) (116482338213750000000) := by simp only [q11EdgeS005G037082E2AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (116482338213750000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 116482338213750000000 < (1778967852115369400351 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G037082E2AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G037082E2AtanShifted.lo = N3.frac (150638828248848643981480707551952741027236434111659150360630891777936639279967337025924503451820040249126846462015799186858806041441290046738310160665459) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e80c8610430725ea
  have hBridge24 : q11EdgeS005G037082E2AtanShifted.hi = N3.frac (150638828250944176930470676707767872258892493467555162206028754483688754952508309193535256499407625935586464862206843978915966683326456905549869244003469) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_108eec32a2e035ea
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) - (150638828250944176930470676707767872258892493467555162206028754483688754952508309193535256499407625935586464862206843978915966683326456905549869244003469 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (66153062813444299094730485370563519222952487634836356400755638772180703647400881271868885475706096129116187843321947136357924427647718105350686934044935532043829321063 : Int) * 100000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G037082E2AtanShifted.hi) = N3.frac (66153062813444299094730485370563519222952487634836356400755638772180703647400881271868885475706096129116187843321947136357924427647718105350686934044935532043829321063) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) - (150638828248848643981480707551952741027236434111659150360630891777936639279967337025924503451820040249126846462015799186858806041441290046738310160665459 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (66153062813484268214002898453173761873312269748938404314176869212912999360305214302184087929242144157155226049707419145088683671169790061733972080382438630785132978841 : Int) * 200000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G037082E2AtanShifted.lo) = N3.frac (66153062813484268214002898453173761873312269748938404314176869212912999360305214302184087929242144157155226049707419145088683671169790061733972080382438630785132978841) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G037082E2AtanPositive.lo = N3.frac (66153062813444299094730485370563519222952487634836356400755638772180703647400881271868885475706096129116187843321947136357924427647718105350686934044935532043829321063) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_65f1b7134eadf2e5
  have hBridge46 : q11EdgeS005G037082E2AtanPositive.hi = N3.frac (66153062813484268214002898453173761873312269748938404314176869212912999360305214302184087929242144157155226049707419145088683671169790061733972080382438630785132978841) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f48cf539ded49c08
  have hInt47 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (66153062813444299094730485370563519222952487634836356400755638772180703647400881271868885475706096129116187843321947136357924427647718105350686934044935532043829321063 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (66153062813444299094730485370563519222952487634836356400755638772180703647400881271868885475706096129116187843321947136357924427647718105350686934044935532043829321063 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G037082E2AtanShifted.hi) = q11EdgeS005G037082E2AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (66153062813484268214002898453173761873312269748938404314176869212912999360305214302184087929242144157155226049707419145088683671169790061733972080382438630785132978841 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (66153062813484268214002898453173761873312269748938404314176869212912999360305214302184087929242144157155226049707419145088683671169790061733972080382438630785132978841 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G037082E2AtanShifted.lo) = q11EdgeS005G037082E2AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G037082E2AtanValue_exact : atanI q11EdgeS005G037082E2AtanArgument = q11EdgeS005G037082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G037082E2AtanArgument q11EdgeS005G037082E2AtanMagnitude q11EdgeS005G037082E2AtanPositive q11EdgeS005G037082E2AtanValue
    q11EdgeS005G037082E2AtanMagnitude_exact q11EdgeS005G037082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G037082E2AtanArgument = N3.frac (-1778967852115369400351) (116482338213750000000) := by simp only [q11EdgeS005G037082E2AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (116482338213750000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-1778967852115369400351 : Int) * 1 < (0 : Int) * 116482338213750000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G037082E2AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G037082E2AtanPositive.lo = N3.frac (66153062813444299094730485370563519222952487634836356400755638772180703647400881271868885475706096129116187843321947136357924427647718105350686934044935532043829321063) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_65f1b7134eadf2e5
  have hBridge10 : q11EdgeS005G037082E2AtanPositive.hi = N3.frac (66153062813484268214002898453173761873312269748938404314176869212912999360305214302184087929242144157155226049707419145088683671169790061733972080382438630785132978841) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f48cf539ded49c08
  have hBridge11 : (-q11EdgeS005G037082E2AtanPositive.hi) = N3.frac (-66153062813484268214002898453173761873312269748938404314176869212912999360305214302184087929242144157155226049707419145088683671169790061733972080382438630785132978841) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (66153062813484268214002898453173761873312269748938404314176869212912999360305214302184087929242144157155226049707419145088683671169790061733972080382438630785132978841) (((859165191650390625 * 2 ^ 494 : Nat) : Int)))
  have hInt12 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt13 : (-1655218193423 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) ≤ (-66153062813484268214002898453173761873312269748938404314176869212912999360305214302184087929242144157155226049707419145088683671169790061733972080382438630785132978841 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 40636483246415736225811625692698884882768856636226424461939389180539454440407022327282697641164323386221951015887861579973478333181824483734669529813773533912324112384 rfl
  have hInt14 : (-66153062813484268214002898453173761873312269748938404314176869212912999360305214302184087929242144157155226049707419145088683671169790061733972080382438630785132978841 : Int) * 1099511627776 < ((-1655218193423 : Int)+1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3307005331391723168745889062311482692995394406380958503826462458937067426823084659692048737740362814057550269225813835128226061966157019897155775786226466087675887615 rfl
  have hBridge15 : (rdn (-q11EdgeS005G037082E2AtanPositive.hi)) = N3.frac (-1655218193423) 1099511627776 := root129_rdn_cert (-1655218193423 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G037082E2AtanPositive.lo) = N3.frac (-66153062813444299094730485370563519222952487634836356400755638772180703647400881271868885475706096129116187843321947136357924427647718105350686934044935532043829321063) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (66153062813444299094730485370563519222952487634836356400755638772180703647400881271868885475706096129116187843321947136357924427647718105350686934044935532043829321063) (((859165191650390625 * 2 ^ 494 : Nat) : Int)))
  have hInt17 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((-1655218193421 : Int)-1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) < (-66153062813444299094730485370563519222952487634836356400755638772180703647400881271868885475706096129116187843321947136357924427647718105350686934044935532043829321063 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 40639506060592278063519966405112981628037871454540440542541890289892511298647919386717125665577424762288215368415765730183494085220567988013240996708615021703947354111 rfl
  have hInt19 : (-66153062813444299094730485370563519222952487634836356400755638772180703647400881271868885475706096129116187843321947136357924427647718105350686934044935532043829321063 : Int) * 1099511627776 ≤ (-1655218193421 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3303982517215181331037548349897385947726379588066942423223961349584010568582187600257620713327261437991285916697909684918210309927413515618584308891384978296052645888 rfl
  have hBridge20 : (rup (-q11EdgeS005G037082E2AtanPositive.lo)) = N3.frac (-1655218193421) 1099511627776 := root129_rup_cert (-1655218193421 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G037082E2AtanValue.lo = N3.frac (-1655218193423) (1099511627776) := by simp only [q11EdgeS005G037082E2AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G037082E2AtanValue.hi = N3.frac (-1655218193421) (1099511627776) := by simp only [q11EdgeS005G037082E2AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-1655218193423 : Int) * 1099511627776 = (-1655218193423 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G037082E2AtanPositive.hi)) = q11EdgeS005G037082E2AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-1655218193421 : Int) * 1099511627776 = (-1655218193421 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G037082E2AtanPositive.lo)) = q11EdgeS005G037082E2AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G037082E2 : EV := ⟨⟨((325292051757 : Rat) / 1099511627776), ((20330753235 : Rat) / 68719476736)⟩, ⟨((839168128533 : Rat) / 1099511627776), ((419584064267 : Rat) / 549755813888)⟩, ⟨((-1655218193423 : Rat) / 1099511627776), ((-1655218193421 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G037082E2AtU_exact : edge q11EdgeS005G037082E2U q11EdgeS005G037082Y = q11EdgeS005G037082E2 := by
  refine q11Edge082_exact q11EdgeS005G037082E2U q11EdgeS005G037082Y q11EdgeS005G037082E2LogArgument q11EdgeS005G037082E2AtanArgument q11EdgeS005G037082E2LogValue q11EdgeS005G037082E2AtanValue q11EdgeS005G037082E2
    q11EdgeS005G037082E2LogArgument_exact q11EdgeS005G037082E2AtanArgument_exact q11EdgeS005G037082E2LogValue_exact q11EdgeS005G037082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G037082E2U = N3.frac (-1778967852115369400351) (831065587905948005000) := by simp only [q11EdgeS005G037082E2U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (-1778967852115369400351 : Int) * 1 < (0 : Int) * 831065587905948005000 := by decide +kernel
  have hBridge19 : q11EdgeS005G037082E2U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (166213117581189601 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 166213117581189601 ≤ (23296467642750000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G037082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G037082E2LogValue.lo = N3.frac (839168128533) (549755813888) := by simp only [q11EdgeS005G037082E2LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G037082E2LogValue.hi = N3.frac (419584064267) (274877906944) := by simp only [q11EdgeS005G037082E2LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (839168128533 : Int) * (1099511627776 : Int) = (839168128533 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082E2LogValue.lo) = N3.frac (839168128533) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (419584064267 : Int) * (549755813888 : Int) = (419584064267 : Int) * 2 * 274877906944 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082E2LogValue.hi) = N3.frac (419584064267) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G037082E2AtanValue.lo = N3.frac (-1655218193423) (1099511627776) := by simp only [q11EdgeS005G037082E2AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G037082E2AtanValue.hi = N3.frac (-1655218193421) (1099511627776) := by simp only [q11EdgeS005G037082E2AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((419584064267 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-130171749621 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082E2LogValue.hi) - (1 : Rat)) = N3.frac (-130171749621) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (831065587905948005000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (456883138673543655084984893440000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-1778967852115369400351 : Int) * (-130171749621 : Int) * (456883138673543655084984893440000 : Int) = (231571357829370020788415281516971 : Int) * 831065587905948005000 * 549755813888 := by decide +kernel
  have hBridge47 : (q11EdgeS005G037082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082E2LogValue.hi) - (1 : Rat))) = N3.frac (231571357829370020788415281516971) (456883138673543655084984893440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (166213117581189601 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (11422078466838591377124622336 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (23296467642750000 : Int) * (-1655218193423 : Int) * (11422078466838591377124622336 : Int) = (-2410046067798126897727078125 : Int) * 166213117581189601 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G037082Y * q11EdgeS005G037082E2AtanValue.lo) = N3.frac (-2410046067798126897727078125) (11422078466838591377124622336) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (456883138673543655084984893440000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (11422078466838591377124622336 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (456883138673543655084984893440000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((231571357829370020788415281516971 : Int) * 11422078466838591377124622336 + (-2410046067798126897727078125 : Int) * 456883138673543655084984893440000) * (456883138673543655084984893440000 : Int) = (135169515117444944879332156516971 : Int) * 456883138673543655084984893440000 * 11422078466838591377124622336 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G037082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS005G037082Y * q11EdgeS005G037082E2AtanValue.lo)) = N3.frac (135169515117444944879332156516971) (456883138673543655084984893440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((839168128533 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-260343499243 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082E2LogValue.lo) - (1 : Rat)) = N3.frac (-260343499243) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (831065587905948005000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (913766277347087310169969786880000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-1778967852115369400351 : Int) * (-260343499243 : Int) * (913766277347087310169969786880000 : Int) = (463142715660519009428945932434293 : Int) * 831065587905948005000 * 1099511627776 := by decide +kernel
  have hBridge67 : (q11EdgeS005G037082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082E2LogValue.lo) - (1 : Rat))) = N3.frac (463142715660519009428945932434293) (913766277347087310169969786880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (166213117581189601 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (878621420526045490548047872 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (23296467642750000 : Int) * (-1655218193421 : Int) * (878621420526045490548047872 : Int) = (-185388159061170372251671875 : Int) * 166213117581189601 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G037082Y * q11EdgeS005G037082E2AtanValue.hi) = N3.frac (-185388159061170372251671875) (878621420526045490548047872) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (913766277347087310169969786880000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (878621420526045490548047872 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (913766277347087310169969786880000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((463142715660519009428945932434293 : Int) * 878621420526045490548047872 + (-185388159061170372251671875 : Int) * 913766277347087310169969786880000) * (913766277347087310169969786880000 : Int) = (270339030236901822287207182434293 : Int) * 913766277347087310169969786880000 * 878621420526045490548047872 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G037082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS005G037082Y * q11EdgeS005G037082E2AtanValue.hi)) = N3.frac (270339030236901822287207182434293) (913766277347087310169969786880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (456883138673543655084984893440000 : Nat) := by decide +kernel
  have hInt79 : (325292051757 : Int) * 456883138673543655084984893440000 ≤ (135169515117444944879332156516971 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (135169515117444944879332156516971 : Int) * 1099511627776 < ((325292051757 : Int)+1) * 456883138673543655084984893440000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G037082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS005G037082Y * q11EdgeS005G037082E2AtanValue.lo))) = N3.frac (325292051757) 1099511627776 := root129_rdn_cert (325292051757 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (913766277347087310169969786880000 : Nat) := by decide +kernel
  have hInt83 : ((325292051760 : Int)-1) * 913766277347087310169969786880000 < (270339030236901822287207182434293 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (270339030236901822287207182434293 : Int) * 1099511627776 ≤ (325292051760 : Int) * 913766277347087310169969786880000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G037082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS005G037082Y * q11EdgeS005G037082E2AtanValue.hi))) = N3.frac (325292051760) 1099511627776 := root129_rup_cert (325292051760 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G037082E2.g.lo = N3.frac (325292051757) (1099511627776) := by simp only [q11EdgeS005G037082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (325292051757 : Int) * 1099511627776 = (325292051757 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G037082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS005G037082Y * q11EdgeS005G037082E2AtanValue.lo))) = q11EdgeS005G037082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G037082E2.g.hi = N3.frac (20330753235) (68719476736) := by simp only [q11EdgeS005G037082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (325292051760 : Int) * 68719476736 = (20330753235 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G037082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS005G037082Y * q11EdgeS005G037082E2AtanValue.hi))) = q11EdgeS005G037082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G037082E2.l.lo = N3.frac (839168128533) (1099511627776) := by simp only [q11EdgeS005G037082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (839168128533 : Int) * 1099511627776 = (839168128533 : Int) * 1099511627776 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082E2LogValue.lo) = q11EdgeS005G037082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G037082E2.l.hi = N3.frac (419584064267) (549755813888) := by simp only [q11EdgeS005G037082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (419584064267 : Int) * 549755813888 = (419584064267 : Int) * 549755813888 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082E2LogValue.hi) = q11EdgeS005G037082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G037082E2.a.lo = N3.frac (-1655218193423) (1099511627776) := by simp only [q11EdgeS005G037082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-1655218193423 : Int) * 1099511627776 = (-1655218193423 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G037082E2AtanValue.lo = q11EdgeS005G037082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G037082E2.a.hi = N3.frac (-1655218193421) (1099511627776) := by simp only [q11EdgeS005G037082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-1655218193421 : Int) * 1099511627776 = (-1655218193421 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G037082E2AtanValue.hi = q11EdgeS005G037082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G037082E2_exact : edge (q11EdgeS005G037082X - 2) q11EdgeS005G037082Y = q11EdgeS005G037082E2 := by
  rw [q11EdgeS005G037082E2U_exact]
  exact q11EdgeS005G037082E2AtU_exact

end Li2Lean.P0.Q11Data
end
