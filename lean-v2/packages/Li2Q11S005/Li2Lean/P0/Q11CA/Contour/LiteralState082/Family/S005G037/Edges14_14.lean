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

def q11EdgeS005G037082E0U : Rat := ((-116836676303473390351 : Rat) / 831065587905948005000)
def q11EdgeS005G037082E0LogArgument : Rat := ((27218944045385063998907787703130419903201 : Rat) / 690670011401458990954349657763480025000000)
def q11EdgeS005G037082E0AtanArgument : Rat := ((-116836676303473390351 : Rat) / 116482338213750000000)
theorem q11EdgeS005G037082E0U_exact : q11EdgeS005G037082X = q11EdgeS005G037082E0U := by
  have hBridge1 : q11EdgeS005G037082X = N3.frac (-116836676303473390351) (831065587905948005000) := by simp only [q11EdgeS005G037082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G037082E0U = N3.frac (-116836676303473390351) (831065587905948005000) := by simp only [q11EdgeS005G037082E0U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (831065587905948005000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (831065587905948005000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-116836676303473390351 : Int) * 831065587905948005000 = (-116836676303473390351 : Int) * 831065587905948005000 := by decide +kernel
  have hBridge6 : q11EdgeS005G037082X = q11EdgeS005G037082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS005G037082E0LogArgument_exact : q11EdgeS005G037082E0U ^ 2 + q11EdgeS005G037082Y ^ 2 = q11EdgeS005G037082E0LogArgument := by
  have hBridge1 : q11EdgeS005G037082E0U = N3.frac (-116836676303473390351) (831065587905948005000) := by simp only [q11EdgeS005G037082E0U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (831065587905948005000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (831065587905948005000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (690670011401458990954349657763480025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-116836676303473390351 : Int) * (-116836676303473390351 : Int) * (690670011401458990954349657763480025000000 : Int) = (13650808929642620458218725203130419903201 : Int) * 831065587905948005000 * 831065587905948005000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G037082E0U * q11EdgeS005G037082E0U) = N3.frac (13650808929642620458218725203130419903201) (690670011401458990954349657763480025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082E0U ^ 2) = (q11EdgeS005G037082E0U * q11EdgeS005G037082E0U) := pow_two q11EdgeS005G037082E0U
  have hBridge8 : (q11EdgeS005G037082E0U ^ 2) = N3.frac (13650808929642620458218725203130419903201) (690670011401458990954349657763480025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((13650808929642620458218725203130419903201 : Int) * 27626800456058359638173986310539201 + (542725404629697741627562500000000 : Int) * 690670011401458990954349657763480025000000) * (690670011401458990954349657763480025000000 : Int) = (27218944045385063998907787703130419903201 : Int) * 690670011401458990954349657763480025000000 * 27626800456058359638173986310539201 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G037082E0U ^ 2) + (q11EdgeS005G037082Y ^ 2)) = N3.frac (27218944045385063998907787703130419903201) (690670011401458990954349657763480025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G037082E0LogArgument = N3.frac (27218944045385063998907787703130419903201) (690670011401458990954349657763480025000000) := by simp only [q11EdgeS005G037082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (690670011401458990954349657763480025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (690670011401458990954349657763480025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (27218944045385063998907787703130419903201 : Int) * 690670011401458990954349657763480025000000 = (27218944045385063998907787703130419903201 : Int) * 690670011401458990954349657763480025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G037082E0U ^ 2) + (q11EdgeS005G037082Y ^ 2)) = q11EdgeS005G037082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G037082E0AtanArgument_exact : q11EdgeS005G037082E0U / q11EdgeS005G037082Y = q11EdgeS005G037082E0AtanArgument := by
  have hBridge1 : q11EdgeS005G037082E0U = N3.frac (-116836676303473390351) (831065587905948005000) := by simp only [q11EdgeS005G037082E0U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G037082Y = N3.frac (23296467642750000) (166213117581189601) := by simp only [q11EdgeS005G037082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (831065587905948005000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (166213117581189601 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (116482338213750000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (23296467642750000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-116836676303473390351 : Int) * 166213117581189601 * (116482338213750000000 : Int) = (-116836676303473390351 : Int) * 831065587905948005000 * (23296467642750000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G037082E0U / q11EdgeS005G037082Y) = N3.frac (-116836676303473390351) (116482338213750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G037082E0AtanArgument = N3.frac (-116836676303473390351) (116482338213750000000) := by simp only [q11EdgeS005G037082E0AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (116482338213750000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (116482338213750000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-116836676303473390351 : Int) * 116482338213750000000 = (-116836676303473390351 : Int) * 116482338213750000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G037082E0U / q11EdgeS005G037082Y) = q11EdgeS005G037082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G037082E0LogK : Int := -5
def q11EdgeS005G037082E0LogDown : Rat := ((1386597708527 : Rat) / 1099511627776)
def q11EdgeS005G037082E0LogUp : Rat := ((86662356783 : Rat) / 68719476736)
def q11EdgeS005G037082E0LogY : Rat := ((287086080751 : Rat) / 2486109336303)
theorem q11EdgeS005G037082E0LogK_exact : logRed q11EdgeS005G037082E0LogArgument = q11EdgeS005G037082E0LogK := by
  have hBridge1 : q11EdgeS005G037082E0LogArgument = N3.frac (27218944045385063998907787703130419903201) (690670011401458990954349657763480025000000) := by simp only [q11EdgeS005G037082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (690670011401458990954349657763480025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (25285212109926680996704721482786657336801 : Int) * 27218944045385063998907787703130419903201 + (-996476989350189836657603466490763789715 : Int) * 690670011401458990954349657763480025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G037082E0LogArgument.num = (27218944045385063998907787703130419903201 : Int) ∧ q11EdgeS005G037082E0LogArgument.den = (690670011401458990954349657763480025000000 : Nat) := N3.canonical hInt2 (25285212109926680996704721482786657336801) (-996476989350189836657603466490763789715) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 134 ≤ 27218944045385063998907787703130419903201 := by decide +kernel
  have hInt6 : (27218944045385063998907787703130419903201 : Nat) < 2 ^ (134 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 27218944045385063998907787703130419903201 = 134 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 138 ≤ 690670011401458990954349657763480025000000 := by decide +kernel
  have hInt9 : (690670011401458990954349657763480025000000 : Nat) < 2 ^ (138 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 690670011401458990954349657763480025000000 = 138 := N3.log2 hInt8 hInt9
  have hInt11 : (-4 : Int) < 0 := by decide +kernel
  have hInt12 : ((2 : Int) ^ 4) = 16 := by decide +kernel
  have hBridge13 : ((2 : Rat) ^ 4) = 16 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 16) = N3.frac (1) (16) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-4 : Int) = ((1 : Rat) / 16) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 4 = ((1 : Rat) / 16); rw [hBridge13]
  have hBridge16 : pow2z (-4 : Int) = ((1 : Rat) / 16) := hBridge15
  have hBridge17 : pow2z (-4 : Int) = N3.frac (1) (16) := hBridge16.trans hBridge14
  have hInt18 : (690670011401458990954349657763480025000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (16 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (43166875712591186934646853610217501562500 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (27218944045385063998907787703130419903201 : Int) * 16 * (43166875712591186934646853610217501562500 : Int) = (27218944045385063998907787703130419903201 : Int) * 690670011401458990954349657763480025000000 * (1 : Int) := by decide +kernel
  have hBridge23 : (q11EdgeS005G037082E0LogArgument / pow2z (-4 : Int)) = N3.frac (27218944045385063998907787703130419903201) (43166875712591186934646853610217501562500) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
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
  have hInt40 : 0 < (43166875712591186934646853610217501562500 : Int) := by decide +kernel
  have hInt41 : 0 < (3 : Int) := by decide +kernel
  have hInt42 : (27218944045385063998907787703130419903201 : Int) * 3 ≤ (4 : Int) * 43166875712591186934646853610217501562500 := by decide +kernel
  have hBridge43 : (q11EdgeS005G037082E0LogArgument / pow2z (-4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge23, hBridge31] using N3.le hInt40 hInt41 hInt42
  have hInt44 : 0 < (43166875712591186934646853610217501562500 : Int) := by decide +kernel
  have hInt45 : 0 < (3 : Int) := by decide +kernel
  have hInt46 : (27218944045385063998907787703130419903201 : Int) * 3 < (2 : Int) * 43166875712591186934646853610217501562500 := by decide +kernel
  have hBridge47 : (q11EdgeS005G037082E0LogArgument / pow2z (-4 : Int)) < ((2 : Rat) / (3 : Rat)) := by simpa only [hBridge23, hBridge39] using N3.lt hInt44 hInt45 hInt46
  have hInt48 : (134 : Int) - 138 = -4 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G037082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G037082E0LogArgument.den : Int) = -4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 27218944045385063998907787703130419903201 : Int) - (Nat.log2 690670011401458990954349657763480025000000 : Int)) = -4
    rw [hBridge7, hBridge10]
    exact hInt48
  exact root129_logRed_lower q11EdgeS005G037082E0LogArgument (-4) he hBridge43 hBridge47
theorem q11EdgeS005G037082E0LogDown_exact : rdn (q11EdgeS005G037082E0LogArgument / pow2z q11EdgeS005G037082E0LogK) = q11EdgeS005G037082E0LogDown := by
  have hInt1 : (-5 : Int) < 0 := by decide +kernel
  have hInt2 : ((2 : Int) ^ 5) = 32 := by decide +kernel
  have hBridge3 : ((2 : Rat) ^ 5) = 32 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 32) = N3.frac (1) (32) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-5 : Int) = ((1 : Rat) / 32) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 5 = ((1 : Rat) / 32); rw [hBridge3]
  have hBridge6 : pow2z (-5 : Int) = ((1 : Rat) / 32) := hBridge5
  have hBridge7 : pow2z (-5 : Int) = N3.frac (1) (32) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS005G037082E0LogK = pow2z (-5 : Int) := by simp only [q11EdgeS005G037082E0LogK]
  have hBridge9 : pow2z q11EdgeS005G037082E0LogK = N3.frac (1) (32) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS005G037082E0LogArgument = N3.frac (27218944045385063998907787703130419903201) (690670011401458990954349657763480025000000) := by simp only [q11EdgeS005G037082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (690670011401458990954349657763480025000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (21583437856295593467323426805108750781250 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (27218944045385063998907787703130419903201 : Int) * 32 * (21583437856295593467323426805108750781250 : Int) = (27218944045385063998907787703130419903201 : Int) * 690670011401458990954349657763480025000000 * (1 : Int) := by decide +kernel
  have hBridge16 : (q11EdgeS005G037082E0LogArgument / pow2z q11EdgeS005G037082E0LogK) = N3.frac (27218944045385063998907787703130419903201) (21583437856295593467323426805108750781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (21583437856295593467323426805108750781250 : Nat) := by decide +kernel
  have hInt18 : (1386597708527 : Int) * 21583437856295593467323426805108750781250 ≤ (27218944045385063998907787703130419903201 : Int) * 1099511627776 := by decide +kernel
  have hInt19 : (27218944045385063998907787703130419903201 : Int) * 1099511627776 < ((1386597708527 : Int)+1) * 21583437856295593467323426805108750781250 := by decide +kernel
  have hBridge20 : (rdn (q11EdgeS005G037082E0LogArgument / pow2z q11EdgeS005G037082E0LogK)) = N3.frac (1386597708527) 1099511627776 := root129_rdn_cert (1386597708527 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G037082E0LogDown = N3.frac (1386597708527) (1099511627776) := by simp only [q11EdgeS005G037082E0LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1386597708527 : Int) * 1099511627776 = (1386597708527 : Int) * 1099511627776 := by decide +kernel
  have hBridge25 : (rdn (q11EdgeS005G037082E0LogArgument / pow2z q11EdgeS005G037082E0LogK)) = q11EdgeS005G037082E0LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS005G037082E0LogUp_exact : rup (q11EdgeS005G037082E0LogArgument / pow2z q11EdgeS005G037082E0LogK) = q11EdgeS005G037082E0LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) * 1 * (32 : Int) = (1 : Int) * 1 * (32 : Int) := by decide +kernel
  have hBridge8 : ((1 : Rat) / (32 : Rat)) = N3.frac (1) (32) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hInt9 : (-5 : Int) < 0 := by decide +kernel
  have hInt10 : (-(-5 : Int)).toNat = 5 := by decide +kernel
  have hInt11 : (2 : Nat) ^ 5 = 32 := by decide +kernel
  have hBridge12 : (2 : Rat) ^ 5 = 32 := by exact_mod_cast hInt11
  have hBridge13 : pow2z (-5 : Int) = ((1 : Rat) / (32 : Rat)) := by rw [root129_pow2z_neg _ hInt9, hInt10, hBridge12]
  have hBridge14 : pow2z (-5 : Int) = N3.frac (1) (32) := hBridge13.trans hBridge8
  have hBridge15 : pow2z q11EdgeS005G037082E0LogK = pow2z (-5 : Int) := by simp only [q11EdgeS005G037082E0LogK]
  have hBridge16 : pow2z q11EdgeS005G037082E0LogK = N3.frac (1) (32) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS005G037082E0LogArgument = N3.frac (27218944045385063998907787703130419903201) (690670011401458990954349657763480025000000) := by simp only [q11EdgeS005G037082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt18 : (690670011401458990954349657763480025000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (21583437856295593467323426805108750781250 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (27218944045385063998907787703130419903201 : Int) * 32 * (21583437856295593467323426805108750781250 : Int) = (27218944045385063998907787703130419903201 : Int) * 690670011401458990954349657763480025000000 * (1 : Int) := by decide +kernel
  have hBridge23 : (q11EdgeS005G037082E0LogArgument / pow2z q11EdgeS005G037082E0LogK) = N3.frac (27218944045385063998907787703130419903201) (21583437856295593467323426805108750781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (21583437856295593467323426805108750781250 : Nat) := by decide +kernel
  have hInt25 : ((1386597708528 : Int)-1) * 21583437856295593467323426805108750781250 < (27218944045385063998907787703130419903201 : Int) * 1099511627776 := by decide +kernel
  have hInt26 : (27218944045385063998907787703130419903201 : Int) * 1099511627776 ≤ (1386597708528 : Int) * 21583437856295593467323426805108750781250 := by decide +kernel
  have hBridge27 : (rup (q11EdgeS005G037082E0LogArgument / pow2z q11EdgeS005G037082E0LogK)) = N3.frac (1386597708528) 1099511627776 := root129_rup_cert (1386597708528 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS005G037082E0LogUp = N3.frac (86662356783) (68719476736) := by simp only [q11EdgeS005G037082E0LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt29 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1386597708528 : Int) * 68719476736 = (86662356783 : Int) * 1099511627776 := by decide +kernel
  have hBridge32 : (rup (q11EdgeS005G037082E0LogArgument / pow2z q11EdgeS005G037082E0LogK)) = q11EdgeS005G037082E0LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS005G037082E0LogY_exact : logCoordinate q11EdgeS005G037082E0LogDown = q11EdgeS005G037082E0LogY := by
  have hBridge1 : q11EdgeS005G037082E0LogDown = N3.frac (1386597708527) (1099511627776) := by simp only [q11EdgeS005G037082E0LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1386597708527 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (287086080751 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G037082E0LogDown - (1 : Rat)) = N3.frac (287086080751) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((1386597708527 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2486109336303 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G037082E0LogDown + (1 : Rat)) = N3.frac (2486109336303) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2486109336303 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2486109336303 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (287086080751 : Int) * 1099511627776 * (2486109336303 : Int) = (287086080751 : Int) * 1099511627776 * (2486109336303 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G037082E0LogDown - (1 : Rat)) / (q11EdgeS005G037082E0LogDown + (1 : Rat))) = N3.frac (287086080751) (2486109336303) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G037082E0LogDown = ((q11EdgeS005G037082E0LogDown - (1 : Rat)) / (q11EdgeS005G037082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G037082E0LogDown = N3.frac (287086080751) (2486109336303) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G037082E0LogY = N3.frac (287086080751) (2486109336303) := by simp only [q11EdgeS005G037082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2486109336303 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2486109336303 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (287086080751 : Int) * 2486109336303 = (287086080751 : Int) * 2486109336303 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G037082E0LogDown = q11EdgeS005G037082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G037082E0LogH0 : Rat := ((1162742011977355914453969838182597447608388774707771751811461126739783840257060242938995487457961796431534406148811888206215556 : Rat) / 1157555225675545099919719564966801623220235186844581146193191949132368094779621051270541923406562173125033351940516816264882955)
def q11EdgeS005G037082E0LogH1 : Rat := ((62932369277623820688809318007168786255500002479066384009857136967754354048862281769386088272022208601 : Rat) / 187284256348954335106149019546851295913061366866581251038185999799975718477840836683615805733764557995)
def q11EdgeS005G037082E0LogH2 : Rat := ((6118581764514117860057023151056271358834459065349382809857115561724093691936 : Rat) / 30301269346100500864071457074707928603151458332072898886492021855889828436555)
def q11EdgeS005G037082E0LogH3 : Rat := ((141540924658807551509544143143926919534671855900925 : Rat) / 980506254913568745432137981911359020373190054565679)
def q11EdgeS005G037082E0LogH4 : Rat := ((2545551915275225997233404 : Rat) / 22662711984194124896928633)
def q11EdgeS005G037082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G037082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G037082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G037082E0LogP1 : Rat := ((82418417760969692724001 : Rat) / 6180739632052943153707809)
def q11EdgeS005G037082E0LogP2 : Rat := ((6792795586221724497652033897294500479561448001 : Rat) / 38201542399229951120732648645897104689864547580481)
def q11EdgeS005G037082E0LogP3 : Rat := ((559851464390093114090696782552591028353521255371077439097953606172001 : Rat) / 236113787112471435304452912270451391712868506483684926388249520954985676129)
def q11EdgeS005G037082E0LogP4 : Rat := ((46142071876193341773966768195787967184514068156537744049027131108571702645771408815826896001 : Rat) / 1459357841680163650177784567897542565556322339220113644453397401038771832294863662469733551172191361)
def q11EdgeS005G037082E0LogP5 : Rat := ((3802956556248793472225928447924871172873475637916410709574891270784426951632310330465572670653073946264490223620001 : Rat) / 9019910849419831947426386220520532128988845611775956983323573629602868271010034165744482520051133816558701443692338828038049)
def q11EdgeS005G037082E0LogP6 : Rat := ((313433662179731698192163882645292865113636881152397914191333096222996549010915414209053359345238074192954546410346358132977472400796344001 : Rat) / 55749720464593482050769573918153829552156727435139832745760273528271583087095140149197486188418856216326113040993269248806524547917057771563280424641)
theorem q11EdgeS005G037082E0LogH6_exact : hsum (q11EdgeS005G037082E0LogY ^ 2) 6 0 = q11EdgeS005G037082E0LogH6 := by
  have hBridge1 : q11EdgeS005G037082E0LogY = N3.frac (287086080751) (2486109336303) := by simp only [q11EdgeS005G037082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2486109336303 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2486109336303 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6180739632052943153707809 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (287086080751 : Int) * (287086080751 : Int) * (6180739632052943153707809 : Int) = (82418417760969692724001 : Int) * 2486109336303 * 2486109336303 := by decide +kernel
  have hBridge6 : (q11EdgeS005G037082E0LogY * q11EdgeS005G037082E0LogY) = N3.frac (82418417760969692724001) (6180739632052943153707809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082E0LogY ^ 2) = (q11EdgeS005G037082E0LogY * q11EdgeS005G037082E0LogY) := pow_two q11EdgeS005G037082E0LogY
  have hBridge8 : (q11EdgeS005G037082E0LogY ^ 2) = N3.frac (82418417760969692724001) (6180739632052943153707809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G037082E0LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G037082E0LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G037082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G037082E0LogH5_exact : hsum (q11EdgeS005G037082E0LogY ^ 2) 5 1 = q11EdgeS005G037082E0LogH5 := by
  have hBridge1 : q11EdgeS005G037082E0LogY = N3.frac (287086080751) (2486109336303) := by simp only [q11EdgeS005G037082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2486109336303 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2486109336303 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6180739632052943153707809 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (287086080751 : Int) * (287086080751 : Int) * (6180739632052943153707809 : Int) = (82418417760969692724001 : Int) * 2486109336303 * 2486109336303 := by decide +kernel
  have hBridge6 : (q11EdgeS005G037082E0LogY * q11EdgeS005G037082E0LogY) = N3.frac (82418417760969692724001) (6180739632052943153707809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082E0LogY ^ 2) = (q11EdgeS005G037082E0LogY * q11EdgeS005G037082E0LogY) := pow_two q11EdgeS005G037082E0LogY
  have hBridge8 : (q11EdgeS005G037082E0LogY ^ 2) = N3.frac (82418417760969692724001) (6180739632052943153707809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G037082E0LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G037082E0LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G037082E0LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G037082E0LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6180739632052943153707809 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (82418417760969692724001 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 6180739632052943153707809 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G037082E0LogY ^ 2) * q11EdgeS005G037082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G037082E0LogY ^ 2) * q11EdgeS005G037082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G037082E0LogY ^ 2) * q11EdgeS005G037082E0LogH6)) = q11EdgeS005G037082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G037082E0LogY ^ 2) 5 0 q11EdgeS005G037082E0LogH6 q11EdgeS005G037082E0LogH5 q11EdgeS005G037082E0LogH6_exact hBridge32
theorem q11EdgeS005G037082E0LogH4_exact : hsum (q11EdgeS005G037082E0LogY ^ 2) 4 2 = q11EdgeS005G037082E0LogH4 := by
  have hBridge1 : q11EdgeS005G037082E0LogY = N3.frac (287086080751) (2486109336303) := by simp only [q11EdgeS005G037082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2486109336303 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2486109336303 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6180739632052943153707809 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (287086080751 : Int) * (287086080751 : Int) * (6180739632052943153707809 : Int) = (82418417760969692724001 : Int) * 2486109336303 * 2486109336303 := by decide +kernel
  have hBridge6 : (q11EdgeS005G037082E0LogY * q11EdgeS005G037082E0LogY) = N3.frac (82418417760969692724001) (6180739632052943153707809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082E0LogY ^ 2) = (q11EdgeS005G037082E0LogY * q11EdgeS005G037082E0LogY) := pow_two q11EdgeS005G037082E0LogY
  have hBridge8 : (q11EdgeS005G037082E0LogY ^ 2) = N3.frac (82418417760969692724001) (6180739632052943153707809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G037082E0LogH4 = N3.frac (2545551915275225997233404) (22662711984194124896928633) := by simp only [q11EdgeS005G037082E0LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G037082E0LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G037082E0LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6180739632052943153707809 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (67988135952582374690785899 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (82418417760969692724001 : Int) * (1 : Int) * (67988135952582374690785899 : Int) = (82418417760969692724001 : Int) * 6180739632052943153707809 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G037082E0LogY ^ 2) * q11EdgeS005G037082E0LogH5) = N3.frac (82418417760969692724001) (67988135952582374690785899) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (67988135952582374690785899 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (22662711984194124896928633 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 67988135952582374690785899 + (82418417760969692724001 : Int) * 9) * (22662711984194124896928633 : Int) = (2545551915275225997233404 : Int) * 9 * 67988135952582374690785899 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G037082E0LogY ^ 2) * q11EdgeS005G037082E0LogH5)) = N3.frac (2545551915275225997233404) (22662711984194124896928633) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (22662711984194124896928633 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (22662711984194124896928633 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2545551915275225997233404 : Int) * 22662711984194124896928633 = (2545551915275225997233404 : Int) * 22662711984194124896928633 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G037082E0LogY ^ 2) * q11EdgeS005G037082E0LogH5)) = q11EdgeS005G037082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G037082E0LogY ^ 2) 4 1 q11EdgeS005G037082E0LogH5 q11EdgeS005G037082E0LogH4 q11EdgeS005G037082E0LogH5_exact hBridge32
theorem q11EdgeS005G037082E0LogH3_exact : hsum (q11EdgeS005G037082E0LogY ^ 2) 3 3 = q11EdgeS005G037082E0LogH3 := by
  have hBridge1 : q11EdgeS005G037082E0LogY = N3.frac (287086080751) (2486109336303) := by simp only [q11EdgeS005G037082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2486109336303 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2486109336303 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6180739632052943153707809 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (287086080751 : Int) * (287086080751 : Int) * (6180739632052943153707809 : Int) = (82418417760969692724001 : Int) * 2486109336303 * 2486109336303 := by decide +kernel
  have hBridge6 : (q11EdgeS005G037082E0LogY * q11EdgeS005G037082E0LogY) = N3.frac (82418417760969692724001) (6180739632052943153707809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082E0LogY ^ 2) = (q11EdgeS005G037082E0LogY * q11EdgeS005G037082E0LogY) := pow_two q11EdgeS005G037082E0LogY
  have hBridge8 : (q11EdgeS005G037082E0LogY ^ 2) = N3.frac (82418417760969692724001) (6180739632052943153707809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G037082E0LogH3 = N3.frac (141540924658807551509544143143926919534671855900925) (980506254913568745432137981911359020373190054565679) := by simp only [q11EdgeS005G037082E0LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G037082E0LogH4 = N3.frac (2545551915275225997233404) (22662711984194124896928633) := by simp only [q11EdgeS005G037082E0LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6180739632052943153707809 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (22662711984194124896928633 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (140072322130509820776019711701622717196170007795097 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (82418417760969692724001 : Int) * (2545551915275225997233404 : Int) * (140072322130509820776019711701622717196170007795097 : Int) = (209800361185390104789204491757743191214549729404 : Int) * 6180739632052943153707809 * 22662711984194124896928633 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G037082E0LogY ^ 2) * q11EdgeS005G037082E0LogH4) = N3.frac (209800361185390104789204491757743191214549729404) (140072322130509820776019711701622717196170007795097) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (140072322130509820776019711701622717196170007795097 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (980506254913568745432137981911359020373190054565679 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 140072322130509820776019711701622717196170007795097 + (209800361185390104789204491757743191214549729404 : Int) * 7) * (980506254913568745432137981911359020373190054565679 : Int) = (141540924658807551509544143143926919534671855900925 : Int) * 7 * 140072322130509820776019711701622717196170007795097 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G037082E0LogY ^ 2) * q11EdgeS005G037082E0LogH4)) = N3.frac (141540924658807551509544143143926919534671855900925) (980506254913568745432137981911359020373190054565679) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (980506254913568745432137981911359020373190054565679 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (980506254913568745432137981911359020373190054565679 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (141540924658807551509544143143926919534671855900925 : Int) * 980506254913568745432137981911359020373190054565679 = (141540924658807551509544143143926919534671855900925 : Int) * 980506254913568745432137981911359020373190054565679 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G037082E0LogY ^ 2) * q11EdgeS005G037082E0LogH4)) = q11EdgeS005G037082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G037082E0LogY ^ 2) 3 2 q11EdgeS005G037082E0LogH4 q11EdgeS005G037082E0LogH3 q11EdgeS005G037082E0LogH4_exact hBridge32
theorem q11EdgeS005G037082E0LogH2_exact : hsum (q11EdgeS005G037082E0LogY ^ 2) 2 4 = q11EdgeS005G037082E0LogH2 := by
  have hBridge1 : q11EdgeS005G037082E0LogY = N3.frac (287086080751) (2486109336303) := by simp only [q11EdgeS005G037082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2486109336303 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2486109336303 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6180739632052943153707809 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (287086080751 : Int) * (287086080751 : Int) * (6180739632052943153707809 : Int) = (82418417760969692724001 : Int) * 2486109336303 * 2486109336303 := by decide +kernel
  have hBridge6 : (q11EdgeS005G037082E0LogY * q11EdgeS005G037082E0LogY) = N3.frac (82418417760969692724001) (6180739632052943153707809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082E0LogY ^ 2) = (q11EdgeS005G037082E0LogY * q11EdgeS005G037082E0LogY) := pow_two q11EdgeS005G037082E0LogY
  have hBridge8 : (q11EdgeS005G037082E0LogY ^ 2) = N3.frac (82418417760969692724001) (6180739632052943153707809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G037082E0LogH2 = N3.frac (6118581764514117860057023151056271358834459065349382809857115561724093691936) (30301269346100500864071457074707928603151458332072898886492021855889828436555) := by simp only [q11EdgeS005G037082E0LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G037082E0LogH3 = N3.frac (141540924658807551509544143143926919534671855900925) (980506254913568745432137981911359020373190054565679) := by simp only [q11EdgeS005G037082E0LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6180739632052943153707809 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (980506254913568745432137981911359020373190054565679 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (6060253869220100172814291414941585720630291666414579777298404371177965687311 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (82418417760969692724001 : Int) * (141540924658807551509544143143926919534671855900925 : Int) * (6060253869220100172814291414941585720630291666414579777298404371177965687311 : Int) = (11665579058803537448546347222937127640833479786960606511742238109225600925 : Int) * 6180739632052943153707809 * 980506254913568745432137981911359020373190054565679 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G037082E0LogY ^ 2) * q11EdgeS005G037082E0LogH3) = N3.frac (11665579058803537448546347222937127640833479786960606511742238109225600925) (6060253869220100172814291414941585720630291666414579777298404371177965687311) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (6060253869220100172814291414941585720630291666414579777298404371177965687311 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (30301269346100500864071457074707928603151458332072898886492021855889828436555 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 6060253869220100172814291414941585720630291666414579777298404371177965687311 + (11665579058803537448546347222937127640833479786960606511742238109225600925 : Int) * 5) * (30301269346100500864071457074707928603151458332072898886492021855889828436555 : Int) = (6118581764514117860057023151056271358834459065349382809857115561724093691936 : Int) * 5 * 6060253869220100172814291414941585720630291666414579777298404371177965687311 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G037082E0LogY ^ 2) * q11EdgeS005G037082E0LogH3)) = N3.frac (6118581764514117860057023151056271358834459065349382809857115561724093691936) (30301269346100500864071457074707928603151458332072898886492021855889828436555) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (30301269346100500864071457074707928603151458332072898886492021855889828436555 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (30301269346100500864071457074707928603151458332072898886492021855889828436555 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (6118581764514117860057023151056271358834459065349382809857115561724093691936 : Int) * 30301269346100500864071457074707928603151458332072898886492021855889828436555 = (6118581764514117860057023151056271358834459065349382809857115561724093691936 : Int) * 30301269346100500864071457074707928603151458332072898886492021855889828436555 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G037082E0LogY ^ 2) * q11EdgeS005G037082E0LogH3)) = q11EdgeS005G037082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G037082E0LogY ^ 2) 2 3 q11EdgeS005G037082E0LogH3 q11EdgeS005G037082E0LogH2 q11EdgeS005G037082E0LogH3_exact hBridge32
theorem q11EdgeS005G037082E0LogH1_exact : hsum (q11EdgeS005G037082E0LogY ^ 2) 1 5 = q11EdgeS005G037082E0LogH1 := by
  have hBridge1 : q11EdgeS005G037082E0LogY = N3.frac (287086080751) (2486109336303) := by simp only [q11EdgeS005G037082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2486109336303 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2486109336303 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6180739632052943153707809 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (287086080751 : Int) * (287086080751 : Int) * (6180739632052943153707809 : Int) = (82418417760969692724001 : Int) * 2486109336303 * 2486109336303 := by decide +kernel
  have hBridge6 : (q11EdgeS005G037082E0LogY * q11EdgeS005G037082E0LogY) = N3.frac (82418417760969692724001) (6180739632052943153707809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082E0LogY ^ 2) = (q11EdgeS005G037082E0LogY * q11EdgeS005G037082E0LogY) := pow_two q11EdgeS005G037082E0LogY
  have hBridge8 : (q11EdgeS005G037082E0LogY ^ 2) = N3.frac (82418417760969692724001) (6180739632052943153707809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G037082E0LogH1 = N3.frac (62932369277623820688809318007168786255500002479066384009857136967754354048862281769386088272022208601) (187284256348954335106149019546851295913061366866581251038185999799975718477840836683615805733764557995) := by simp only [q11EdgeS005G037082E0LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G037082E0LogH2 = N3.frac (6118581764514117860057023151056271358834459065349382809857115561724093691936) (30301269346100500864071457074707928603151458332072898886492021855889828436555) := by simp only [q11EdgeS005G037082E0LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6180739632052943153707809 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (30301269346100500864071457074707928603151458332072898886492021855889828436555 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (187284256348954335106149019546851295913061366866581251038185999799975718477840836683615805733764557995 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (82418417760969692724001 : Int) * (6118581764514117860057023151056271358834459065349382809857115561724093691936 : Int) * (187284256348954335106149019546851295913061366866581251038185999799975718477840836683615805733764557995 : Int) = (504283827972375653426311491551687617812880190205966997128470367762447889582002874847486360767355936 : Int) * 6180739632052943153707809 * 30301269346100500864071457074707928603151458332072898886492021855889828436555 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G037082E0LogY ^ 2) * q11EdgeS005G037082E0LogH2) = N3.frac (504283827972375653426311491551687617812880190205966997128470367762447889582002874847486360767355936) (187284256348954335106149019546851295913061366866581251038185999799975718477840836683615805733764557995) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (187284256348954335106149019546851295913061366866581251038185999799975718477840836683615805733764557995 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (187284256348954335106149019546851295913061366866581251038185999799975718477840836683615805733764557995 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 187284256348954335106149019546851295913061366866581251038185999799975718477840836683615805733764557995 + (504283827972375653426311491551687617812880190205966997128470367762447889582002874847486360767355936 : Int) * 3) * (187284256348954335106149019546851295913061366866581251038185999799975718477840836683615805733764557995 : Int) = (62932369277623820688809318007168786255500002479066384009857136967754354048862281769386088272022208601 : Int) * 3 * 187284256348954335106149019546851295913061366866581251038185999799975718477840836683615805733764557995 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G037082E0LogY ^ 2) * q11EdgeS005G037082E0LogH2)) = N3.frac (62932369277623820688809318007168786255500002479066384009857136967754354048862281769386088272022208601) (187284256348954335106149019546851295913061366866581251038185999799975718477840836683615805733764557995) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (187284256348954335106149019546851295913061366866581251038185999799975718477840836683615805733764557995 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (187284256348954335106149019546851295913061366866581251038185999799975718477840836683615805733764557995 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (62932369277623820688809318007168786255500002479066384009857136967754354048862281769386088272022208601 : Int) * 187284256348954335106149019546851295913061366866581251038185999799975718477840836683615805733764557995 = (62932369277623820688809318007168786255500002479066384009857136967754354048862281769386088272022208601 : Int) * 187284256348954335106149019546851295913061366866581251038185999799975718477840836683615805733764557995 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G037082E0LogY ^ 2) * q11EdgeS005G037082E0LogH2)) = q11EdgeS005G037082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G037082E0LogY ^ 2) 1 4 q11EdgeS005G037082E0LogH2 q11EdgeS005G037082E0LogH1 q11EdgeS005G037082E0LogH2_exact hBridge32
theorem q11EdgeS005G037082E0LogH0_exact : hsum (q11EdgeS005G037082E0LogY ^ 2) 0 6 = q11EdgeS005G037082E0LogH0 := by
  have hBridge1 : q11EdgeS005G037082E0LogY = N3.frac (287086080751) (2486109336303) := by simp only [q11EdgeS005G037082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2486109336303 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2486109336303 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6180739632052943153707809 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (287086080751 : Int) * (287086080751 : Int) * (6180739632052943153707809 : Int) = (82418417760969692724001 : Int) * 2486109336303 * 2486109336303 := by decide +kernel
  have hBridge6 : (q11EdgeS005G037082E0LogY * q11EdgeS005G037082E0LogY) = N3.frac (82418417760969692724001) (6180739632052943153707809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082E0LogY ^ 2) = (q11EdgeS005G037082E0LogY * q11EdgeS005G037082E0LogY) := pow_two q11EdgeS005G037082E0LogY
  have hBridge8 : (q11EdgeS005G037082E0LogY ^ 2) = N3.frac (82418417760969692724001) (6180739632052943153707809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G037082E0LogH0 = N3.frac (1162742011977355914453969838182597447608388774707771751811461126739783840257060242938995487457961796431534406148811888206215556) (1157555225675545099919719564966801623220235186844581146193191949132368094779621051270541923406562173125033351940516816264882955) := by simp only [q11EdgeS005G037082E0LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G037082E0LogH1 = N3.frac (62932369277623820688809318007168786255500002479066384009857136967754354048862281769386088272022208601) (187284256348954335106149019546851295913061366866581251038185999799975718477840836683615805733764557995) := by simp only [q11EdgeS005G037082E0LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6180739632052943153707809 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (187284256348954335106149019546851295913061366866581251038185999799975718477840836683615805733764557995 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1157555225675545099919719564966801623220235186844581146193191949132368094779621051270541923406562173125033351940516816264882955 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (82418417760969692724001 : Int) * (62932369277623820688809318007168786255500002479066384009857136967754354048862281769386088272022208601 : Int) * (1157555225675545099919719564966801623220235186844581146193191949132368094779621051270541923406562173125033351940516816264882955 : Int) = (5186786301810814534250273215795824388153587863190605618269177607415745477439191668453564051399623306501054208295071941332601 : Int) * 6180739632052943153707809 * 187284256348954335106149019546851295913061366866581251038185999799975718477840836683615805733764557995 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G037082E0LogY ^ 2) * q11EdgeS005G037082E0LogH1) = N3.frac (5186786301810814534250273215795824388153587863190605618269177607415745477439191668453564051399623306501054208295071941332601) (1157555225675545099919719564966801623220235186844581146193191949132368094779621051270541923406562173125033351940516816264882955) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1157555225675545099919719564966801623220235186844581146193191949132368094779621051270541923406562173125033351940516816264882955 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1157555225675545099919719564966801623220235186844581146193191949132368094779621051270541923406562173125033351940516816264882955 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1157555225675545099919719564966801623220235186844581146193191949132368094779621051270541923406562173125033351940516816264882955 + (5186786301810814534250273215795824388153587863190605618269177607415745477439191668453564051399623306501054208295071941332601 : Int) * 1) * (1157555225675545099919719564966801623220235186844581146193191949132368094779621051270541923406562173125033351940516816264882955 : Int) = (1162742011977355914453969838182597447608388774707771751811461126739783840257060242938995487457961796431534406148811888206215556 : Int) * 1 * 1157555225675545099919719564966801623220235186844581146193191949132368094779621051270541923406562173125033351940516816264882955 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G037082E0LogY ^ 2) * q11EdgeS005G037082E0LogH1)) = N3.frac (1162742011977355914453969838182597447608388774707771751811461126739783840257060242938995487457961796431534406148811888206215556) (1157555225675545099919719564966801623220235186844581146193191949132368094779621051270541923406562173125033351940516816264882955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1157555225675545099919719564966801623220235186844581146193191949132368094779621051270541923406562173125033351940516816264882955 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1157555225675545099919719564966801623220235186844581146193191949132368094779621051270541923406562173125033351940516816264882955 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1162742011977355914453969838182597447608388774707771751811461126739783840257060242938995487457961796431534406148811888206215556 : Int) * 1157555225675545099919719564966801623220235186844581146193191949132368094779621051270541923406562173125033351940516816264882955 = (1162742011977355914453969838182597447608388774707771751811461126739783840257060242938995487457961796431534406148811888206215556 : Int) * 1157555225675545099919719564966801623220235186844581146193191949132368094779621051270541923406562173125033351940516816264882955 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G037082E0LogY ^ 2) * q11EdgeS005G037082E0LogH1)) = q11EdgeS005G037082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G037082E0LogY ^ 2) 0 5 q11EdgeS005G037082E0LogH1 q11EdgeS005G037082E0LogH0 q11EdgeS005G037082E0LogH1_exact hBridge32
theorem q11EdgeS005G037082E0LogP0_exact : (q11EdgeS005G037082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G037082E0LogP0 := by
  have hBridge1 : q11EdgeS005G037082E0LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G037082E0LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G037082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G037082E0LogP1_exact : (q11EdgeS005G037082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G037082E0LogP1 := by
  have hBridge1 : q11EdgeS005G037082E0LogP1 = N3.frac (82418417760969692724001) (6180739632052943153707809) := by simp only [q11EdgeS005G037082E0LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G037082E0LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G037082E0LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G037082E0LogY = N3.frac (287086080751) (2486109336303) := by simp only [q11EdgeS005G037082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2486109336303 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2486109336303 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6180739632052943153707809 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (287086080751 : Int) * (287086080751 : Int) * (6180739632052943153707809 : Int) = (82418417760969692724001 : Int) * 2486109336303 * 2486109336303 := by decide +kernel
  have hBridge8 : (q11EdgeS005G037082E0LogY * q11EdgeS005G037082E0LogY) = N3.frac (82418417760969692724001) (6180739632052943153707809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G037082E0LogY ^ 2) = (q11EdgeS005G037082E0LogY * q11EdgeS005G037082E0LogY) := pow_two q11EdgeS005G037082E0LogY
  have hBridge10 : (q11EdgeS005G037082E0LogY ^ 2) = N3.frac (82418417760969692724001) (6180739632052943153707809) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6180739632052943153707809 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (6180739632052943153707809 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (82418417760969692724001 : Int) * (6180739632052943153707809 : Int) = (82418417760969692724001 : Int) * 1 * 6180739632052943153707809 := by decide +kernel
  have hBridge15 : (q11EdgeS005G037082E0LogP0 * (q11EdgeS005G037082E0LogY ^ 2)) = N3.frac (82418417760969692724001) (6180739632052943153707809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6180739632052943153707809 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (6180739632052943153707809 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (82418417760969692724001 : Int) * 6180739632052943153707809 = (82418417760969692724001 : Int) * 6180739632052943153707809 := by decide +kernel
  have hBridge19 : (q11EdgeS005G037082E0LogP0 * (q11EdgeS005G037082E0LogY ^ 2)) = q11EdgeS005G037082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G037082E0LogY ^ 2) 0 q11EdgeS005G037082E0LogP0 q11EdgeS005G037082E0LogP1 q11EdgeS005G037082E0LogP0_exact hBridge19
theorem q11EdgeS005G037082E0LogP2_exact : (q11EdgeS005G037082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G037082E0LogP2 := by
  have hBridge1 : q11EdgeS005G037082E0LogP2 = N3.frac (6792795586221724497652033897294500479561448001) (38201542399229951120732648645897104689864547580481) := by simp only [q11EdgeS005G037082E0LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G037082E0LogP1 = N3.frac (82418417760969692724001) (6180739632052943153707809) := by simp only [q11EdgeS005G037082E0LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G037082E0LogY = N3.frac (287086080751) (2486109336303) := by simp only [q11EdgeS005G037082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2486109336303 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2486109336303 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6180739632052943153707809 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (287086080751 : Int) * (287086080751 : Int) * (6180739632052943153707809 : Int) = (82418417760969692724001 : Int) * 2486109336303 * 2486109336303 := by decide +kernel
  have hBridge8 : (q11EdgeS005G037082E0LogY * q11EdgeS005G037082E0LogY) = N3.frac (82418417760969692724001) (6180739632052943153707809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G037082E0LogY ^ 2) = (q11EdgeS005G037082E0LogY * q11EdgeS005G037082E0LogY) := pow_two q11EdgeS005G037082E0LogY
  have hBridge10 : (q11EdgeS005G037082E0LogY ^ 2) = N3.frac (82418417760969692724001) (6180739632052943153707809) := hBridge9.trans hBridge8
  have hInt11 : (6180739632052943153707809 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6180739632052943153707809 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (38201542399229951120732648645897104689864547580481 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (82418417760969692724001 : Int) * (82418417760969692724001 : Int) * (38201542399229951120732648645897104689864547580481 : Int) = (6792795586221724497652033897294500479561448001 : Int) * 6180739632052943153707809 * 6180739632052943153707809 := by decide +kernel
  have hBridge15 : (q11EdgeS005G037082E0LogP1 * (q11EdgeS005G037082E0LogY ^ 2)) = N3.frac (6792795586221724497652033897294500479561448001) (38201542399229951120732648645897104689864547580481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (38201542399229951120732648645897104689864547580481 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (38201542399229951120732648645897104689864547580481 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (6792795586221724497652033897294500479561448001 : Int) * 38201542399229951120732648645897104689864547580481 = (6792795586221724497652033897294500479561448001 : Int) * 38201542399229951120732648645897104689864547580481 := by decide +kernel
  have hBridge19 : (q11EdgeS005G037082E0LogP1 * (q11EdgeS005G037082E0LogY ^ 2)) = q11EdgeS005G037082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G037082E0LogY ^ 2) 1 q11EdgeS005G037082E0LogP1 q11EdgeS005G037082E0LogP2 q11EdgeS005G037082E0LogP1_exact hBridge19
theorem q11EdgeS005G037082E0LogP3_exact : (q11EdgeS005G037082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G037082E0LogP3 := by
  have hBridge1 : q11EdgeS005G037082E0LogP3 = N3.frac (559851464390093114090696782552591028353521255371077439097953606172001) (236113787112471435304452912270451391712868506483684926388249520954985676129) := by simp only [q11EdgeS005G037082E0LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G037082E0LogP2 = N3.frac (6792795586221724497652033897294500479561448001) (38201542399229951120732648645897104689864547580481) := by simp only [q11EdgeS005G037082E0LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G037082E0LogY = N3.frac (287086080751) (2486109336303) := by simp only [q11EdgeS005G037082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2486109336303 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2486109336303 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6180739632052943153707809 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (287086080751 : Int) * (287086080751 : Int) * (6180739632052943153707809 : Int) = (82418417760969692724001 : Int) * 2486109336303 * 2486109336303 := by decide +kernel
  have hBridge8 : (q11EdgeS005G037082E0LogY * q11EdgeS005G037082E0LogY) = N3.frac (82418417760969692724001) (6180739632052943153707809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G037082E0LogY ^ 2) = (q11EdgeS005G037082E0LogY * q11EdgeS005G037082E0LogY) := pow_two q11EdgeS005G037082E0LogY
  have hBridge10 : (q11EdgeS005G037082E0LogY ^ 2) = N3.frac (82418417760969692724001) (6180739632052943153707809) := hBridge9.trans hBridge8
  have hInt11 : (38201542399229951120732648645897104689864547580481 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6180739632052943153707809 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (236113787112471435304452912270451391712868506483684926388249520954985676129 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (6792795586221724497652033897294500479561448001 : Int) * (82418417760969692724001 : Int) * (236113787112471435304452912270451391712868506483684926388249520954985676129 : Int) = (559851464390093114090696782552591028353521255371077439097953606172001 : Int) * 38201542399229951120732648645897104689864547580481 * 6180739632052943153707809 := by decide +kernel
  have hBridge15 : (q11EdgeS005G037082E0LogP2 * (q11EdgeS005G037082E0LogY ^ 2)) = N3.frac (559851464390093114090696782552591028353521255371077439097953606172001) (236113787112471435304452912270451391712868506483684926388249520954985676129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (236113787112471435304452912270451391712868506483684926388249520954985676129 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (236113787112471435304452912270451391712868506483684926388249520954985676129 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (559851464390093114090696782552591028353521255371077439097953606172001 : Int) * 236113787112471435304452912270451391712868506483684926388249520954985676129 = (559851464390093114090696782552591028353521255371077439097953606172001 : Int) * 236113787112471435304452912270451391712868506483684926388249520954985676129 := by decide +kernel
  have hBridge19 : (q11EdgeS005G037082E0LogP2 * (q11EdgeS005G037082E0LogY ^ 2)) = q11EdgeS005G037082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G037082E0LogY ^ 2) 2 q11EdgeS005G037082E0LogP2 q11EdgeS005G037082E0LogP3 q11EdgeS005G037082E0LogP2_exact hBridge19
theorem q11EdgeS005G037082E0LogP4_exact : (q11EdgeS005G037082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G037082E0LogP4 := by
  have hBridge1 : q11EdgeS005G037082E0LogP4 = N3.frac (46142071876193341773966768195787967184514068156537744049027131108571702645771408815826896001) (1459357841680163650177784567897542565556322339220113644453397401038771832294863662469733551172191361) := by simp only [q11EdgeS005G037082E0LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G037082E0LogP3 = N3.frac (559851464390093114090696782552591028353521255371077439097953606172001) (236113787112471435304452912270451391712868506483684926388249520954985676129) := by simp only [q11EdgeS005G037082E0LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G037082E0LogY = N3.frac (287086080751) (2486109336303) := by simp only [q11EdgeS005G037082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2486109336303 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2486109336303 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6180739632052943153707809 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (287086080751 : Int) * (287086080751 : Int) * (6180739632052943153707809 : Int) = (82418417760969692724001 : Int) * 2486109336303 * 2486109336303 := by decide +kernel
  have hBridge8 : (q11EdgeS005G037082E0LogY * q11EdgeS005G037082E0LogY) = N3.frac (82418417760969692724001) (6180739632052943153707809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G037082E0LogY ^ 2) = (q11EdgeS005G037082E0LogY * q11EdgeS005G037082E0LogY) := pow_two q11EdgeS005G037082E0LogY
  have hBridge10 : (q11EdgeS005G037082E0LogY ^ 2) = N3.frac (82418417760969692724001) (6180739632052943153707809) := hBridge9.trans hBridge8
  have hInt11 : (236113787112471435304452912270451391712868506483684926388249520954985676129 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6180739632052943153707809 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1459357841680163650177784567897542565556322339220113644453397401038771832294863662469733551172191361 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (559851464390093114090696782552591028353521255371077439097953606172001 : Int) * (82418417760969692724001 : Int) * (1459357841680163650177784567897542565556322339220113644453397401038771832294863662469733551172191361 : Int) = (46142071876193341773966768195787967184514068156537744049027131108571702645771408815826896001 : Int) * 236113787112471435304452912270451391712868506483684926388249520954985676129 * 6180739632052943153707809 := by decide +kernel
  have hBridge15 : (q11EdgeS005G037082E0LogP3 * (q11EdgeS005G037082E0LogY ^ 2)) = N3.frac (46142071876193341773966768195787967184514068156537744049027131108571702645771408815826896001) (1459357841680163650177784567897542565556322339220113644453397401038771832294863662469733551172191361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1459357841680163650177784567897542565556322339220113644453397401038771832294863662469733551172191361 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1459357841680163650177784567897542565556322339220113644453397401038771832294863662469733551172191361 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (46142071876193341773966768195787967184514068156537744049027131108571702645771408815826896001 : Int) * 1459357841680163650177784567897542565556322339220113644453397401038771832294863662469733551172191361 = (46142071876193341773966768195787967184514068156537744049027131108571702645771408815826896001 : Int) * 1459357841680163650177784567897542565556322339220113644453397401038771832294863662469733551172191361 := by decide +kernel
  have hBridge19 : (q11EdgeS005G037082E0LogP3 * (q11EdgeS005G037082E0LogY ^ 2)) = q11EdgeS005G037082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G037082E0LogY ^ 2) 3 q11EdgeS005G037082E0LogP3 q11EdgeS005G037082E0LogP4 q11EdgeS005G037082E0LogP3_exact hBridge19
theorem q11EdgeS005G037082E0LogP5_exact : (q11EdgeS005G037082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G037082E0LogP5 := by
  have hBridge1 : q11EdgeS005G037082E0LogP5 = N3.frac (3802956556248793472225928447924871172873475637916410709574891270784426951632310330465572670653073946264490223620001) (9019910849419831947426386220520532128988845611775956983323573629602868271010034165744482520051133816558701443692338828038049) := by simp only [q11EdgeS005G037082E0LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G037082E0LogP4 = N3.frac (46142071876193341773966768195787967184514068156537744049027131108571702645771408815826896001) (1459357841680163650177784567897542565556322339220113644453397401038771832294863662469733551172191361) := by simp only [q11EdgeS005G037082E0LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G037082E0LogY = N3.frac (287086080751) (2486109336303) := by simp only [q11EdgeS005G037082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2486109336303 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2486109336303 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6180739632052943153707809 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (287086080751 : Int) * (287086080751 : Int) * (6180739632052943153707809 : Int) = (82418417760969692724001 : Int) * 2486109336303 * 2486109336303 := by decide +kernel
  have hBridge8 : (q11EdgeS005G037082E0LogY * q11EdgeS005G037082E0LogY) = N3.frac (82418417760969692724001) (6180739632052943153707809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G037082E0LogY ^ 2) = (q11EdgeS005G037082E0LogY * q11EdgeS005G037082E0LogY) := pow_two q11EdgeS005G037082E0LogY
  have hBridge10 : (q11EdgeS005G037082E0LogY ^ 2) = N3.frac (82418417760969692724001) (6180739632052943153707809) := hBridge9.trans hBridge8
  have hInt11 : (1459357841680163650177784567897542565556322339220113644453397401038771832294863662469733551172191361 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6180739632052943153707809 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (9019910849419831947426386220520532128988845611775956983323573629602868271010034165744482520051133816558701443692338828038049 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (46142071876193341773966768195787967184514068156537744049027131108571702645771408815826896001 : Int) * (82418417760969692724001 : Int) * (9019910849419831947426386220520532128988845611775956983323573629602868271010034165744482520051133816558701443692338828038049 : Int) = (3802956556248793472225928447924871172873475637916410709574891270784426951632310330465572670653073946264490223620001 : Int) * 1459357841680163650177784567897542565556322339220113644453397401038771832294863662469733551172191361 * 6180739632052943153707809 := by decide +kernel
  have hBridge15 : (q11EdgeS005G037082E0LogP4 * (q11EdgeS005G037082E0LogY ^ 2)) = N3.frac (3802956556248793472225928447924871172873475637916410709574891270784426951632310330465572670653073946264490223620001) (9019910849419831947426386220520532128988845611775956983323573629602868271010034165744482520051133816558701443692338828038049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9019910849419831947426386220520532128988845611775956983323573629602868271010034165744482520051133816558701443692338828038049 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (9019910849419831947426386220520532128988845611775956983323573629602868271010034165744482520051133816558701443692338828038049 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3802956556248793472225928447924871172873475637916410709574891270784426951632310330465572670653073946264490223620001 : Int) * 9019910849419831947426386220520532128988845611775956983323573629602868271010034165744482520051133816558701443692338828038049 = (3802956556248793472225928447924871172873475637916410709574891270784426951632310330465572670653073946264490223620001 : Int) * 9019910849419831947426386220520532128988845611775956983323573629602868271010034165744482520051133816558701443692338828038049 := by decide +kernel
  have hBridge19 : (q11EdgeS005G037082E0LogP4 * (q11EdgeS005G037082E0LogY ^ 2)) = q11EdgeS005G037082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G037082E0LogY ^ 2) 4 q11EdgeS005G037082E0LogP4 q11EdgeS005G037082E0LogP5 q11EdgeS005G037082E0LogP4_exact hBridge19
theorem q11EdgeS005G037082E0LogP6_exact : (q11EdgeS005G037082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G037082E0LogP6 := by
  have hBridge1 : q11EdgeS005G037082E0LogP6 = N3.frac (313433662179731698192163882645292865113636881152397914191333096222996549010915414209053359345238074192954546410346358132977472400796344001) (55749720464593482050769573918153829552156727435139832745760273528271583087095140149197486188418856216326113040993269248806524547917057771563280424641) := by simp only [q11EdgeS005G037082E0LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G037082E0LogP5 = N3.frac (3802956556248793472225928447924871172873475637916410709574891270784426951632310330465572670653073946264490223620001) (9019910849419831947426386220520532128988845611775956983323573629602868271010034165744482520051133816558701443692338828038049) := by simp only [q11EdgeS005G037082E0LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G037082E0LogY = N3.frac (287086080751) (2486109336303) := by simp only [q11EdgeS005G037082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2486109336303 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2486109336303 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6180739632052943153707809 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (287086080751 : Int) * (287086080751 : Int) * (6180739632052943153707809 : Int) = (82418417760969692724001 : Int) * 2486109336303 * 2486109336303 := by decide +kernel
  have hBridge8 : (q11EdgeS005G037082E0LogY * q11EdgeS005G037082E0LogY) = N3.frac (82418417760969692724001) (6180739632052943153707809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G037082E0LogY ^ 2) = (q11EdgeS005G037082E0LogY * q11EdgeS005G037082E0LogY) := pow_two q11EdgeS005G037082E0LogY
  have hBridge10 : (q11EdgeS005G037082E0LogY ^ 2) = N3.frac (82418417760969692724001) (6180739632052943153707809) := hBridge9.trans hBridge8
  have hInt11 : (9019910849419831947426386220520532128988845611775956983323573629602868271010034165744482520051133816558701443692338828038049 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6180739632052943153707809 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (55749720464593482050769573918153829552156727435139832745760273528271583087095140149197486188418856216326113040993269248806524547917057771563280424641 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3802956556248793472225928447924871172873475637916410709574891270784426951632310330465572670653073946264490223620001 : Int) * (82418417760969692724001 : Int) * (55749720464593482050769573918153829552156727435139832745760273528271583087095140149197486188418856216326113040993269248806524547917057771563280424641 : Int) = (313433662179731698192163882645292865113636881152397914191333096222996549010915414209053359345238074192954546410346358132977472400796344001 : Int) * 9019910849419831947426386220520532128988845611775956983323573629602868271010034165744482520051133816558701443692338828038049 * 6180739632052943153707809 := by decide +kernel
  have hBridge15 : (q11EdgeS005G037082E0LogP5 * (q11EdgeS005G037082E0LogY ^ 2)) = N3.frac (313433662179731698192163882645292865113636881152397914191333096222996549010915414209053359345238074192954546410346358132977472400796344001) (55749720464593482050769573918153829552156727435139832745760273528271583087095140149197486188418856216326113040993269248806524547917057771563280424641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (55749720464593482050769573918153829552156727435139832745760273528271583087095140149197486188418856216326113040993269248806524547917057771563280424641 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (55749720464593482050769573918153829552156727435139832745760273528271583087095140149197486188418856216326113040993269248806524547917057771563280424641 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (313433662179731698192163882645292865113636881152397914191333096222996549010915414209053359345238074192954546410346358132977472400796344001 : Int) * 55749720464593482050769573918153829552156727435139832745760273528271583087095140149197486188418856216326113040993269248806524547917057771563280424641 = (313433662179731698192163882645292865113636881152397914191333096222996549010915414209053359345238074192954546410346358132977472400796344001 : Int) * 55749720464593482050769573918153829552156727435139832745760273528271583087095140149197486188418856216326113040993269248806524547917057771563280424641 := by decide +kernel
  have hBridge19 : (q11EdgeS005G037082E0LogP5 * (q11EdgeS005G037082E0LogY ^ 2)) = q11EdgeS005G037082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G037082E0LogY ^ 2) 5 q11EdgeS005G037082E0LogP5 q11EdgeS005G037082E0LogP6 q11EdgeS005G037082E0LogP5_exact hBridge19
def q11EdgeS005G037082E0LogPositive : QI := ⟨((-1777772288297 : Rat) / 549755813888), ((-1777772288295 : Rat) / 549755813888)⟩
theorem q11EdgeS005G037082E0LogPositive_exact : logPos q11EdgeS005G037082E0LogArgument q11EdgeS005G037082E0LogK = q11EdgeS005G037082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G037082E0LogArgument q11EdgeS005G037082E0LogK q11EdgeS005G037082E0LogDown q11EdgeS005G037082E0LogUp q11EdgeS005G037082E0LogY q11EdgeS005G037082E0LogH0 q11EdgeS005G037082E0LogP6 q11EdgeS005G037082E0LogPositive
    q11EdgeS005G037082E0LogDown_exact q11EdgeS005G037082E0LogUp_exact q11EdgeS005G037082E0LogY_exact q11EdgeS005G037082E0LogH0_exact q11EdgeS005G037082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G037082E0LogDown = N3.frac (1386597708527) (1099511627776) := by simp only [q11EdgeS005G037082E0LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G037082E0LogUp = N3.frac (86662356783) (68719476736) := by simp only [q11EdgeS005G037082E0LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G037082E0LogY = N3.frac (287086080751) (2486109336303) := by simp only [q11EdgeS005G037082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G037082E0LogH0 = N3.frac (1162742011977355914453969838182597447608388774707771751811461126739783840257060242938995487457961796431534406148811888206215556) (1157555225675545099919719564966801623220235186844581146193191949132368094779621051270541923406562173125033351940516816264882955) := by simp only [q11EdgeS005G037082E0LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G037082E0LogP6 = N3.frac (313433662179731698192163882645292865113636881152397914191333096222996549010915414209053359345238074192954546410346358132977472400796344001) (55749720464593482050769573918153829552156727435139832745760273528271583087095140149197486188418856216326113040993269248806524547917057771563280424641) := by simp only [q11EdgeS005G037082E0LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (1386597708527 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G037082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (2486109336303 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 2486109336303 ≤ (287086080751 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G037082E0LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2486109336303 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1157555225675545099919719564966801623220235186844581146193191949132368094779621051270541923406562173125033351940516816264882955 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2877808853838298813179157826241499073732721973965748830174383451674554580807256290824054116095425345062782050027577679219098758701027415365 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (287086080751 : Int) * (1162742011977355914453969838182597447608388774707771751811461126739783840257060242938995487457961796431534406148811888206215556 : Int) * (2877808853838298813179157826241499073732721973965748830174383451674554580807256290824054116095425345062782050027577679219098758701027415365 : Int) = (333807047143111409240399833037007573927028391600757307567821859558515028928323281502256136079181028008216510166472640660278383649928362556 : Int) * 2486109336303 * 1157555225675545099919719564966801623220235186844581146193191949132368094779621051270541923406562173125033351940516816264882955 := by decide +kernel
  have hBridge21 : (q11EdgeS005G037082E0LogY * q11EdgeS005G037082E0LogH0) = N3.frac (333807047143111409240399833037007573927028391600757307567821859558515028928323281502256136079181028008216510166472640660278383649928362556) (2877808853838298813179157826241499073732721973965748830174383451674554580807256290824054116095425345062782050027577679219098758701027415365) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (2877808853838298813179157826241499073732721973965748830174383451674554580807256290824054116095425345062782050027577679219098758701027415365 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2877808853838298813179157826241499073732721973965748830174383451674554580807256290824054116095425345062782050027577679219098758701027415365 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (333807047143111409240399833037007573927028391600757307567821859558515028928323281502256136079181028008216510166472640660278383649928362556 : Int) * (2877808853838298813179157826241499073732721973965748830174383451674554580807256290824054116095425345062782050027577679219098758701027415365 : Int) = (667614094286222818480799666074015147854056783201514615135643719117030057856646563004512272158362056016433020332945281320556767299856725112 : Int) * 1 * 2877808853838298813179157826241499073732721973965748830174383451674554580807256290824054116095425345062782050027577679219098758701027415365 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G037082E0LogY * q11EdgeS005G037082E0LogH0)) = N3.frac (667614094286222818480799666074015147854056783201514615135643719117030057856646563004512272158362056016433020332945281320556767299856725112) (2877808853838298813179157826241499073732721973965748830174383451674554580807256290824054116095425345062782050027577679219098758701027415365) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2486109336303 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (55749720464593482050769573918153829552156727435139832745760273528271583087095140149197486188418856216326113040993269248806524547917057771563280424641 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (138599900543308278471938488764047516430970149366011961067560499758515005535393218720538130785966011832940898685351529644040568118678153617553695283269708517042223 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (287086080751 : Int) * (313433662179731698192163882645292865113636881152397914191333096222996549010915414209053359345238074192954546410346358132977472400796344001 : Int) * (138599900543308278471938488764047516430970149366011961067560499758515005535393218720538130785966011832940898685351529644040568118678153617553695283269708517042223 : Int) = (89982441650612108982709921128532234964057708453809097530817022126614040372541991784050905516254838255078278066033271752842736237718893050576660424751 : Int) * 2486109336303 * 55749720464593482050769573918153829552156727435139832745760273528271583087095140149197486188418856216326113040993269248806524547917057771563280424641 := by decide +kernel
  have hBridge31 : (q11EdgeS005G037082E0LogY * q11EdgeS005G037082E0LogP6) = N3.frac (89982441650612108982709921128532234964057708453809097530817022126614040372541991784050905516254838255078278066033271752842736237718893050576660424751) (138599900543308278471938488764047516430970149366011961067560499758515005535393218720538130785966011832940898685351529644040568118678153617553695283269708517042223) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2486109336303 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2486109336303 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (6180739632052943153707809 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (287086080751 : Int) * (287086080751 : Int) * (6180739632052943153707809 : Int) = (82418417760969692724001 : Int) * 2486109336303 * 2486109336303 := by decide +kernel
  have hBridge36 : (q11EdgeS005G037082E0LogY * q11EdgeS005G037082E0LogY) = N3.frac (82418417760969692724001) (6180739632052943153707809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G037082E0LogY ^ 2) = (q11EdgeS005G037082E0LogY * q11EdgeS005G037082E0LogY) := pow_two q11EdgeS005G037082E0LogY
  have hBridge38 : (q11EdgeS005G037082E0LogY ^ 2) = N3.frac (82418417760969692724001) (6180739632052943153707809) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (6180739632052943153707809 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (6180739632052943153707809 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 6180739632052943153707809 - (82418417760969692724001 : Int) * 1) * (6180739632052943153707809 : Int) = (6098321214291973460983808 : Int) * 1 * 6180739632052943153707809 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G037082E0LogY ^ 2)) = N3.frac (6098321214291973460983808) (6180739632052943153707809) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (138599900543308278471938488764047516430970149366011961067560499758515005535393218720538130785966011832940898685351529644040568118678153617553695283269708517042223 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (6180739632052943153707809 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (136751710005501559396258400355564320086095418929840128346512550155203189005242576206827016854874611106100945435523653426981979332270992790749061647239869550821376 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (6098321214291973460983808 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (89982441650612108982709921128532234964057708453809097530817022126614040372541991784050905516254838255078278066033271752842736237718893050576660424751 : Int) * 6180739632052943153707809 * (136751710005501559396258400355564320086095418929840128346512550155203189005242576206827016854874611106100945435523653426981979332270992790749061647239869550821376 : Int) = (89982441650612108982709921128532234964057708453809097530817022126614040372541991784050905516254838255078278066033271752842736237718893050576660424751 : Int) * 138599900543308278471938488764047516430970149366011961067560499758515005535393218720538130785966011832940898685351529644040568118678153617553695283269708517042223 * (6098321214291973460983808 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G037082E0LogY * q11EdgeS005G037082E0LogP6) / ((1 : Rat) - (q11EdgeS005G037082E0LogY ^ 2))) = N3.frac (89982441650612108982709921128532234964057708453809097530817022126614040372541991784050905516254838255078278066033271752842736237718893050576660424751) (136751710005501559396258400355564320086095418929840128346512550155203189005242576206827016854874611106100945435523653426981979332270992790749061647239869550821376) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (136751710005501559396258400355564320086095418929840128346512550155203189005242576206827016854874611106100945435523653426981979332270992790749061647239869550821376 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (68375855002750779698129200177782160043047709464920064173256275077601594502621288103413508427437305553050472717761826713490989666135496395374530823619934775410688 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (89982441650612108982709921128532234964057708453809097530817022126614040372541991784050905516254838255078278066033271752842736237718893050576660424751 : Int) * (68375855002750779698129200177782160043047709464920064173256275077601594502621288103413508427437305553050472717761826713490989666135496395374530823619934775410688 : Int) = (89982441650612108982709921128532234964057708453809097530817022126614040372541991784050905516254838255078278066033271752842736237718893050576660424751 : Int) * 1 * 136751710005501559396258400355564320086095418929840128346512550155203189005242576206827016854874611106100945435523653426981979332270992790749061647239869550821376 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G037082E0LogY * q11EdgeS005G037082E0LogP6) / ((1 : Rat) - (q11EdgeS005G037082E0LogY ^ 2)))) = N3.frac (89982441650612108982709921128532234964057708453809097530817022126614040372541991784050905516254838255078278066033271752842736237718893050576660424751) (68375855002750779698129200177782160043047709464920064173256275077601594502621288103413508427437305553050472717761826713490989666135496395374530823619934775410688) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (-5 : Rat) = N3.frac (-5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-5 : Int)
  have hBridge60 : (q11EdgeS005G037082E0LogK : Rat) = (-5 : Rat) := by simp only [q11EdgeS005G037082E0LogK, Int.cast_ofNat, Int.cast_neg]
  have hBridge61 : (q11EdgeS005G037082E0LogK : Rat) = N3.frac (-5) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (-5 : Int) * 1 < (0 : Int) * 1 := by decide +kernel
  have hBridge65 : (q11EdgeS005G037082E0LogK : Rat) < (0 : Rat) := by simpa only [hBridge61, hBridge1] using N3.lt hInt62 hInt63 hInt64
  have hInt66 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((86662356783 : Int) * 1099511627776 - (1386597708527 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := by decide +kernel
  have hBridge70 : (q11EdgeS005G037082E0LogUp - q11EdgeS005G037082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1386597708527 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1386597708527 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 1099511627776 * (1386597708527 : Int) = (1 : Int) * 1099511627776 * (1386597708527 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G037082E0LogUp - q11EdgeS005G037082E0LogDown) / q11EdgeS005G037082E0LogDown) = N3.frac (1) (1386597708527) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (2877808853838298813179157826241499073732721973965748830174383451674554580807256290824054116095425345062782050027577679219098758701027415365 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (68375855002750779698129200177782160043047709464920064173256275077601594502621288103413508427437305553050472717761826713490989666135496395374530823619934775410688 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (26324704176059050183779742068446131616573368143994224706703665904876613883509195919814200744563362637924431996338303284694031021462166112219194367093674888533114880 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((667614094286222818480799666074015147854056783201514615135643719117030057856646563004512272158362056016433020332945281320556767299856725112 : Int) * 68375855002750779698129200177782160043047709464920064173256275077601594502621288103413508427437305553050472717761826713490989666135496395374530823619934775410688 - (89982441650612108982709921128532234964057708453809097530817022126614040372541991784050905516254838255078278066033271752842736237718893050576660424751 : Int) * 2877808853838298813179157826241499073732721973965748830174383451674554580807256290824054116095425345062782050027577679219098758701027415365) * (26324704176059050183779742068446131616573368143994224706703665904876613883509195919814200744563362637924431996338303284694031021462166112219194367093674888533114880 : Int) = (6106987791184348359338490311268077666850776740014888746776125859990955006963358433962717065939212520279069388344643626327514076817448035115644921615963444544950609 : Int) * 2877808853838298813179157826241499073732721973965748830174383451674554580807256290824054116095425345062782050027577679219098758701027415365 * 68375855002750779698129200177782160043047709464920064173256275077601594502621288103413508427437305553050472717761826713490989666135496395374530823619934775410688 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G037082E0LogY * q11EdgeS005G037082E0LogH0)) - ((2 : Rat) * ((q11EdgeS005G037082E0LogY * q11EdgeS005G037082E0LogP6) / ((1 : Rat) - (q11EdgeS005G037082E0LogY ^ 2))))) = N3.frac (6106987791184348359338490311268077666850776740014888746776125859990955006963358433962717065939212520279069388344643626327514076817448035115644921615963444544950609) (26324704176059050183779742068446131616573368143994224706703665904876613883509195919814200744563362637924431996338303284694031021462166112219194367093674888533114880) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (-5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G037082E0LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (26324704176059050183779742068446131616573368143994224706703665904876613883509195919814200744563362637924431996338303284694031021462166112219194367093674888533114880 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (502103885193997386622996178978846199351756441955456251272271459672481801672157209774288191691653492697228088309064927762871380261653253788360488263963220377600000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((6106987791184348359338490311268077666850776740014888746776125859990955006963358433962717065939212520279069388344643626327514076817448035115644921615963444544950609 : Int) * 100000000000000000000 + (-346573590279972654709 : Int) * 26324704176059050183779742068446131616573368143994224706703665904876613883509195919814200744563362637924431996338303284694031021462166112219194367093674888533114880) * (502103885193997386622996178978846199351756441955456251272271459672481801672157209774288191691653492697228088309064927762871380261653253788360488263963220377600000000000000000000 : Int) = (-1623677913710887823266831731473248006424218802129343052355768058531702677140389297982010581381692733070732620934855775642056715559831166660641892965961814540434194253769881403059 : Int) * 26324704176059050183779742068446131616573368143994224706703665904876613883509195919814200744563362637924431996338303284694031021462166112219194367093674888533114880 * 100000000000000000000 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G037082E0LogY * q11EdgeS005G037082E0LogH0)) - ((2 : Rat) * ((q11EdgeS005G037082E0LogY * q11EdgeS005G037082E0LogP6) / ((1 : Rat) - (q11EdgeS005G037082E0LogY ^ 2))))) + ((q11EdgeS005G037082E0LogK : Rat) * L2.hi)) = N3.frac (-1623677913710887823266831731473248006424218802129343052355768058531702677140389297982010581381692733070732620934855775642056715559831166660641892965961814540434194253769881403059) (502103885193997386622996178978846199351756441955456251272271459672481801672157209774288191691653492697228088309064927762871380261653253788360488263963220377600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (2877808853838298813179157826241499073732721973965748830174383451674554580807256290824054116095425345062782050027577679219098758701027415365 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (68375855002750779698129200177782160043047709464920064173256275077601594502621288103413508427437305553050472717761826713490989666135496395374530823619934775410688 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (26324704176059050183779742068446131616573368143994224706703665904876613883509195919814200744563362637924431996338303284694031021462166112219194367093674888533114880 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((667614094286222818480799666074015147854056783201514615135643719117030057856646563004512272158362056016433020332945281320556767299856725112 : Int) * 68375855002750779698129200177782160043047709464920064173256275077601594502621288103413508427437305553050472717761826713490989666135496395374530823619934775410688 + (89982441650612108982709921128532234964057708453809097530817022126614040372541991784050905516254838255078278066033271752842736237718893050576660424751 : Int) * 2877808853838298813179157826241499073732721973965748830174383451674554580807256290824054116095425345062782050027577679219098758701027415365) * (26324704176059050183779742068446131616573368143994224706703665904876613883509195919814200744563362637924431996338303284694031021462166112219194367093674888533114880 : Int) = (6106987791253634839409461635184764306119746560937213182285558865089684114000851245049574399612931717526585613801053900438359696067136942018688469264907473072008879 : Int) * 2877808853838298813179157826241499073732721973965748830174383451674554580807256290824054116095425345062782050027577679219098758701027415365 * 68375855002750779698129200177782160043047709464920064173256275077601594502621288103413508427437305553050472717761826713490989666135496395374530823619934775410688 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G037082E0LogY * q11EdgeS005G037082E0LogH0)) + ((2 : Rat) * ((q11EdgeS005G037082E0LogY * q11EdgeS005G037082E0LogP6) / ((1 : Rat) - (q11EdgeS005G037082E0LogY ^ 2))))) = N3.frac (6106987791253634839409461635184764306119746560937213182285558865089684114000851245049574399612931717526585613801053900438359696067136942018688469264907473072008879) (26324704176059050183779742068446131616573368143994224706703665904876613883509195919814200744563362637924431996338303284694031021462166112219194367093674888533114880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (26324704176059050183779742068446131616573368143994224706703665904876613883509195919814200744563362637924431996338303284694031021462166112219194367093674888533114880 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1386597708527 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (26324704176059050183779742068446131616573368143994224706703665904876613883509195919814200744563362637924431996338303284694031021462166112219194367093674888533114880 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((6106987791253634839409461635184764306119746560937213182285558865089684114000851245049574399612931717526585613801053900438359696067136942018688469264907473072008879 : Int) * 1386597708527 + (1 : Int) * 26324704176059050183779742068446131616573368143994224706703665904876613883509195919814200744563362637924431996338303284694031021462166112219194367093674888533114880) * (26324704176059050183779742068446131616573368143994224706703665904876613883509195919814200744563362637924431996338303284694031021462166112219194367093674888533114880 : Int) = (6106987791272619945193333231946180134578032163425066750577260811431698938810178566690433261767549948288207177816036296298805313265747795887050875445656912411078319 : Int) * 26324704176059050183779742068446131616573368143994224706703665904876613883509195919814200744563362637924431996338303284694031021462166112219194367093674888533114880 * 1386597708527 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G037082E0LogY * q11EdgeS005G037082E0LogH0)) + ((2 : Rat) * ((q11EdgeS005G037082E0LogY * q11EdgeS005G037082E0LogP6) / ((1 : Rat) - (q11EdgeS005G037082E0LogY ^ 2))))) + ((q11EdgeS005G037082E0LogUp - q11EdgeS005G037082E0LogDown) / q11EdgeS005G037082E0LogDown)) = N3.frac (6106987791272619945193333231946180134578032163425066750577260811431698938810178566690433261767549948288207177816036296298805313265747795887050875445656912411078319) (26324704176059050183779742068446131616573368143994224706703665904876613883509195919814200744563362637924431996338303284694031021462166112219194367093674888533114880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (-5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G037082E0LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (26324704176059050183779742068446131616573368143994224706703665904876613883509195919814200744563362637924431996338303284694031021462166112219194367093674888533114880 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (502103885193997386622996178978846199351756441955456251272271459672481801672157209774288191691653492697228088309064927762871380261653253788360488263963220377600000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((6106987791272619945193333231946180134578032163425066750577260811431698938810178566690433261767549948288207177816036296298805313265747795887050875445656912411078319 : Int) * 200000000000000000000 + (-693147180559945309417 : Int) * 26324704176059050183779742068446131616573368143994224706703665904876613883509195919814200744563362637924431996338303284694031021462166112219194367093674888533114880) * (502103885193997386622996178978846199351756441955456251272271459672481801672157209774288191691653492697228088309064927762871380261653253788360488263963220377600000000000000000000 : Int) = (-1623677913709204176378356953458904788218840190874605033139535724544262280728868560100310079648945017929279663911345615517069811483636569851352416400848664927488185917979850457421 : Int) * 26324704176059050183779742068446131616573368143994224706703665904876613883509195919814200744563362637924431996338303284694031021462166112219194367093674888533114880 * 200000000000000000000 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G037082E0LogY * q11EdgeS005G037082E0LogH0)) + ((2 : Rat) * ((q11EdgeS005G037082E0LogY * q11EdgeS005G037082E0LogP6) / ((1 : Rat) - (q11EdgeS005G037082E0LogY ^ 2))))) + ((q11EdgeS005G037082E0LogUp - q11EdgeS005G037082E0LogDown) / q11EdgeS005G037082E0LogDown)) + ((q11EdgeS005G037082E0LogK : Rat) * L2.lo)) = N3.frac (-1623677913709204176378356953458904788218840190874605033139535724544262280728868560100310079648945017929279663911345615517069811483636569851352416400848664927488185917979850457421) (502103885193997386622996178978846199351756441955456251272271459672481801672157209774288191691653492697228088309064927762871380261653253788360488263963220377600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (502103885193997386622996178978846199351756441955456251272271459672481801672157209774288191691653492697228088309064927762871380261653253788360488263963220377600000000000000000000 : Nat) := by decide +kernel
  have hInt113 : (-3555544576594 : Int) * 502103885193997386622996178978846199351756441955456251272271459672481801672157209774288191691653492697228088309064927762871380261653253788360488263963220377600000000000000000000 ≤ (-1623677913710887823266831731473248006424218802129343052355768058531702677140389297982010581381692733070732620934855775642056715559831166660641892965961814540434194253769881403059 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (-1623677913710887823266831731473248006424218802129343052355768058531702677140389297982010581381692733070732620934855775642056715559831166660641892965961814540434194253769881403059 : Int) * 1099511627776 < ((-3555544576594 : Int)+1) * 502103885193997386622996178978846199351756441955456251272271459672481801672157209774288191691653492697228088309064927762871380261653253788360488263963220377600000000000000000000 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G037082E0LogY * q11EdgeS005G037082E0LogH0)) - ((2 : Rat) * ((q11EdgeS005G037082E0LogY * q11EdgeS005G037082E0LogP6) / ((1 : Rat) - (q11EdgeS005G037082E0LogY ^ 2))))) + ((q11EdgeS005G037082E0LogK : Rat) * L2.hi))) = N3.frac (-3555544576594) 1099511627776 := root129_rdn_cert (-3555544576594 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (502103885193997386622996178978846199351756441955456251272271459672481801672157209774288191691653492697228088309064927762871380261653253788360488263963220377600000000000000000000 : Nat) := by decide +kernel
  have hInt117 : ((-3555544576590 : Int)-1) * 502103885193997386622996178978846199351756441955456251272271459672481801672157209774288191691653492697228088309064927762871380261653253788360488263963220377600000000000000000000 < (-1623677913709204176378356953458904788218840190874605033139535724544262280728868560100310079648945017929279663911345615517069811483636569851352416400848664927488185917979850457421 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (-1623677913709204176378356953458904788218840190874605033139535724544262280728868560100310079648945017929279663911345615517069811483636569851352416400848664927488185917979850457421 : Int) * 1099511627776 ≤ (-3555544576590 : Int) * 502103885193997386622996178978846199351756441955456251272271459672481801672157209774288191691653492697228088309064927762871380261653253788360488263963220377600000000000000000000 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G037082E0LogY * q11EdgeS005G037082E0LogH0)) + ((2 : Rat) * ((q11EdgeS005G037082E0LogY * q11EdgeS005G037082E0LogP6) / ((1 : Rat) - (q11EdgeS005G037082E0LogY ^ 2))))) + ((q11EdgeS005G037082E0LogUp - q11EdgeS005G037082E0LogDown) / q11EdgeS005G037082E0LogDown)) + ((q11EdgeS005G037082E0LogK : Rat) * L2.lo))) = N3.frac (-3555544576590) 1099511627776 := root129_rup_cert (-3555544576590 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G037082E0LogPositive.lo = N3.frac (-1777772288297) (549755813888) := by simp only [q11EdgeS005G037082E0LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G037082E0LogPositive.hi = N3.frac (-1777772288295) (549755813888) := by simp only [q11EdgeS005G037082E0LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (-3555544576594 : Int) * 549755813888 = (-1777772288297 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G037082E0LogY * q11EdgeS005G037082E0LogH0)) - ((2 : Rat) * ((q11EdgeS005G037082E0LogY * q11EdgeS005G037082E0LogP6) / ((1 : Rat) - (q11EdgeS005G037082E0LogY ^ 2))))) + ((q11EdgeS005G037082E0LogK : Rat) * L2.hi))) = q11EdgeS005G037082E0LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (-3555544576590 : Int) * 549755813888 = (-1777772288295 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G037082E0LogY * q11EdgeS005G037082E0LogH0)) + ((2 : Rat) * ((q11EdgeS005G037082E0LogY * q11EdgeS005G037082E0LogP6) / ((1 : Rat) - (q11EdgeS005G037082E0LogY ^ 2))))) + ((q11EdgeS005G037082E0LogUp - q11EdgeS005G037082E0LogDown) / q11EdgeS005G037082E0LogDown)) + ((q11EdgeS005G037082E0LogK : Rat) * L2.lo))) = q11EdgeS005G037082E0LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge65), abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G037082E0LogValue : QI := ⟨((-1777772288297 : Rat) / 549755813888), ((-1777772288295 : Rat) / 549755813888)⟩
theorem q11EdgeS005G037082E0LogValue_exact : logI q11EdgeS005G037082E0LogArgument = q11EdgeS005G037082E0LogValue := by
  refine q11LogI082_exact q11EdgeS005G037082E0LogArgument q11EdgeS005G037082E0LogK q11EdgeS005G037082E0LogPositive q11EdgeS005G037082E0LogValue q11EdgeS005G037082E0LogK_exact q11EdgeS005G037082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G037082E0LogArgument = N3.frac (27218944045385063998907787703130419903201) (690670011401458990954349657763480025000000) := by simp only [q11EdgeS005G037082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (690670011401458990954349657763480025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 690670011401458990954349657763480025000000 < (27218944045385063998907787703130419903201 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G037082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G037082E0LogPositive.lo = N3.frac (-1777772288297) (549755813888) := by simp only [q11EdgeS005G037082E0LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G037082E0LogPositive.hi = N3.frac (-1777772288295) (549755813888) := by simp only [q11EdgeS005G037082E0LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G037082E0LogValue.lo = N3.frac (-1777772288297) (549755813888) := by simp only [q11EdgeS005G037082E0LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G037082E0LogValue.hi = N3.frac (-1777772288295) (549755813888) := by simp only [q11EdgeS005G037082E0LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (-1777772288297 : Int) * 549755813888 = (-1777772288297 : Int) * 549755813888 := by decide +kernel
  have hBridge16 : q11EdgeS005G037082E0LogPositive.lo = q11EdgeS005G037082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (-1777772288295 : Int) * 549755813888 = (-1777772288295 : Int) * 549755813888 := by decide +kernel
  have hBridge20 : q11EdgeS005G037082E0LogPositive.hi = q11EdgeS005G037082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G037082E0AtanMagnitude : Rat := ((116836676303473390351 : Rat) / 116482338213750000000)
def q11EdgeS005G037082E0AtanReduced : Rat := ((116482338213750000000 : Rat) / 116836676303473390351)
def q11EdgeS005G037082E0AtanRatio : Rat := ((115419323944579828947 : Rat) / 816793719855143561404)
def q11EdgeS005G037082E0AtanDown : Rat := ((77684784825 : Rat) / 549755813888)
def q11EdgeS005G037082E0AtanUp : Rat := ((155369569651 : Rat) / 1099511627776)
def q11EdgeS005G037082E0AtanIndex : Nat := 3
theorem q11EdgeS005G037082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G037082E0AtanArgument = q11EdgeS005G037082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS005G037082E0AtanArgument = N3.frac (-116836676303473390351) (116482338213750000000) := by simp only [q11EdgeS005G037082E0AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (116482338213750000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-116836676303473390351 : Int) * 1 < (0 : Int) * 116482338213750000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G037082E0AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G037082E0AtanArgument) = N3.frac (116836676303473390351) (116482338213750000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-116836676303473390351) (116482338213750000000))
  have hBridge8 : q11EdgeS005G037082E0AtanMagnitude = N3.frac (116836676303473390351) (116482338213750000000) := by simp only [q11EdgeS005G037082E0AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (116482338213750000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (116482338213750000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (116836676303473390351 : Int) * 116482338213750000000 = (116836676303473390351 : Int) * 116482338213750000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G037082E0AtanArgument) = q11EdgeS005G037082E0AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G037082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS005G037082E0AtanMagnitude = q11EdgeS005G037082E0AtanReduced := by
  have hBridge1 : q11EdgeS005G037082E0AtanMagnitude = N3.frac (116836676303473390351) (116482338213750000000) := by simp only [q11EdgeS005G037082E0AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (116482338213750000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 116482338213750000000 < (116836676303473390351 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G037082E0AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (116482338213750000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (116836676303473390351 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (116836676303473390351 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 116482338213750000000 * (116836676303473390351 : Int) = (116482338213750000000 : Int) * 1 * (116836676303473390351 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G037082E0AtanMagnitude) = N3.frac (116482338213750000000) (116836676303473390351) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G037082E0AtanReduced = N3.frac (116482338213750000000) (116836676303473390351) := by simp only [q11EdgeS005G037082E0AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (116836676303473390351 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (116836676303473390351 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (116482338213750000000 : Int) * 116836676303473390351 = (116482338213750000000 : Int) * 116836676303473390351 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G037082E0AtanMagnitude) = q11EdgeS005G037082E0AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G037082E0AtanIndex_exact : atIdx q11EdgeS005G037082E0AtanReduced = q11EdgeS005G037082E0AtanIndex := by
  have hBridge1 : q11EdgeS005G037082E0AtanReduced = N3.frac (116482338213750000000) (116836676303473390351) := by simp only [q11EdgeS005G037082E0AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (116836676303473390351 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 116836676303473390351 ≤ (116482338213750000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G037082E0AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (116836676303473390351 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 116836676303473390351 ≤ (116482338213750000000 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G037082E0AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := by decide +kernel
  have hInt35 : 0 < (116836676303473390351 : Int) := by decide +kernel
  have hInt36 : (5 : Int) * 116836676303473390351 ≤ (116482338213750000000 : Int) * 8 := by decide +kernel
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS005G037082E0AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS005G037082E0AtanIndex]
theorem q11EdgeS005G037082E0AtanRatio_exact : (q11EdgeS005G037082E0AtanReduced - (q11EdgeS005G037082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS005G037082E0AtanReduced * ((q11EdgeS005G037082E0AtanIndex : Rat) / 4)) = q11EdgeS005G037082E0AtanRatio := by
  have hBridge1 : q11EdgeS005G037082E0AtanReduced = N3.frac (116482338213750000000) (116836676303473390351) := by simp only [q11EdgeS005G037082E0AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS005G037082E0AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS005G037082E0AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G037082E0AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G037082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (116836676303473390351 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (467346705213893561404 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((116482338213750000000 : Int) * 4 - (3 : Int) * 116836676303473390351) * (467346705213893561404 : Int) = (115419323944579828947 : Int) * 116836676303473390351 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G037082E0AtanReduced - ((q11EdgeS005G037082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (115419323944579828947) (467346705213893561404) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (116836676303473390351 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (116836676303473390351 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (116482338213750000000 : Int) * (3 : Int) * (116836676303473390351 : Int) = (87361753660312500000 : Int) * 116836676303473390351 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G037082E0AtanReduced * ((q11EdgeS005G037082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (87361753660312500000) (116836676303473390351) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (116836676303473390351 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (116836676303473390351 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 116836676303473390351 + (87361753660312500000 : Int) * 1) * (116836676303473390351 : Int) = (204198429963785890351 : Int) * 1 * 116836676303473390351 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G037082E0AtanReduced * ((q11EdgeS005G037082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (204198429963785890351) (116836676303473390351) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (467346705213893561404 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (116836676303473390351 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (816793719855143561404 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (204198429963785890351 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (115419323944579828947 : Int) * 116836676303473390351 * (816793719855143561404 : Int) = (115419323944579828947 : Int) * 467346705213893561404 * (204198429963785890351 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G037082E0AtanReduced - ((q11EdgeS005G037082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G037082E0AtanReduced * ((q11EdgeS005G037082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (115419323944579828947) (816793719855143561404) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G037082E0AtanRatio = N3.frac (115419323944579828947) (816793719855143561404) := by simp only [q11EdgeS005G037082E0AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (816793719855143561404 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (816793719855143561404 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (115419323944579828947 : Int) * 816793719855143561404 = (115419323944579828947 : Int) * 816793719855143561404 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G037082E0AtanReduced - ((q11EdgeS005G037082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G037082E0AtanReduced * ((q11EdgeS005G037082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G037082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G037082E0AtanDown_exact : rdn q11EdgeS005G037082E0AtanRatio = q11EdgeS005G037082E0AtanDown := by
  have hBridge1 : q11EdgeS005G037082E0AtanRatio = N3.frac (115419323944579828947) (816793719855143561404) := by simp only [q11EdgeS005G037082E0AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (816793719855143561404 : Nat) := by decide +kernel
  have hInt3 : (155369569650 : Int) * 816793719855143561404 ≤ (115419323944579828947 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (115419323944579828947 : Int) * 1099511627776 < ((155369569650 : Int)+1) * 816793719855143561404 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G037082E0AtanRatio) = N3.frac (155369569650) 1099511627776 := root129_rdn_cert (155369569650 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G037082E0AtanDown = N3.frac (77684784825) (549755813888) := by simp only [q11EdgeS005G037082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (155369569650 : Int) * 549755813888 = (77684784825 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G037082E0AtanRatio) = q11EdgeS005G037082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G037082E0AtanUp_exact : rup q11EdgeS005G037082E0AtanRatio = q11EdgeS005G037082E0AtanUp := by
  have hBridge1 : q11EdgeS005G037082E0AtanRatio = N3.frac (115419323944579828947) (816793719855143561404) := by simp only [q11EdgeS005G037082E0AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (816793719855143561404 : Nat) := by decide +kernel
  have hInt3 : ((155369569651 : Int)-1) * 816793719855143561404 < (115419323944579828947 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (115419323944579828947 : Int) * 1099511627776 ≤ (155369569651 : Int) * 816793719855143561404 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G037082E0AtanRatio) = N3.frac (155369569651) 1099511627776 := root129_rup_cert (155369569651 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G037082E0AtanUp = N3.frac (155369569651) (1099511627776) := by simp only [q11EdgeS005G037082E0AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (155369569651 : Int) * 1099511627776 = (155369569651 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G037082E0AtanRatio) = q11EdgeS005G037082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G037082E0AtanH0 : Rat := ((192895943846400065829518863241754100873629319432987940699357081903777551526395593436394539554091465744437259765546544873 : Rat) / (77 * 2 ^ 390))
def q11EdgeS005G037082E0AtanH1 : Rat := ((634875754817945256046214535654693729477148294195718505128251278004658169247539995082895880002517 : Rat) / (231 * 2 ^ 312))
def q11EdgeS005G037082E0AtanH2 : Rat := ((2095882117434426069395863128815387173556075611065230237022643201073061293 : Rat) / (385 * 2 ^ 234))
def q11EdgeS005G037082E0AtanH3 : Rat := ((989432460302367238808425975251888865511553877671 : Rat) / (77 * 2 ^ 156))
def q11EdgeS005G037082E0AtanH4 : Rat := ((3270231671800471277916359 : Rat) / (99 * 2 ^ 78))
def q11EdgeS005G037082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G037082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G037082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G037082E0AtanP1 : Rat := ((6034925793306550280625 : Rat) / (1 * 2 ^ 78))
def q11EdgeS005G037082E0AtanP2 : Rat := ((36420329330716695239884374395801266250390625 : Rat) / (1 * 2 ^ 156))
def q11EdgeS005G037082E0AtanP3 : Rat := ((219793984878661273455684654737049009260128222128678212609619140625 : Rat) / (1 * 2 ^ 234))
def q11EdgeS005G037082E0AtanP4 : Rat := ((1326440388557862802232178185299076693100192263584664040391957032600108801757965087890625 : Rat) / (1 * 2 ^ 312))
def q11EdgeS005G037082E0AtanP5 : Rat := ((8004969314191408971490976986107854453383930634589404596244348055814639225671972878689081466412448883056640625 : Rat) / (1 * 2 ^ 390))
def q11EdgeS005G037082E0AtanP6 : Rat := ((48309395788841180530722388895406395140363378627607955679286683323135539607577487700410073759290277946304783904838621616363525390625 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS005G037082E0AtanH6_exact : hsum (-q11EdgeS005G037082E0AtanDown ^ 2) 6 0 = q11EdgeS005G037082E0AtanH6 := by
  have hBridge1 : q11EdgeS005G037082E0AtanDown = N3.frac (77684784825) (549755813888) := by simp only [q11EdgeS005G037082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (77684784825 : Int) * (77684784825 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (6034925793306550280625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G037082E0AtanDown * q11EdgeS005G037082E0AtanDown) = N3.frac (6034925793306550280625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082E0AtanDown ^ 2) = (q11EdgeS005G037082E0AtanDown * q11EdgeS005G037082E0AtanDown) := pow_two q11EdgeS005G037082E0AtanDown
  have hBridge8 : (q11EdgeS005G037082E0AtanDown ^ 2) = N3.frac (6034925793306550280625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G037082E0AtanDown ^ 2)) = N3.frac (-6034925793306550280625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6034925793306550280625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G037082E0AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G037082E0AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G037082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G037082E0AtanH5_exact : hsum (-q11EdgeS005G037082E0AtanDown ^ 2) 5 1 = q11EdgeS005G037082E0AtanH5 := by
  have hBridge1 : q11EdgeS005G037082E0AtanDown = N3.frac (77684784825) (549755813888) := by simp only [q11EdgeS005G037082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (77684784825 : Int) * (77684784825 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (6034925793306550280625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G037082E0AtanDown * q11EdgeS005G037082E0AtanDown) = N3.frac (6034925793306550280625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082E0AtanDown ^ 2) = (q11EdgeS005G037082E0AtanDown * q11EdgeS005G037082E0AtanDown) := pow_two q11EdgeS005G037082E0AtanDown
  have hBridge8 : (q11EdgeS005G037082E0AtanDown ^ 2) = N3.frac (6034925793306550280625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G037082E0AtanDown ^ 2)) = N3.frac (-6034925793306550280625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6034925793306550280625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G037082E0AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G037082E0AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G037082E0AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G037082E0AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-6034925793306550280625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G037082E0AtanDown ^ 2)) * q11EdgeS005G037082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G037082E0AtanDown ^ 2)) * q11EdgeS005G037082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G037082E0AtanDown ^ 2)) * q11EdgeS005G037082E0AtanH6)) = q11EdgeS005G037082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G037082E0AtanDown ^ 2) 5 0 q11EdgeS005G037082E0AtanH6 q11EdgeS005G037082E0AtanH5 q11EdgeS005G037082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_53cdbdecbbe72748 : q11EdgeS005G037082E0AtanH4 = N3.frac (3270231671800471277916359) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G037082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082E0AtanH4_exact : hsum (-q11EdgeS005G037082E0AtanDown ^ 2) 4 2 = q11EdgeS005G037082E0AtanH4 := by
  have hBridge1 : q11EdgeS005G037082E0AtanDown = N3.frac (77684784825) (549755813888) := by simp only [q11EdgeS005G037082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (77684784825 : Int) * (77684784825 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (6034925793306550280625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G037082E0AtanDown * q11EdgeS005G037082E0AtanDown) = N3.frac (6034925793306550280625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082E0AtanDown ^ 2) = (q11EdgeS005G037082E0AtanDown * q11EdgeS005G037082E0AtanDown) := pow_two q11EdgeS005G037082E0AtanDown
  have hBridge8 : (q11EdgeS005G037082E0AtanDown ^ 2) = N3.frac (6034925793306550280625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G037082E0AtanDown ^ 2)) = N3.frac (-6034925793306550280625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6034925793306550280625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G037082E0AtanH4 = N3.frac (3270231671800471277916359) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_53cdbdecbbe72748
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G037082E0AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G037082E0AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-6034925793306550280625 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-6034925793306550280625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G037082E0AtanDown ^ 2)) * q11EdgeS005G037082E0AtanH5) = N3.frac (-6034925793306550280625) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-6034925793306550280625 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3270231671800471277916359 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G037082E0AtanDown ^ 2)) * q11EdgeS005G037082E0AtanH5)) = N3.frac (3270231671800471277916359) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3270231671800471277916359 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3270231671800471277916359 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G037082E0AtanDown ^ 2)) * q11EdgeS005G037082E0AtanH5)) = q11EdgeS005G037082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G037082E0AtanDown ^ 2) 4 1 q11EdgeS005G037082E0AtanH5 q11EdgeS005G037082E0AtanH4 q11EdgeS005G037082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_58289127732f00c7 : q11EdgeS005G037082E0AtanH3 = N3.frac (989432460302367238808425975251888865511553877671) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G037082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082E0AtanH3_exact : hsum (-q11EdgeS005G037082E0AtanDown ^ 2) 3 3 = q11EdgeS005G037082E0AtanH3 := by
  have hBridge1 : q11EdgeS005G037082E0AtanDown = N3.frac (77684784825) (549755813888) := by simp only [q11EdgeS005G037082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (77684784825 : Int) * (77684784825 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (6034925793306550280625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G037082E0AtanDown * q11EdgeS005G037082E0AtanDown) = N3.frac (6034925793306550280625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082E0AtanDown ^ 2) = (q11EdgeS005G037082E0AtanDown * q11EdgeS005G037082E0AtanDown) := pow_two q11EdgeS005G037082E0AtanDown
  have hBridge8 : (q11EdgeS005G037082E0AtanDown ^ 2) = N3.frac (6034925793306550280625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G037082E0AtanDown ^ 2)) = N3.frac (-6034925793306550280625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6034925793306550280625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G037082E0AtanH3 = N3.frac (989432460302367238808425975251888865511553877671) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_58289127732f00c7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G037082E0AtanH4 = N3.frac (3270231671800471277916359) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_53cdbdecbbe72748
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-6034925793306550280625 : Int) * (3270231671800471277916359 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-2192845051804073922372478177222244357414249375 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G037082E0AtanDown ^ 2)) * q11EdgeS005G037082E0AtanH4) = N3.frac (-2192845051804073922372478177222244357414249375) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-2192845051804073922372478177222244357414249375 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (989432460302367238808425975251888865511553877671 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G037082E0AtanDown ^ 2)) * q11EdgeS005G037082E0AtanH4)) = N3.frac (989432460302367238808425975251888865511553877671) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (989432460302367238808425975251888865511553877671 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (989432460302367238808425975251888865511553877671 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G037082E0AtanDown ^ 2)) * q11EdgeS005G037082E0AtanH4)) = q11EdgeS005G037082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G037082E0AtanDown ^ 2) 3 2 q11EdgeS005G037082E0AtanH4 q11EdgeS005G037082E0AtanH3 q11EdgeS005G037082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_84f0af4de8fc23bb : q11EdgeS005G037082E0AtanH2 = N3.frac (2095882117434426069395863128815387173556075611065230237022643201073061293) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G037082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082E0AtanH2_exact : hsum (-q11EdgeS005G037082E0AtanDown ^ 2) 2 4 = q11EdgeS005G037082E0AtanH2 := by
  have hBridge1 : q11EdgeS005G037082E0AtanDown = N3.frac (77684784825) (549755813888) := by simp only [q11EdgeS005G037082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (77684784825 : Int) * (77684784825 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (6034925793306550280625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G037082E0AtanDown * q11EdgeS005G037082E0AtanDown) = N3.frac (6034925793306550280625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082E0AtanDown ^ 2) = (q11EdgeS005G037082E0AtanDown * q11EdgeS005G037082E0AtanDown) := pow_two q11EdgeS005G037082E0AtanDown
  have hBridge8 : (q11EdgeS005G037082E0AtanDown ^ 2) = N3.frac (6034925793306550280625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G037082E0AtanDown ^ 2)) = N3.frac (-6034925793306550280625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6034925793306550280625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G037082E0AtanH2 = N3.frac (2095882117434426069395863128815387173556075611065230237022643201073061293) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_84f0af4de8fc23bb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G037082E0AtanH3 = N3.frac (989432460302367238808425975251888865511553877671) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_58289127732f00c7
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-6034925793306550280625 : Int) * (989432460302367238808425975251888865511553877671 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-5971151475413515426808335353187333159773190472649764393482851971424375 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G037082E0AtanDown ^ 2)) * q11EdgeS005G037082E0AtanH3) = N3.frac (-5971151475413515426808335353187333159773190472649764393482851971424375) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-5971151475413515426808335353187333159773190472649764393482851971424375 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2095882117434426069395863128815387173556075611065230237022643201073061293 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G037082E0AtanDown ^ 2)) * q11EdgeS005G037082E0AtanH3)) = N3.frac (2095882117434426069395863128815387173556075611065230237022643201073061293) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2095882117434426069395863128815387173556075611065230237022643201073061293 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2095882117434426069395863128815387173556075611065230237022643201073061293 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G037082E0AtanDown ^ 2)) * q11EdgeS005G037082E0AtanH3)) = q11EdgeS005G037082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G037082E0AtanDown ^ 2) 2 3 q11EdgeS005G037082E0AtanH3 q11EdgeS005G037082E0AtanH2 q11EdgeS005G037082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_13cc87fe67bffcb6 : q11EdgeS005G037082E0AtanH1 = N3.frac (634875754817945256046214535654693729477148294195718505128251278004658169247539995082895880002517) (((231 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G037082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082E0AtanH1_exact : hsum (-q11EdgeS005G037082E0AtanDown ^ 2) 1 5 = q11EdgeS005G037082E0AtanH1 := by
  have hBridge1 : q11EdgeS005G037082E0AtanDown = N3.frac (77684784825) (549755813888) := by simp only [q11EdgeS005G037082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (77684784825 : Int) * (77684784825 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (6034925793306550280625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G037082E0AtanDown * q11EdgeS005G037082E0AtanDown) = N3.frac (6034925793306550280625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082E0AtanDown ^ 2) = (q11EdgeS005G037082E0AtanDown * q11EdgeS005G037082E0AtanDown) := pow_two q11EdgeS005G037082E0AtanDown
  have hBridge8 : (q11EdgeS005G037082E0AtanDown ^ 2) = N3.frac (6034925793306550280625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G037082E0AtanDown ^ 2)) = N3.frac (-6034925793306550280625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6034925793306550280625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G037082E0AtanH1 = N3.frac (634875754817945256046214535654693729477148294195718505128251278004658169247539995082895880002517) (((231 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_13cc87fe67bffcb6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G037082E0AtanH2 = N3.frac (2095882117434426069395863128815387173556075611065230237022643201073061293) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_84f0af4de8fc23bb
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((77 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-6034925793306550280625 : Int) * (2095882117434426069395863128815387173556075611065230237022643201073061293 : Int) * (((77 * 2 ^ 312 : Nat) : Int) : Int) = (-2529698610046993224721028968038955831065475139789486944127443532706285882472765117899395069625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G037082E0AtanDown ^ 2)) * q11EdgeS005G037082E0AtanH2) = N3.frac (-2529698610046993224721028968038955831065475139789486944127443532706285882472765117899395069625) (((77 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 312 : Nat) : Int) + (-2529698610046993224721028968038955831065475139789486944127443532706285882472765117899395069625 : Int) * 3) * (((231 * 2 ^ 312 : Nat) : Int) : Int) = (634875754817945256046214535654693729477148294195718505128251278004658169247539995082895880002517 : Int) * 3 * ((77 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G037082E0AtanDown ^ 2)) * q11EdgeS005G037082E0AtanH2)) = N3.frac (634875754817945256046214535654693729477148294195718505128251278004658169247539995082895880002517) (((231 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt31 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt32 : (634875754817945256046214535654693729477148294195718505128251278004658169247539995082895880002517 : Int) * ((231 * 2 ^ 312 : Nat) : Int) = (634875754817945256046214535654693729477148294195718505128251278004658169247539995082895880002517 : Int) * ((231 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G037082E0AtanDown ^ 2)) * q11EdgeS005G037082E0AtanH2)) = q11EdgeS005G037082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G037082E0AtanDown ^ 2) 1 4 q11EdgeS005G037082E0AtanH2 q11EdgeS005G037082E0AtanH1 q11EdgeS005G037082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_e34cc99fce5f71d0 : q11EdgeS005G037082E0AtanH0 = N3.frac (192895943846400065829518863241754100873629319432987940699357081903777551526395593436394539554091465744437259765546544873) (((77 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G037082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082E0AtanH0_exact : hsum (-q11EdgeS005G037082E0AtanDown ^ 2) 0 6 = q11EdgeS005G037082E0AtanH0 := by
  have hBridge1 : q11EdgeS005G037082E0AtanDown = N3.frac (77684784825) (549755813888) := by simp only [q11EdgeS005G037082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (77684784825 : Int) * (77684784825 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (6034925793306550280625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G037082E0AtanDown * q11EdgeS005G037082E0AtanDown) = N3.frac (6034925793306550280625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082E0AtanDown ^ 2) = (q11EdgeS005G037082E0AtanDown * q11EdgeS005G037082E0AtanDown) := pow_two q11EdgeS005G037082E0AtanDown
  have hBridge8 : (q11EdgeS005G037082E0AtanDown ^ 2) = N3.frac (6034925793306550280625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G037082E0AtanDown ^ 2)) = N3.frac (-6034925793306550280625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6034925793306550280625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G037082E0AtanH0 = N3.frac (192895943846400065829518863241754100873629319432987940699357081903777551526395593436394539554091465744437259765546544873) (((77 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_e34cc99fce5f71d0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G037082E0AtanH1 = N3.frac (634875754817945256046214535654693729477148294195718505128251278004658169247539995082895880002517) (((231 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_13cc87fe67bffcb6
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt22 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-6034925793306550280625 : Int) * (634875754817945256046214535654693729477148294195718505128251278004658169247539995082895880002517 : Int) * (((77 * 2 ^ 390 : Nat) : Int) : Int) = (-1277142689431927728592246371753627957803635691865780480292107992345365363542660456654964549981398533457802970685444375 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((231 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G037082E0AtanDown ^ 2)) * q11EdgeS005G037082E0AtanH1) = N3.frac (-1277142689431927728592246371753627957803635691865780480292107992345365363542660456654964549981398533457802970685444375) (((77 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 390 : Nat) : Int) + (-1277142689431927728592246371753627957803635691865780480292107992345365363542660456654964549981398533457802970685444375 : Int) * 1) * (((77 * 2 ^ 390 : Nat) : Int) : Int) = (192895943846400065829518863241754100873629319432987940699357081903777551526395593436394539554091465744437259765546544873 : Int) * 1 * ((77 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G037082E0AtanDown ^ 2)) * q11EdgeS005G037082E0AtanH1)) = N3.frac (192895943846400065829518863241754100873629319432987940699357081903777551526395593436394539554091465744437259765546544873) (((77 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (192895943846400065829518863241754100873629319432987940699357081903777551526395593436394539554091465744437259765546544873 : Int) * ((77 * 2 ^ 390 : Nat) : Int) = (192895943846400065829518863241754100873629319432987940699357081903777551526395593436394539554091465744437259765546544873 : Int) * ((77 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G037082E0AtanDown ^ 2)) * q11EdgeS005G037082E0AtanH1)) = q11EdgeS005G037082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G037082E0AtanDown ^ 2) 0 5 q11EdgeS005G037082E0AtanH1 q11EdgeS005G037082E0AtanH0 q11EdgeS005G037082E0AtanH1_exact hBridge33
theorem q11EdgeS005G037082E0AtanP0_exact : (q11EdgeS005G037082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G037082E0AtanP0 := by
  have hBridge1 : q11EdgeS005G037082E0AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G037082E0AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G037082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_cafd03ac887f9a87 : q11EdgeS005G037082E0AtanP1 = N3.frac (6034925793306550280625) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G037082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082E0AtanP1_exact : (q11EdgeS005G037082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G037082E0AtanP1 := by
  have hBridge1 : q11EdgeS005G037082E0AtanP1 = N3.frac (6034925793306550280625) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_cafd03ac887f9a87
  have hBridge2 : q11EdgeS005G037082E0AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G037082E0AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G037082E0AtanDown = N3.frac (77684784825) (549755813888) := by simp only [q11EdgeS005G037082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (77684784825 : Int) * (77684784825 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (6034925793306550280625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G037082E0AtanDown * q11EdgeS005G037082E0AtanDown) = N3.frac (6034925793306550280625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G037082E0AtanDown ^ 2) = (q11EdgeS005G037082E0AtanDown * q11EdgeS005G037082E0AtanDown) := pow_two q11EdgeS005G037082E0AtanDown
  have hBridge10 : (q11EdgeS005G037082E0AtanDown ^ 2) = N3.frac (6034925793306550280625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (6034925793306550280625 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (6034925793306550280625 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G037082E0AtanP0 * (q11EdgeS005G037082E0AtanDown ^ 2)) = N3.frac (6034925793306550280625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6034925793306550280625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (6034925793306550280625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G037082E0AtanP0 * (q11EdgeS005G037082E0AtanDown ^ 2)) = q11EdgeS005G037082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G037082E0AtanDown ^ 2) 0 q11EdgeS005G037082E0AtanP0 q11EdgeS005G037082E0AtanP1 q11EdgeS005G037082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_43a6c7c8aa17a71c : q11EdgeS005G037082E0AtanP2 = N3.frac (36420329330716695239884374395801266250390625) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G037082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082E0AtanP2_exact : (q11EdgeS005G037082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G037082E0AtanP2 := by
  have hBridge1 : q11EdgeS005G037082E0AtanP2 = N3.frac (36420329330716695239884374395801266250390625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_43a6c7c8aa17a71c
  have hBridge2 : q11EdgeS005G037082E0AtanP1 = N3.frac (6034925793306550280625) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_cafd03ac887f9a87
  have hBridge3 : q11EdgeS005G037082E0AtanDown = N3.frac (77684784825) (549755813888) := by simp only [q11EdgeS005G037082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (77684784825 : Int) * (77684784825 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (6034925793306550280625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G037082E0AtanDown * q11EdgeS005G037082E0AtanDown) = N3.frac (6034925793306550280625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G037082E0AtanDown ^ 2) = (q11EdgeS005G037082E0AtanDown * q11EdgeS005G037082E0AtanDown) := pow_two q11EdgeS005G037082E0AtanDown
  have hBridge10 : (q11EdgeS005G037082E0AtanDown ^ 2) = N3.frac (6034925793306550280625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6034925793306550280625 : Int) * (6034925793306550280625 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (36420329330716695239884374395801266250390625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G037082E0AtanP1 * (q11EdgeS005G037082E0AtanDown ^ 2)) = N3.frac (36420329330716695239884374395801266250390625) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (36420329330716695239884374395801266250390625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (36420329330716695239884374395801266250390625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G037082E0AtanP1 * (q11EdgeS005G037082E0AtanDown ^ 2)) = q11EdgeS005G037082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G037082E0AtanDown ^ 2) 1 q11EdgeS005G037082E0AtanP1 q11EdgeS005G037082E0AtanP2 q11EdgeS005G037082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_2f8861dc8e579550 : q11EdgeS005G037082E0AtanP3 = N3.frac (219793984878661273455684654737049009260128222128678212609619140625) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G037082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082E0AtanP3_exact : (q11EdgeS005G037082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G037082E0AtanP3 := by
  have hBridge1 : q11EdgeS005G037082E0AtanP3 = N3.frac (219793984878661273455684654737049009260128222128678212609619140625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_2f8861dc8e579550
  have hBridge2 : q11EdgeS005G037082E0AtanP2 = N3.frac (36420329330716695239884374395801266250390625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_43a6c7c8aa17a71c
  have hBridge3 : q11EdgeS005G037082E0AtanDown = N3.frac (77684784825) (549755813888) := by simp only [q11EdgeS005G037082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (77684784825 : Int) * (77684784825 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (6034925793306550280625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G037082E0AtanDown * q11EdgeS005G037082E0AtanDown) = N3.frac (6034925793306550280625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G037082E0AtanDown ^ 2) = (q11EdgeS005G037082E0AtanDown * q11EdgeS005G037082E0AtanDown) := pow_two q11EdgeS005G037082E0AtanDown
  have hBridge10 : (q11EdgeS005G037082E0AtanDown ^ 2) = N3.frac (6034925793306550280625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (36420329330716695239884374395801266250390625 : Int) * (6034925793306550280625 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (219793984878661273455684654737049009260128222128678212609619140625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G037082E0AtanP2 * (q11EdgeS005G037082E0AtanDown ^ 2)) = N3.frac (219793984878661273455684654737049009260128222128678212609619140625) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (219793984878661273455684654737049009260128222128678212609619140625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (219793984878661273455684654737049009260128222128678212609619140625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G037082E0AtanP2 * (q11EdgeS005G037082E0AtanDown ^ 2)) = q11EdgeS005G037082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G037082E0AtanDown ^ 2) 2 q11EdgeS005G037082E0AtanP2 q11EdgeS005G037082E0AtanP3 q11EdgeS005G037082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_e39687f9621103c3 : q11EdgeS005G037082E0AtanP4 = N3.frac (1326440388557862802232178185299076693100192263584664040391957032600108801757965087890625) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G037082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082E0AtanP4_exact : (q11EdgeS005G037082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G037082E0AtanP4 := by
  have hBridge1 : q11EdgeS005G037082E0AtanP4 = N3.frac (1326440388557862802232178185299076693100192263584664040391957032600108801757965087890625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_e39687f9621103c3
  have hBridge2 : q11EdgeS005G037082E0AtanP3 = N3.frac (219793984878661273455684654737049009260128222128678212609619140625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_2f8861dc8e579550
  have hBridge3 : q11EdgeS005G037082E0AtanDown = N3.frac (77684784825) (549755813888) := by simp only [q11EdgeS005G037082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (77684784825 : Int) * (77684784825 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (6034925793306550280625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G037082E0AtanDown * q11EdgeS005G037082E0AtanDown) = N3.frac (6034925793306550280625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G037082E0AtanDown ^ 2) = (q11EdgeS005G037082E0AtanDown * q11EdgeS005G037082E0AtanDown) := pow_two q11EdgeS005G037082E0AtanDown
  have hBridge10 : (q11EdgeS005G037082E0AtanDown ^ 2) = N3.frac (6034925793306550280625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (219793984878661273455684654737049009260128222128678212609619140625 : Int) * (6034925793306550280625 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (1326440388557862802232178185299076693100192263584664040391957032600108801757965087890625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G037082E0AtanP3 * (q11EdgeS005G037082E0AtanDown ^ 2)) = N3.frac (1326440388557862802232178185299076693100192263584664040391957032600108801757965087890625) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1326440388557862802232178185299076693100192263584664040391957032600108801757965087890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (1326440388557862802232178185299076693100192263584664040391957032600108801757965087890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G037082E0AtanP3 * (q11EdgeS005G037082E0AtanDown ^ 2)) = q11EdgeS005G037082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G037082E0AtanDown ^ 2) 3 q11EdgeS005G037082E0AtanP3 q11EdgeS005G037082E0AtanP4 q11EdgeS005G037082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_5d479b01d20d3415 : q11EdgeS005G037082E0AtanP5 = N3.frac (8004969314191408971490976986107854453383930634589404596244348055814639225671972878689081466412448883056640625) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G037082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082E0AtanP5_exact : (q11EdgeS005G037082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G037082E0AtanP5 := by
  have hBridge1 : q11EdgeS005G037082E0AtanP5 = N3.frac (8004969314191408971490976986107854453383930634589404596244348055814639225671972878689081466412448883056640625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_5d479b01d20d3415
  have hBridge2 : q11EdgeS005G037082E0AtanP4 = N3.frac (1326440388557862802232178185299076693100192263584664040391957032600108801757965087890625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_e39687f9621103c3
  have hBridge3 : q11EdgeS005G037082E0AtanDown = N3.frac (77684784825) (549755813888) := by simp only [q11EdgeS005G037082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (77684784825 : Int) * (77684784825 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (6034925793306550280625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G037082E0AtanDown * q11EdgeS005G037082E0AtanDown) = N3.frac (6034925793306550280625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G037082E0AtanDown ^ 2) = (q11EdgeS005G037082E0AtanDown * q11EdgeS005G037082E0AtanDown) := pow_two q11EdgeS005G037082E0AtanDown
  have hBridge10 : (q11EdgeS005G037082E0AtanDown ^ 2) = N3.frac (6034925793306550280625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1326440388557862802232178185299076693100192263584664040391957032600108801757965087890625 : Int) * (6034925793306550280625 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (8004969314191408971490976986107854453383930634589404596244348055814639225671972878689081466412448883056640625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G037082E0AtanP4 * (q11EdgeS005G037082E0AtanDown ^ 2)) = N3.frac (8004969314191408971490976986107854453383930634589404596244348055814639225671972878689081466412448883056640625) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8004969314191408971490976986107854453383930634589404596244348055814639225671972878689081466412448883056640625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (8004969314191408971490976986107854453383930634589404596244348055814639225671972878689081466412448883056640625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G037082E0AtanP4 * (q11EdgeS005G037082E0AtanDown ^ 2)) = q11EdgeS005G037082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G037082E0AtanDown ^ 2) 4 q11EdgeS005G037082E0AtanP4 q11EdgeS005G037082E0AtanP5 q11EdgeS005G037082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_98e822884ea0e15f : q11EdgeS005G037082E0AtanP6 = N3.frac (48309395788841180530722388895406395140363378627607955679286683323135539607577487700410073759290277946304783904838621616363525390625) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G037082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082E0AtanP6_exact : (q11EdgeS005G037082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G037082E0AtanP6 := by
  have hBridge1 : q11EdgeS005G037082E0AtanP6 = N3.frac (48309395788841180530722388895406395140363378627607955679286683323135539607577487700410073759290277946304783904838621616363525390625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_98e822884ea0e15f
  have hBridge2 : q11EdgeS005G037082E0AtanP5 = N3.frac (8004969314191408971490976986107854453383930634589404596244348055814639225671972878689081466412448883056640625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_5d479b01d20d3415
  have hBridge3 : q11EdgeS005G037082E0AtanDown = N3.frac (77684784825) (549755813888) := by simp only [q11EdgeS005G037082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (77684784825 : Int) * (77684784825 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (6034925793306550280625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G037082E0AtanDown * q11EdgeS005G037082E0AtanDown) = N3.frac (6034925793306550280625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G037082E0AtanDown ^ 2) = (q11EdgeS005G037082E0AtanDown * q11EdgeS005G037082E0AtanDown) := pow_two q11EdgeS005G037082E0AtanDown
  have hBridge10 : (q11EdgeS005G037082E0AtanDown ^ 2) = N3.frac (6034925793306550280625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8004969314191408971490976986107854453383930634589404596244348055814639225671972878689081466412448883056640625 : Int) * (6034925793306550280625 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (48309395788841180530722388895406395140363378627607955679286683323135539607577487700410073759290277946304783904838621616363525390625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G037082E0AtanP5 * (q11EdgeS005G037082E0AtanDown ^ 2)) = N3.frac (48309395788841180530722388895406395140363378627607955679286683323135539607577487700410073759290277946304783904838621616363525390625) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (48309395788841180530722388895406395140363378627607955679286683323135539607577487700410073759290277946304783904838621616363525390625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (48309395788841180530722388895406395140363378627607955679286683323135539607577487700410073759290277946304783904838621616363525390625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G037082E0AtanP5 * (q11EdgeS005G037082E0AtanDown ^ 2)) = q11EdgeS005G037082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G037082E0AtanDown ^ 2) 5 q11EdgeS005G037082E0AtanP5 q11EdgeS005G037082E0AtanP6 q11EdgeS005G037082E0AtanP5_exact hBridge19
def q11EdgeS005G037082E0AtanSeries : QI := ⟨((58876512465937680441286430330130648761106268120863304314741405764498073210396049071457385724277240457166248979202261618625755139646118800986893722914982075 : Rat) / (1001 * 2 ^ 507)), ((58876512466897081707790819760535139770381884974852653868488492495874266502208253953718507290886655212031401258529105427007977913503418509212941095179581253 : Rat) / (1001 * 2 ^ 507))⟩
def q11EdgeS005G037082E0AtanShifted : QI := ⟨((156769389027131550438108746374455466802803348793287466455951438320722403856419817281658760329860638550501802510002232009329953652803238467069199477033694121085179387770103 : Rat) / (477313995361328125 * 2 ^ 507)), ((156769389027589028611805170106360930915465028453829227939106832228007902998665644021290672083360219361159893058382309970407477639105230752322875109945047414332944393636617 : Rat) / (477313995361328125 * 2 ^ 507))⟩
def q11EdgeS005G037082E0AtanPositive : QI := ⟨((157376837351269707960093818444330779926134266439995730799605493166314703801799601917953657719426881217815215801180584647786820530650250142413232908428093646640972160890103 : Rat) / (477313995361328125 * 2 ^ 507)), ((157376837351727186134790200671873462670352099325184839313818278030658646503088633814892768548305209351910242800493960357066260279529051397112778436909036563438048035932937 : Rat) / (477313995361328125 * 2 ^ 507))⟩
def q11EdgeS005G037082E0AtanValue : QI := ⟨((-865224223635 : Rat) / 1099511627776), ((-865224223631 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_897c2d710b458dcc : q11EdgeS005G037082E0AtanSeries.lo = N3.frac (58876512465937680441286430330130648761106268120863304314741405764498073210396049071457385724277240457166248979202261618625755139646118800986893722914982075) (((1001 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G037082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_92186193411110a2 : q11EdgeS005G037082E0AtanSeries.hi = N3.frac (58876512466897081707790819760535139770381884974852653868488492495874266502208253953718507290886655212031401258529105427007977913503418509212941095179581253) (((1001 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G037082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082E0AtanSeries_exact : atser q11EdgeS005G037082E0AtanRatio = q11EdgeS005G037082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G037082E0AtanRatio q11EdgeS005G037082E0AtanDown q11EdgeS005G037082E0AtanUp q11EdgeS005G037082E0AtanH0 q11EdgeS005G037082E0AtanP6 q11EdgeS005G037082E0AtanSeries
    q11EdgeS005G037082E0AtanDown_exact q11EdgeS005G037082E0AtanUp_exact q11EdgeS005G037082E0AtanH0_exact q11EdgeS005G037082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G037082E0AtanDown = N3.frac (77684784825) (549755813888) := by simp only [q11EdgeS005G037082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G037082E0AtanUp = N3.frac (155369569651) (1099511627776) := by simp only [q11EdgeS005G037082E0AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G037082E0AtanH0 = N3.frac (192895943846400065829518863241754100873629319432987940699357081903777551526395593436394539554091465744437259765546544873) (((77 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_e34cc99fce5f71d0
  have hBridge7 : q11EdgeS005G037082E0AtanP6 = N3.frac (48309395788841180530722388895406395140363378627607955679286683323135539607577487700410073759290277946304783904838621616363525390625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_98e822884ea0e15f
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 549755813888 ≤ (77684784825 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G037082E0AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : (((77 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt15 : (77684784825 : Int) * (192895943846400065829518863241754100873629319432987940699357081903777551526395593436394539554091465744437259765546544873 : Int) * (((77 * 2 ^ 429 : Nat) : Int) : Int) = (14985079891322871964832008024214269281929238196962859180049414923534860444993391983934492129064546964725466965599113286981211952225 : Int) * 549755813888 * ((77 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G037082E0AtanDown * q11EdgeS005G037082E0AtanH0) = N3.frac (14985079891322871964832008024214269281929238196962859180049414923534860444993391983934492129064546964725466965599113286981211952225) (((77 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (77684784825 : Int) * (48309395788841180530722388895406395140363378627607955679286683323135539607577487700410073759290277946304783904838621616363525390625 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (3752905016881888245628148083149615237408054740995727841403522703445700338724922071520440644252844086973130041515511596616794168949127197265625 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G037082E0AtanDown * q11EdgeS005G037082E0AtanP6) = N3.frac (3752905016881888245628148083149615237408054740995727841403522703445700338724922071520440644252844086973130041515511596616794168949127197265625) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (3752905016881888245628148083149615237408054740995727841403522703445700338724922071520440644252844086973130041515511596616794168949127197265625 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (3752905016881888245628148083149615237408054740995727841403522703445700338724922071520440644252844086973130041515511596616794168949127197265625 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G037082E0AtanDown * q11EdgeS005G037082E0AtanP6) / (13 : Rat)) = N3.frac (3752905016881888245628148083149615237408054740995727841403522703445700338724922071520440644252844086973130041515511596616794168949127197265625) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((77 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : ((14985079891322871964832008024214269281929238196962859180049414923534860444993391983934492129064546964725466965599113286981211952225 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (3752905016881888245628148083149615237408054740995727841403522703445700338724922071520440644252844086973130041515511596616794168949127197265625 : Int) * ((77 * 2 ^ 429 : Nat) : Int)) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (58876512465937680441286430330130648761106268120863304314741405764498073210396049071457385724277240457166248979202261618625755139646118800986893722914982075 : Int) * ((77 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G037082E0AtanDown * q11EdgeS005G037082E0AtanH0) - ((q11EdgeS005G037082E0AtanDown * q11EdgeS005G037082E0AtanP6) / (13 : Rat))) = N3.frac (58876512465937680441286430330130648761106268120863304314741405764498073210396049071457385724277240457166248979202261618625755139646118800986893722914982075) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((77 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt37 : ((14985079891322871964832008024214269281929238196962859180049414923534860444993391983934492129064546964725466965599113286981211952225 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (3752905016881888245628148083149615237408054740995727841403522703445700338724922071520440644252844086973130041515511596616794168949127197265625 : Int) * ((77 * 2 ^ 429 : Nat) : Int)) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (58876512466515627813886241119957383565911308867424144744854747852074215706726686923621023723291388316381186968596123645019143925525105103005059311293888325 : Int) * ((77 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G037082E0AtanDown * q11EdgeS005G037082E0AtanH0) + ((q11EdgeS005G037082E0AtanDown * q11EdgeS005G037082E0AtanP6) / (13 : Rat))) = N3.frac (58876512466515627813886241119957383565911308867424144744854747852074215706726686923621023723291388316381186968596123645019143925525105103005059311293888325) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((155369569651 : Int) * 549755813888 - (77684784825 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge43 : (q11EdgeS005G037082E0AtanUp - q11EdgeS005G037082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt47 : ((58876512466515627813886241119957383565911308867424144744854747852074215706726686923621023723291388316381186968596123645019143925525105103005059311293888325 : Int) * 1099511627776 + (1 : Int) * ((1001 * 2 ^ 507 : Nat) : Int)) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (58876512466897081707790819760535139770381884974852653868488492495874266502208253953718507290886655212031401258529105427007977913503418509212941095179581253 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G037082E0AtanDown * q11EdgeS005G037082E0AtanH0) + ((q11EdgeS005G037082E0AtanDown * q11EdgeS005G037082E0AtanP6) / (13 : Rat))) + (q11EdgeS005G037082E0AtanUp - q11EdgeS005G037082E0AtanDown)) = N3.frac (58876512466897081707790819760535139770381884974852653868488492495874266502208253953718507290886655212031401258529105427007977913503418509212941095179581253) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G037082E0AtanSeries.lo = N3.frac (58876512465937680441286430330130648761106268120863304314741405764498073210396049071457385724277240457166248979202261618625755139646118800986893722914982075) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_897c2d710b458dcc
  have hBridge52 : q11EdgeS005G037082E0AtanSeries.hi = N3.frac (58876512466897081707790819760535139770381884974852653868488492495874266502208253953718507290886655212031401258529105427007977913503418509212941095179581253) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_92186193411110a2
  have hInt53 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt54 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt55 : (58876512465937680441286430330130648761106268120863304314741405764498073210396049071457385724277240457166248979202261618625755139646118800986893722914982075 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) = (58876512465937680441286430330130648761106268120863304314741405764498073210396049071457385724277240457166248979202261618625755139646118800986893722914982075 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G037082E0AtanDown * q11EdgeS005G037082E0AtanH0) - ((q11EdgeS005G037082E0AtanDown * q11EdgeS005G037082E0AtanP6) / (13 : Rat))) = q11EdgeS005G037082E0AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt58 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt59 : (58876512466897081707790819760535139770381884974852653868488492495874266502208253953718507290886655212031401258529105427007977913503418509212941095179581253 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) = (58876512466897081707790819760535139770381884974852653868488492495874266502208253953718507290886655212031401258529105427007977913503418509212941095179581253 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G037082E0AtanDown * q11EdgeS005G037082E0AtanH0) + ((q11EdgeS005G037082E0AtanDown * q11EdgeS005G037082E0AtanP6) / (13 : Rat))) + (q11EdgeS005G037082E0AtanUp - q11EdgeS005G037082E0AtanDown)) = q11EdgeS005G037082E0AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_89c07bbc76311d45 : q11EdgeS005G037082E0AtanShifted.lo = N3.frac (156769389027131550438108746374455466802803348793287466455951438320722403856419817281658760329860638550501802510002232009329953652803238467069199477033694121085179387770103) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G037082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0ece7e25998b3d61 : q11EdgeS005G037082E0AtanShifted.hi = N3.frac (156769389027589028611805170106360930915465028453829227939106832228007902998665644021290672083360219361159893058382309970407477639105230752322875109945047414332944393636617) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G037082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082E0AtanShifted_exact : atanS q11EdgeS005G037082E0AtanReduced = q11EdgeS005G037082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G037082E0AtanReduced q11EdgeS005G037082E0AtanRatio q11EdgeS005G037082E0AtanIndex q11EdgeS005G037082E0AtanSeries q11EdgeS005G037082E0AtanShifted
    q11EdgeS005G037082E0AtanIndex_exact q11EdgeS005G037082E0AtanRatio_exact q11EdgeS005G037082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G037082E0AtanSeries.lo = N3.frac (58876512465937680441286430330130648761106268120863304314741405764498073210396049071457385724277240457166248979202261618625755139646118800986893722914982075) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_897c2d710b458dcc
  have hBridge9 : q11EdgeS005G037082E0AtanSeries.hi = N3.frac (58876512466897081707790819760535139770381884974852653868488492495874266502208253953718507290886655212031401258529105427007977913503418509212941095179581253) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_92186193411110a2
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt12 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((643501108793284386802 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) + (58876512465937680441286430330130648761106268120863304314741405764498073210396049071457385724277240457166248979202261618625755139646118800986893722914982075 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (156769389027131550438108746374455466802803348793287466455951438320722403856419817281658760329860638550501802510002232009329953652803238467069199477033694121085179387770103 : Int) * 1000000000000000000000 * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS005G037082E0AtanSeries.lo) = N3.frac (156769389027131550438108746374455466802803348793287466455951438320722403856419817281658760329860638550501802510002232009329953652803238467069199477033694121085179387770103) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt17 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((643501108793284386803 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) + (58876512466897081707790819760535139770381884974852653868488492495874266502208253953718507290886655212031401258529105427007977913503418509212941095179581253 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (156769389027589028611805170106360930915465028453829227939106832228007902998665644021290672083360219361159893058382309970407477639105230752322875109945047414332944393636617 : Int) * 1000000000000000000000 * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS005G037082E0AtanSeries.hi) = N3.frac (156769389027589028611805170106360930915465028453829227939106832228007902998665644021290672083360219361159893058382309970407477639105230752322875109945047414332944393636617) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G037082E0AtanShifted.lo = N3.frac (156769389027131550438108746374455466802803348793287466455951438320722403856419817281658760329860638550501802510002232009329953652803238467069199477033694121085179387770103) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_89c07bbc76311d45
  have hBridge21 : q11EdgeS005G037082E0AtanShifted.hi = N3.frac (156769389027589028611805170106360930915465028453829227939106832228007902998665644021290672083360219361159893058382309970407477639105230752322875109945047414332944393636617) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0ece7e25998b3d61
  have hInt22 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (156769389027131550438108746374455466802803348793287466455951438320722403856419817281658760329860638550501802510002232009329953652803238467069199477033694121085179387770103 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (156769389027131550438108746374455466802803348793287466455951438320722403856419817281658760329860638550501802510002232009329953652803238467069199477033694121085179387770103 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS005G037082E0AtanSeries.lo) = q11EdgeS005G037082E0AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (156769389027589028611805170106360930915465028453829227939106832228007902998665644021290672083360219361159893058382309970407477639105230752322875109945047414332944393636617 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (156769389027589028611805170106360930915465028453829227939106832228007902998665644021290672083360219361159893058382309970407477639105230752322875109945047414332944393636617 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS005G037082E0AtanSeries.hi) = q11EdgeS005G037082E0AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G037082E0AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_0c777a1fc65ee46b : q11EdgeS005G037082E0AtanPositive.lo = N3.frac (157376837351269707960093818444330779926134266439995730799605493166314703801799601917953657719426881217815215801180584647786820530650250142413232908428093646640972160890103) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G037082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d993cf329c446bdf : q11EdgeS005G037082E0AtanPositive.hi = N3.frac (157376837351727186134790200671873462670352099325184839313818278030658646503088633814892768548305209351910242800493960357066260279529051397112778436909036563438048035932937) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G037082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082E0AtanPositive_exact : atanP q11EdgeS005G037082E0AtanMagnitude = q11EdgeS005G037082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G037082E0AtanMagnitude q11EdgeS005G037082E0AtanReduced q11EdgeS005G037082E0AtanShifted q11EdgeS005G037082E0AtanPositive
    q11EdgeS005G037082E0AtanReduced_exact q11EdgeS005G037082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G037082E0AtanMagnitude = N3.frac (116836676303473390351) (116482338213750000000) := by simp only [q11EdgeS005G037082E0AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (116482338213750000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 116482338213750000000 < (116836676303473390351 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G037082E0AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G037082E0AtanShifted.lo = N3.frac (156769389027131550438108746374455466802803348793287466455951438320722403856419817281658760329860638550501802510002232009329953652803238467069199477033694121085179387770103) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_89c07bbc76311d45
  have hBridge24 : q11EdgeS005G037082E0AtanShifted.hi = N3.frac (156769389027589028611805170106360930915465028453829227939106832228007902998665644021290672083360219361159893058382309970407477639105230752322875109945047414332944393636617) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0ece7e25998b3d61
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) - (156769389027589028611805170106360930915465028453829227939106832228007902998665644021290672083360219361159893058382309970407477639105230752322875109945047414332944393636617 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (157376837351269707960093818444330779926134266439995730799605493166314703801799601917953657719426881217815215801180584647786820530650250142413232908428093646640972160890103 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G037082E0AtanShifted.hi) = N3.frac (157376837351269707960093818444330779926134266439995730799605493166314703801799601917953657719426881217815215801180584647786820530650250142413232908428093646640972160890103) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) - (156769389027131550438108746374455466802803348793287466455951438320722403856419817281658760329860638550501802510002232009329953652803238467069199477033694121085179387770103 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (157376837351727186134790200671873462670352099325184839313818278030658646503088633814892768548305209351910242800493960357066260279529051397112778436909036563438048035932937 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G037082E0AtanShifted.lo) = N3.frac (157376837351727186134790200671873462670352099325184839313818278030658646503088633814892768548305209351910242800493960357066260279529051397112778436909036563438048035932937) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G037082E0AtanPositive.lo = N3.frac (157376837351269707960093818444330779926134266439995730799605493166314703801799601917953657719426881217815215801180584647786820530650250142413232908428093646640972160890103) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0c777a1fc65ee46b
  have hBridge46 : q11EdgeS005G037082E0AtanPositive.hi = N3.frac (157376837351727186134790200671873462670352099325184839313818278030658646503088633814892768548305209351910242800493960357066260279529051397112778436909036563438048035932937) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d993cf329c446bdf
  have hInt47 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (157376837351269707960093818444330779926134266439995730799605493166314703801799601917953657719426881217815215801180584647786820530650250142413232908428093646640972160890103 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (157376837351269707960093818444330779926134266439995730799605493166314703801799601917953657719426881217815215801180584647786820530650250142413232908428093646640972160890103 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G037082E0AtanShifted.hi) = q11EdgeS005G037082E0AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (157376837351727186134790200671873462670352099325184839313818278030658646503088633814892768548305209351910242800493960357066260279529051397112778436909036563438048035932937 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (157376837351727186134790200671873462670352099325184839313818278030658646503088633814892768548305209351910242800493960357066260279529051397112778436909036563438048035932937 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G037082E0AtanShifted.lo) = q11EdgeS005G037082E0AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G037082E0AtanValue_exact : atanI q11EdgeS005G037082E0AtanArgument = q11EdgeS005G037082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G037082E0AtanArgument q11EdgeS005G037082E0AtanMagnitude q11EdgeS005G037082E0AtanPositive q11EdgeS005G037082E0AtanValue
    q11EdgeS005G037082E0AtanMagnitude_exact q11EdgeS005G037082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G037082E0AtanArgument = N3.frac (-116836676303473390351) (116482338213750000000) := by simp only [q11EdgeS005G037082E0AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (116482338213750000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-116836676303473390351 : Int) * 1 < (0 : Int) * 116482338213750000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G037082E0AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G037082E0AtanPositive.lo = N3.frac (157376837351269707960093818444330779926134266439995730799605493166314703801799601917953657719426881217815215801180584647786820530650250142413232908428093646640972160890103) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0c777a1fc65ee46b
  have hBridge10 : q11EdgeS005G037082E0AtanPositive.hi = N3.frac (157376837351727186134790200671873462670352099325184839313818278030658646503088633814892768548305209351910242800493960357066260279529051397112778436909036563438048035932937) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d993cf329c446bdf
  have hBridge11 : (-q11EdgeS005G037082E0AtanPositive.hi) = N3.frac (-157376837351727186134790200671873462670352099325184839313818278030658646503088633814892768548305209351910242800493960357066260279529051397112778436909036563438048035932937) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (157376837351727186134790200671873462670352099325184839313818278030658646503088633814892768548305209351910242800493960357066260279529051397112778436909036563438048035932937) (((477313995361328125 * 2 ^ 507 : Nat) : Int)))
  have hInt12 : 0 < ((477313995361328125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : (-865224223635 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) ≤ (-157376837351727186134790200671873462670352099325184839313818278030658646503088633814892768548305209351910242800493960357066260279529051397112778436909036563438048035932937 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 150649547650645855535236521634256365819476512911359363279045388173345322494771510880685851079967502419206359846705286449461557880243978653817075354970717079296700357541888 rfl
  have hInt14 : (-157376837351727186134790200671873462670352099325184839313818278030658646503088633814892768548305209351910242800493960357066260279529051397112778436909036563438048035932937 : Int) * 1099511627776 < ((-865224223635 : Int)+1) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 49342151476797870775994123295213040392001678500329348529595643288094492580977953806701439106692047221176792668656507439712421233673946056045098480293282920703299642458111 rfl
  have hBridge15 : (rdn (-q11EdgeS005G037082E0AtanPositive.hi)) = N3.frac (-865224223635) 1099511627776 := root129_rdn_cert (-865224223635 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G037082E0AtanPositive.lo) = N3.frac (-157376837351269707960093818444330779926134266439995730799605493166314703801799601917953657719426881217815215801180584647786820530650250142413232908428093646640972160890103) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (157376837351269707960093818444330779926134266439995730799605493166314703801799601917953657719426881217815215801180584647786820530650250142413232908428093646640972160890103) (((477313995361328125 * 2 ^ 507 : Nat) : Int)))
  have hInt17 : 0 < ((477313995361328125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((-865224223631 : Int)-1) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) < (-157376837351269707960093818444330779926134266439995730799605493166314703801799601917953657719426881217815215801180584647786820530650250142413232908428093646640972160890103 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 53677022800727194185276511458744234706461162724693145278026075609003871726229936236603135488268794179775462739915251120987059032778678351734268892068944724622685421699071 rfl
  have hInt19 : (-157376837351269707960093818444330779926134266439995730799605493166314703801799601917953657719426881217815215801180584647786820530650250142413232908428093646640972160890103 : Int) * 1099511627776 ≤ (-865224223631 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 146314676326716532125954133470725171505017028686995566530614955852435943349519528450784154698390755460607689775446542768186920081139246358127904943195055275377314578300928 rfl
  have hBridge20 : (rup (-q11EdgeS005G037082E0AtanPositive.lo)) = N3.frac (-865224223631) 1099511627776 := root129_rup_cert (-865224223631 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G037082E0AtanValue.lo = N3.frac (-865224223635) (1099511627776) := by simp only [q11EdgeS005G037082E0AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G037082E0AtanValue.hi = N3.frac (-865224223631) (1099511627776) := by simp only [q11EdgeS005G037082E0AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-865224223635 : Int) * 1099511627776 = (-865224223635 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G037082E0AtanPositive.hi)) = q11EdgeS005G037082E0AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-865224223631 : Int) * 1099511627776 = (-865224223631 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G037082E0AtanPositive.lo)) = q11EdgeS005G037082E0AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G037082E0 : EV := ⟨⟨((283237511349 : Rat) / 1099511627776), ((283237511351 : Rat) / 1099511627776)⟩, ⟨((-1777772288297 : Rat) / 1099511627776), ((-1777772288295 : Rat) / 1099511627776)⟩, ⟨((-865224223635 : Rat) / 1099511627776), ((-865224223631 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G037082E0AtU_exact : edge q11EdgeS005G037082E0U q11EdgeS005G037082Y = q11EdgeS005G037082E0 := by
  refine q11Edge082_exact q11EdgeS005G037082E0U q11EdgeS005G037082Y q11EdgeS005G037082E0LogArgument q11EdgeS005G037082E0AtanArgument q11EdgeS005G037082E0LogValue q11EdgeS005G037082E0AtanValue q11EdgeS005G037082E0
    q11EdgeS005G037082E0LogArgument_exact q11EdgeS005G037082E0AtanArgument_exact q11EdgeS005G037082E0LogValue_exact q11EdgeS005G037082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G037082E0U = N3.frac (-116836676303473390351) (831065587905948005000) := by simp only [q11EdgeS005G037082E0U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (-116836676303473390351 : Int) * 1 < (0 : Int) * 831065587905948005000 := by decide +kernel
  have hBridge19 : q11EdgeS005G037082E0U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (166213117581189601 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 166213117581189601 ≤ (23296467642750000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G037082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G037082E0LogValue.lo = N3.frac (-1777772288297) (549755813888) := by simp only [q11EdgeS005G037082E0LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G037082E0LogValue.hi = N3.frac (-1777772288295) (549755813888) := by simp only [q11EdgeS005G037082E0LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (-1777772288297 : Int) * (1099511627776 : Int) = (-1777772288297 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082E0LogValue.lo) = N3.frac (-1777772288297) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (-1777772288295 : Int) * (1099511627776 : Int) = (-1777772288295 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082E0LogValue.hi) = N3.frac (-1777772288295) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G037082E0AtanValue.lo = N3.frac (-865224223635) (1099511627776) := by simp only [q11EdgeS005G037082E0AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G037082E0AtanValue.hi = N3.frac (-865224223631) (1099511627776) := by simp only [q11EdgeS005G037082E0AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((-1777772288295 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-2877283916071 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082E0LogValue.hi) - (1 : Rat)) = N3.frac (-2877283916071) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (831065587905948005000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (913766277347087310169969786880000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-116836676303473390351 : Int) * (-2877283916071 : Int) * (913766277347087310169969786880000 : Int) = (336172289535177725008468505230921 : Int) * 831065587905948005000 * 1099511627776 := by decide +kernel
  have hBridge47 : (q11EdgeS005G037082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082E0LogValue.hi) - (1 : Rat))) = N3.frac (336172289535177725008468505230921) (913766277347087310169969786880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (166213117581189601 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (11422078466838591377124622336 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (23296467642750000 : Int) * (-865224223635 : Int) * (11422078466838591377124622336 : Int) = (-1259791758102266705399765625 : Int) * 166213117581189601 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G037082Y * q11EdgeS005G037082E0AtanValue.lo) = N3.frac (-1259791758102266705399765625) (11422078466838591377124622336) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (913766277347087310169969786880000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (11422078466838591377124622336 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (913766277347087310169969786880000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((336172289535177725008468505230921 : Int) * 11422078466838591377124622336 + (-1259791758102266705399765625 : Int) * 913766277347087310169969786880000) * (913766277347087310169969786880000 : Int) = (235388948886996388576487255230921 : Int) * 913766277347087310169969786880000 * 11422078466838591377124622336 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G037082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS005G037082Y * q11EdgeS005G037082E0AtanValue.lo)) = N3.frac (235388948886996388576487255230921) (913766277347087310169969786880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((-1777772288297 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-2877283916073 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082E0LogValue.lo) - (1 : Rat)) = N3.frac (-2877283916073) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (831065587905948005000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (913766277347087310169969786880000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-116836676303473390351 : Int) * (-2877283916073 : Int) * (913766277347087310169969786880000 : Int) = (336172289535411398361075452011623 : Int) * 831065587905948005000 * 1099511627776 := by decide +kernel
  have hBridge67 : (q11EdgeS005G037082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082E0LogValue.lo) - (1 : Rat))) = N3.frac (336172289535411398361075452011623) (913766277347087310169969786880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (166213117581189601 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (11422078466838591377124622336 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (23296467642750000 : Int) * (-865224223631 : Int) * (11422078466838591377124622336 : Int) = (-1259791758096442588489078125 : Int) * 166213117581189601 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G037082Y * q11EdgeS005G037082E0AtanValue.hi) = N3.frac (-1259791758096442588489078125) (11422078466838591377124622336) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (913766277347087310169969786880000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (11422078466838591377124622336 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (913766277347087310169969786880000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((336172289535411398361075452011623 : Int) * 11422078466838591377124622336 + (-1259791758096442588489078125 : Int) * 913766277347087310169969786880000) * (913766277347087310169969786880000 : Int) = (235388948887695991281949202011623 : Int) * 913766277347087310169969786880000 * 11422078466838591377124622336 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G037082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS005G037082Y * q11EdgeS005G037082E0AtanValue.hi)) = N3.frac (235388948887695991281949202011623) (913766277347087310169969786880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (913766277347087310169969786880000 : Nat) := by decide +kernel
  have hInt79 : (283237511349 : Int) * 913766277347087310169969786880000 ≤ (235388948886996388576487255230921 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (235388948886996388576487255230921 : Int) * 1099511627776 < ((283237511349 : Int)+1) * 913766277347087310169969786880000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G037082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS005G037082Y * q11EdgeS005G037082E0AtanValue.lo))) = N3.frac (283237511349) 1099511627776 := root129_rdn_cert (283237511349 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (913766277347087310169969786880000 : Nat) := by decide +kernel
  have hInt83 : ((283237511351 : Int)-1) * 913766277347087310169969786880000 < (235388948887695991281949202011623 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (235388948887695991281949202011623 : Int) * 1099511627776 ≤ (283237511351 : Int) * 913766277347087310169969786880000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G037082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS005G037082Y * q11EdgeS005G037082E0AtanValue.hi))) = N3.frac (283237511351) 1099511627776 := root129_rup_cert (283237511351 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G037082E0.g.lo = N3.frac (283237511349) (1099511627776) := by simp only [q11EdgeS005G037082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (283237511349 : Int) * 1099511627776 = (283237511349 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G037082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS005G037082Y * q11EdgeS005G037082E0AtanValue.lo))) = q11EdgeS005G037082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G037082E0.g.hi = N3.frac (283237511351) (1099511627776) := by simp only [q11EdgeS005G037082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (283237511351 : Int) * 1099511627776 = (283237511351 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G037082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS005G037082Y * q11EdgeS005G037082E0AtanValue.hi))) = q11EdgeS005G037082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G037082E0.l.lo = N3.frac (-1777772288297) (1099511627776) := by simp only [q11EdgeS005G037082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (-1777772288297 : Int) * 1099511627776 = (-1777772288297 : Int) * 1099511627776 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082E0LogValue.lo) = q11EdgeS005G037082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G037082E0.l.hi = N3.frac (-1777772288295) (1099511627776) := by simp only [q11EdgeS005G037082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (-1777772288295 : Int) * 1099511627776 = (-1777772288295 : Int) * 1099511627776 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082E0LogValue.hi) = q11EdgeS005G037082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G037082E0.a.lo = N3.frac (-865224223635) (1099511627776) := by simp only [q11EdgeS005G037082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-865224223635 : Int) * 1099511627776 = (-865224223635 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G037082E0AtanValue.lo = q11EdgeS005G037082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G037082E0.a.hi = N3.frac (-865224223631) (1099511627776) := by simp only [q11EdgeS005G037082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-865224223631 : Int) * 1099511627776 = (-865224223631 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G037082E0AtanValue.hi = q11EdgeS005G037082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G037082E0_exact : edge (q11EdgeS005G037082X) q11EdgeS005G037082Y = q11EdgeS005G037082E0 := by
  rw [q11EdgeS005G037082E0U_exact]
  exact q11EdgeS005G037082E0AtU_exact

end Li2Lean.P0.Q11Data
end
