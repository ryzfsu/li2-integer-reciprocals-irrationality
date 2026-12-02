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

def q11EdgeS005G037082P08U : Rat := ((-1155668661185908396601 : Rat) / 831065587905948005000)
def q11EdgeS005G037082P08LogArgument : Rat := ((1349138189562972380112320236948754708353201 : Rat) / 690670011401458990954349657763480025000000)
def q11EdgeS005G037082P08AtanArgument : Rat := ((-1155668661185908396601 : Rat) / 116482338213750000000)
theorem q11EdgeS005G037082P08U_exact : q11EdgeS005G037082X - pinnedEdge 8 = q11EdgeS005G037082P08U := by
  have hBridge1 : q11EdgeS005G037082X = N3.frac (-116836676303473390351) (831065587905948005000) := by simp only [q11EdgeS005G037082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (831065587905948005000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (831065587905948005000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((-116836676303473390351 : Int) * 32 - (40 : Int) * 831065587905948005000) * (831065587905948005000 : Int) = (-1155668661185908396601 : Int) * 831065587905948005000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G037082X - pinnedEdge 8) = N3.frac (-1155668661185908396601) (831065587905948005000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G037082P08U = N3.frac (-1155668661185908396601) (831065587905948005000) := by simp only [q11EdgeS005G037082P08U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (831065587905948005000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (831065587905948005000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-1155668661185908396601 : Int) * 831065587905948005000 = (-1155668661185908396601 : Int) * 831065587905948005000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G037082X - pinnedEdge 8) = q11EdgeS005G037082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G037082P08LogArgument_exact : q11EdgeS005G037082P08U ^ 2 + q11EdgeS005G037082Y ^ 2 = q11EdgeS005G037082P08LogArgument := by
  have hBridge1 : q11EdgeS005G037082P08U = N3.frac (-1155668661185908396601) (831065587905948005000) := by simp only [q11EdgeS005G037082P08U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (831065587905948005000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (831065587905948005000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (690670011401458990954349657763480025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-1155668661185908396601 : Int) * (-1155668661185908396601 : Int) * (690670011401458990954349657763480025000000 : Int) = (1335570054447229936571631174448754708353201 : Int) * 831065587905948005000 * 831065587905948005000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G037082P08U * q11EdgeS005G037082P08U) = N3.frac (1335570054447229936571631174448754708353201) (690670011401458990954349657763480025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082P08U ^ 2) = (q11EdgeS005G037082P08U * q11EdgeS005G037082P08U) := pow_two q11EdgeS005G037082P08U
  have hBridge8 : (q11EdgeS005G037082P08U ^ 2) = N3.frac (1335570054447229936571631174448754708353201) (690670011401458990954349657763480025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((1335570054447229936571631174448754708353201 : Int) * 27626800456058359638173986310539201 + (542725404629697741627562500000000 : Int) * 690670011401458990954349657763480025000000) * (690670011401458990954349657763480025000000 : Int) = (1349138189562972380112320236948754708353201 : Int) * 690670011401458990954349657763480025000000 * 27626800456058359638173986310539201 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G037082P08U ^ 2) + (q11EdgeS005G037082Y ^ 2)) = N3.frac (1349138189562972380112320236948754708353201) (690670011401458990954349657763480025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G037082P08LogArgument = N3.frac (1349138189562972380112320236948754708353201) (690670011401458990954349657763480025000000) := by simp only [q11EdgeS005G037082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (690670011401458990954349657763480025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (690670011401458990954349657763480025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1349138189562972380112320236948754708353201 : Int) * 690670011401458990954349657763480025000000 = (1349138189562972380112320236948754708353201 : Int) * 690670011401458990954349657763480025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G037082P08U ^ 2) + (q11EdgeS005G037082Y ^ 2)) = q11EdgeS005G037082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G037082P08AtanArgument_exact : q11EdgeS005G037082P08U / q11EdgeS005G037082Y = q11EdgeS005G037082P08AtanArgument := by
  have hBridge1 : q11EdgeS005G037082P08U = N3.frac (-1155668661185908396601) (831065587905948005000) := by simp only [q11EdgeS005G037082P08U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G037082Y = N3.frac (23296467642750000) (166213117581189601) := by simp only [q11EdgeS005G037082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (831065587905948005000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (166213117581189601 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (116482338213750000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (23296467642750000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-1155668661185908396601 : Int) * 166213117581189601 * (116482338213750000000 : Int) = (-1155668661185908396601 : Int) * 831065587905948005000 * (23296467642750000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G037082P08U / q11EdgeS005G037082Y) = N3.frac (-1155668661185908396601) (116482338213750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G037082P08AtanArgument = N3.frac (-1155668661185908396601) (116482338213750000000) := by simp only [q11EdgeS005G037082P08AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (116482338213750000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (116482338213750000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-1155668661185908396601 : Int) * 116482338213750000000 = (-1155668661185908396601 : Int) * 116482338213750000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G037082P08U / q11EdgeS005G037082Y) = q11EdgeS005G037082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G037082P08LogK : Int := 1
def q11EdgeS005G037082P08LogDown : Rat := ((1073879785145 : Rat) / 1099511627776)
def q11EdgeS005G037082P08LogUp : Rat := ((536939892573 : Rat) / 549755813888)
def q11EdgeS005G037082P08LogY : Rat := ((-25631842631 : Rat) / 2173391412921)
theorem q11EdgeS005G037082P08LogK_exact : logRed q11EdgeS005G037082P08LogArgument = q11EdgeS005G037082P08LogK := by
  have hBridge1 : q11EdgeS005G037082P08LogArgument = N3.frac (1349138189562972380112320236948754708353201) (690670011401458990954349657763480025000000) := by simp only [q11EdgeS005G037082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (690670011401458990954349657763480025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-136855760304349798169359245700126826113199 : Int) * 1349138189562972380112320236948754708353201 + (267330750778684460901932025494747740720836 : Int) * 690670011401458990954349657763480025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G037082P08LogArgument.num = (1349138189562972380112320236948754708353201 : Int) ∧ q11EdgeS005G037082P08LogArgument.den = (690670011401458990954349657763480025000000 : Nat) := N3.canonical hInt2 (-136855760304349798169359245700126826113199) (267330750778684460901932025494747740720836) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 139 ≤ 1349138189562972380112320236948754708353201 := by decide +kernel
  have hInt6 : (1349138189562972380112320236948754708353201 : Nat) < 2 ^ (139 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 1349138189562972380112320236948754708353201 = 139 := N3.log2 hInt5 hInt6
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
  have hInt21 : (1349138189562972380112320236948754708353201 : Int) * 1 * (1381340022802917981908699315526960050000000 : Int) = (1349138189562972380112320236948754708353201 : Int) * 690670011401458990954349657763480025000000 * (2 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G037082P08LogArgument / pow2z (1 : Int)) = N3.frac (1349138189562972380112320236948754708353201) (1381340022802917981908699315526960050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (1349138189562972380112320236948754708353201 : Int) * 3 ≤ (4 : Int) * 1381340022802917981908699315526960050000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G037082P08LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (1381340022802917981908699315526960050000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 1381340022802917981908699315526960050000000 ≤ (1349138189562972380112320236948754708353201 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G037082P08LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (139 : Int) - 138 = 1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G037082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G037082P08LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1349138189562972380112320236948754708353201 : Int) - (Nat.log2 690670011401458990954349657763480025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G037082P08LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS005G037082P08LogDown_exact : rdn (q11EdgeS005G037082P08LogArgument / pow2z q11EdgeS005G037082P08LogK) = q11EdgeS005G037082P08LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G037082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G037082P08LogK]
  have hBridge8 : pow2z q11EdgeS005G037082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G037082P08LogArgument = N3.frac (1349138189562972380112320236948754708353201) (690670011401458990954349657763480025000000) := by simp only [q11EdgeS005G037082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (690670011401458990954349657763480025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1381340022802917981908699315526960050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1349138189562972380112320236948754708353201 : Int) * 1 * (1381340022802917981908699315526960050000000 : Int) = (1349138189562972380112320236948754708353201 : Int) * 690670011401458990954349657763480025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G037082P08LogArgument / pow2z q11EdgeS005G037082P08LogK) = N3.frac (1349138189562972380112320236948754708353201) (1381340022802917981908699315526960050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1381340022802917981908699315526960050000000 : Nat) := by decide +kernel
  have hInt17 : (1073879785145 : Int) * 1381340022802917981908699315526960050000000 ≤ (1349138189562972380112320236948754708353201 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (1349138189562972380112320236948754708353201 : Int) * 1099511627776 < ((1073879785145 : Int)+1) * 1381340022802917981908699315526960050000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G037082P08LogArgument / pow2z q11EdgeS005G037082P08LogK)) = N3.frac (1073879785145) 1099511627776 := root129_rdn_cert (1073879785145 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G037082P08LogDown = N3.frac (1073879785145) (1099511627776) := by simp only [q11EdgeS005G037082P08LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1073879785145 : Int) * 1099511627776 = (1073879785145 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G037082P08LogArgument / pow2z q11EdgeS005G037082P08LogK)) = q11EdgeS005G037082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G037082P08LogUp_exact : rup (q11EdgeS005G037082P08LogArgument / pow2z q11EdgeS005G037082P08LogK) = q11EdgeS005G037082P08LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G037082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G037082P08LogK]
  have hBridge8 : pow2z q11EdgeS005G037082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G037082P08LogArgument = N3.frac (1349138189562972380112320236948754708353201) (690670011401458990954349657763480025000000) := by simp only [q11EdgeS005G037082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (690670011401458990954349657763480025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1381340022802917981908699315526960050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1349138189562972380112320236948754708353201 : Int) * 1 * (1381340022802917981908699315526960050000000 : Int) = (1349138189562972380112320236948754708353201 : Int) * 690670011401458990954349657763480025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G037082P08LogArgument / pow2z q11EdgeS005G037082P08LogK) = N3.frac (1349138189562972380112320236948754708353201) (1381340022802917981908699315526960050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1381340022802917981908699315526960050000000 : Nat) := by decide +kernel
  have hInt17 : ((1073879785146 : Int)-1) * 1381340022802917981908699315526960050000000 < (1349138189562972380112320236948754708353201 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (1349138189562972380112320236948754708353201 : Int) * 1099511627776 ≤ (1073879785146 : Int) * 1381340022802917981908699315526960050000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G037082P08LogArgument / pow2z q11EdgeS005G037082P08LogK)) = N3.frac (1073879785146) 1099511627776 := root129_rup_cert (1073879785146 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G037082P08LogUp = N3.frac (536939892573) (549755813888) := by simp only [q11EdgeS005G037082P08LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1073879785146 : Int) * 549755813888 = (536939892573 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G037082P08LogArgument / pow2z q11EdgeS005G037082P08LogK)) = q11EdgeS005G037082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G037082P08LogY_exact : logCoordinate q11EdgeS005G037082P08LogDown = q11EdgeS005G037082P08LogY := by
  have hBridge1 : q11EdgeS005G037082P08LogDown = N3.frac (1073879785145) (1099511627776) := by simp only [q11EdgeS005G037082P08LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1073879785145 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-25631842631 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G037082P08LogDown - (1 : Rat)) = N3.frac (-25631842631) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((1073879785145 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2173391412921 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G037082P08LogDown + (1 : Rat)) = N3.frac (2173391412921) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2173391412921 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2173391412921 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-25631842631 : Int) * 1099511627776 * (2173391412921 : Int) = (-25631842631 : Int) * 1099511627776 * (2173391412921 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G037082P08LogDown - (1 : Rat)) / (q11EdgeS005G037082P08LogDown + (1 : Rat))) = N3.frac (-25631842631) (2173391412921) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G037082P08LogDown = ((q11EdgeS005G037082P08LogDown - (1 : Rat)) / (q11EdgeS005G037082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G037082P08LogDown = N3.frac (-25631842631) (2173391412921) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G037082P08LogY = N3.frac (-25631842631) (2173391412921) := by simp only [q11EdgeS005G037082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2173391412921 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2173391412921 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-25631842631 : Int) * 2173391412921 = (-25631842631 : Int) * 2173391412921 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G037082P08LogDown = q11EdgeS005G037082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G037082P08LogH0 : Rat := ((905441370151898098157785704290119030951688913643332968905959411697314910757946741445269509876503425440198721418085227202223692 : Rat) / 905399390488678423405116937633785935597154915981041017084290604686322068829935129885291246402779796684015676665174042485222385)
def q11EdgeS005G037082P08LogH1 : Rat := ((63896827247572716245262467427726537127459069819260005059015473611048922378054204812644500563000765387 : Rat) / 191674484598305175140243059179334424618697123693397108881649937046693959928484725146793615837819665985)
def q11EdgeS005G037082P08LogH2 : Rat := ((8116364723726388217950273479327610026025272676087847564017844571953460619872 : Rat) / 40577791891594312240695532561095775488228644355814468140718140302675517405585)
def q11EdgeS005G037082P08LogH3 : Rat := ((245466062635777954904277193552581496788162203615191 : Rat) / 1718076559066533477497761613932189440952639372200237)
def q11EdgeS005G037082P08LogH4 : Rat := ((5773982832617343458254900 : Rat) / 51959932571346147983274651)
def q11EdgeS005G037082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G037082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G037082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G037082P08LogP1 : Rat := ((656991356660349002161 : Rat) / 4723630233758740725752241)
def q11EdgeS005G037082P08LogP2 : Rat := ((431637642726405909162065445287028382669921 : Rat) / 22312682585279655551918981999119343388995316522081)
def q11EdgeS005G037082P08LogP3 : Rat := ((283582200480496441936306562300892510769865630935843997378699281 : Rat) / 105396862056089122703105279379469546722671803521596021144722442344611733521)
def q11EdgeS005G037082P08LogP4 : Rat := ((186311054618408432058825794172312763794129174532934412138825362417800605844438146241 : Rat) / 497855804151442013351280673193076427581031490112719763328960875445958337476583701679983417760570561)
def q11EdgeS005G037082P08LogP5 : Rat := ((122404752534568537348991409013038836376227733680610534922911587389194712450592763210636887457928943026801 : Rat) / 2351686728542021878974329708139703728823779002548158485933222349834602776181649688013743497150077393984456303026426084377201)
def q11EdgeS005G037082P08LogP6 : Rat := ((80418864429360476423816980336898743953001602355013719364174657876548643670224302025629496513715948524966966727545459429916961 : Rat) / 11108498531270279053626497890062794980539321988220741812936969268477736938033976020265745545582486810467661702800584033121307234782003444348715057441)
theorem q11EdgeS005G037082P08LogH6_exact : hsum (q11EdgeS005G037082P08LogY ^ 2) 6 0 = q11EdgeS005G037082P08LogH6 := by
  have hBridge1 : q11EdgeS005G037082P08LogY = N3.frac (-25631842631) (2173391412921) := by simp only [q11EdgeS005G037082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2173391412921 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2173391412921 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4723630233758740725752241 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-25631842631 : Int) * (-25631842631 : Int) * (4723630233758740725752241 : Int) = (656991356660349002161 : Int) * 2173391412921 * 2173391412921 := by decide +kernel
  have hBridge6 : (q11EdgeS005G037082P08LogY * q11EdgeS005G037082P08LogY) = N3.frac (656991356660349002161) (4723630233758740725752241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082P08LogY ^ 2) = (q11EdgeS005G037082P08LogY * q11EdgeS005G037082P08LogY) := pow_two q11EdgeS005G037082P08LogY
  have hBridge8 : (q11EdgeS005G037082P08LogY ^ 2) = N3.frac (656991356660349002161) (4723630233758740725752241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G037082P08LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G037082P08LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G037082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G037082P08LogH5_exact : hsum (q11EdgeS005G037082P08LogY ^ 2) 5 1 = q11EdgeS005G037082P08LogH5 := by
  have hBridge1 : q11EdgeS005G037082P08LogY = N3.frac (-25631842631) (2173391412921) := by simp only [q11EdgeS005G037082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2173391412921 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2173391412921 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4723630233758740725752241 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-25631842631 : Int) * (-25631842631 : Int) * (4723630233758740725752241 : Int) = (656991356660349002161 : Int) * 2173391412921 * 2173391412921 := by decide +kernel
  have hBridge6 : (q11EdgeS005G037082P08LogY * q11EdgeS005G037082P08LogY) = N3.frac (656991356660349002161) (4723630233758740725752241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082P08LogY ^ 2) = (q11EdgeS005G037082P08LogY * q11EdgeS005G037082P08LogY) := pow_two q11EdgeS005G037082P08LogY
  have hBridge8 : (q11EdgeS005G037082P08LogY ^ 2) = N3.frac (656991356660349002161) (4723630233758740725752241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G037082P08LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G037082P08LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G037082P08LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G037082P08LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4723630233758740725752241 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (656991356660349002161 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4723630233758740725752241 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G037082P08LogY ^ 2) * q11EdgeS005G037082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G037082P08LogY ^ 2) * q11EdgeS005G037082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G037082P08LogY ^ 2) * q11EdgeS005G037082P08LogH6)) = q11EdgeS005G037082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G037082P08LogY ^ 2) 5 0 q11EdgeS005G037082P08LogH6 q11EdgeS005G037082P08LogH5 q11EdgeS005G037082P08LogH6_exact hBridge32
theorem q11EdgeS005G037082P08LogH4_exact : hsum (q11EdgeS005G037082P08LogY ^ 2) 4 2 = q11EdgeS005G037082P08LogH4 := by
  have hBridge1 : q11EdgeS005G037082P08LogY = N3.frac (-25631842631) (2173391412921) := by simp only [q11EdgeS005G037082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2173391412921 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2173391412921 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4723630233758740725752241 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-25631842631 : Int) * (-25631842631 : Int) * (4723630233758740725752241 : Int) = (656991356660349002161 : Int) * 2173391412921 * 2173391412921 := by decide +kernel
  have hBridge6 : (q11EdgeS005G037082P08LogY * q11EdgeS005G037082P08LogY) = N3.frac (656991356660349002161) (4723630233758740725752241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082P08LogY ^ 2) = (q11EdgeS005G037082P08LogY * q11EdgeS005G037082P08LogY) := pow_two q11EdgeS005G037082P08LogY
  have hBridge8 : (q11EdgeS005G037082P08LogY ^ 2) = N3.frac (656991356660349002161) (4723630233758740725752241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G037082P08LogH4 = N3.frac (5773982832617343458254900) (51959932571346147983274651) := by simp only [q11EdgeS005G037082P08LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G037082P08LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G037082P08LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4723630233758740725752241 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (51959932571346147983274651 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (656991356660349002161 : Int) * (1 : Int) * (51959932571346147983274651 : Int) = (656991356660349002161 : Int) * 4723630233758740725752241 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G037082P08LogY ^ 2) * q11EdgeS005G037082P08LogH5) = N3.frac (656991356660349002161) (51959932571346147983274651) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (51959932571346147983274651 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (51959932571346147983274651 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 51959932571346147983274651 + (656991356660349002161 : Int) * 9) * (51959932571346147983274651 : Int) = (5773982832617343458254900 : Int) * 9 * 51959932571346147983274651 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G037082P08LogY ^ 2) * q11EdgeS005G037082P08LogH5)) = N3.frac (5773982832617343458254900) (51959932571346147983274651) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (51959932571346147983274651 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (51959932571346147983274651 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (5773982832617343458254900 : Int) * 51959932571346147983274651 = (5773982832617343458254900 : Int) * 51959932571346147983274651 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G037082P08LogY ^ 2) * q11EdgeS005G037082P08LogH5)) = q11EdgeS005G037082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G037082P08LogY ^ 2) 4 1 q11EdgeS005G037082P08LogH5 q11EdgeS005G037082P08LogH4 q11EdgeS005G037082P08LogH5_exact hBridge32
theorem q11EdgeS005G037082P08LogH3_exact : hsum (q11EdgeS005G037082P08LogY ^ 2) 3 3 = q11EdgeS005G037082P08LogH3 := by
  have hBridge1 : q11EdgeS005G037082P08LogY = N3.frac (-25631842631) (2173391412921) := by simp only [q11EdgeS005G037082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2173391412921 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2173391412921 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4723630233758740725752241 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-25631842631 : Int) * (-25631842631 : Int) * (4723630233758740725752241 : Int) = (656991356660349002161 : Int) * 2173391412921 * 2173391412921 := by decide +kernel
  have hBridge6 : (q11EdgeS005G037082P08LogY * q11EdgeS005G037082P08LogY) = N3.frac (656991356660349002161) (4723630233758740725752241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082P08LogY ^ 2) = (q11EdgeS005G037082P08LogY * q11EdgeS005G037082P08LogY) := pow_two q11EdgeS005G037082P08LogY
  have hBridge8 : (q11EdgeS005G037082P08LogY ^ 2) = N3.frac (656991356660349002161) (4723630233758740725752241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G037082P08LogH3 = N3.frac (245466062635777954904277193552581496788162203615191) (1718076559066533477497761613932189440952639372200237) := by simp only [q11EdgeS005G037082P08LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G037082P08LogH4 = N3.frac (5773982832617343458254900) (51959932571346147983274651) := by simp only [q11EdgeS005G037082P08LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4723630233758740725752241 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (51959932571346147983274651 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (245439508438076211071108801990312777278948481742891 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (656991356660349002161 : Int) * (5773982832617343458254900 : Int) * (245439508438076211071108801990312777278948481742891 : Int) = (3793456814534833309770223181245644173388838900 : Int) * 4723630233758740725752241 * 51959932571346147983274651 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G037082P08LogY ^ 2) * q11EdgeS005G037082P08LogH4) = N3.frac (3793456814534833309770223181245644173388838900) (245439508438076211071108801990312777278948481742891) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (245439508438076211071108801990312777278948481742891 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1718076559066533477497761613932189440952639372200237 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 245439508438076211071108801990312777278948481742891 + (3793456814534833309770223181245644173388838900 : Int) * 7) * (1718076559066533477497761613932189440952639372200237 : Int) = (245466062635777954904277193552581496788162203615191 : Int) * 7 * 245439508438076211071108801990312777278948481742891 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G037082P08LogY ^ 2) * q11EdgeS005G037082P08LogH4)) = N3.frac (245466062635777954904277193552581496788162203615191) (1718076559066533477497761613932189440952639372200237) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1718076559066533477497761613932189440952639372200237 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1718076559066533477497761613932189440952639372200237 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (245466062635777954904277193552581496788162203615191 : Int) * 1718076559066533477497761613932189440952639372200237 = (245466062635777954904277193552581496788162203615191 : Int) * 1718076559066533477497761613932189440952639372200237 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G037082P08LogY ^ 2) * q11EdgeS005G037082P08LogH4)) = q11EdgeS005G037082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G037082P08LogY ^ 2) 3 2 q11EdgeS005G037082P08LogH4 q11EdgeS005G037082P08LogH3 q11EdgeS005G037082P08LogH4_exact hBridge32
theorem q11EdgeS005G037082P08LogH2_exact : hsum (q11EdgeS005G037082P08LogY ^ 2) 2 4 = q11EdgeS005G037082P08LogH2 := by
  have hBridge1 : q11EdgeS005G037082P08LogY = N3.frac (-25631842631) (2173391412921) := by simp only [q11EdgeS005G037082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2173391412921 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2173391412921 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4723630233758740725752241 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-25631842631 : Int) * (-25631842631 : Int) * (4723630233758740725752241 : Int) = (656991356660349002161 : Int) * 2173391412921 * 2173391412921 := by decide +kernel
  have hBridge6 : (q11EdgeS005G037082P08LogY * q11EdgeS005G037082P08LogY) = N3.frac (656991356660349002161) (4723630233758740725752241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082P08LogY ^ 2) = (q11EdgeS005G037082P08LogY * q11EdgeS005G037082P08LogY) := pow_two q11EdgeS005G037082P08LogY
  have hBridge8 : (q11EdgeS005G037082P08LogY ^ 2) = N3.frac (656991356660349002161) (4723630233758740725752241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G037082P08LogH2 = N3.frac (8116364723726388217950273479327610026025272676087847564017844571953460619872) (40577791891594312240695532561095775488228644355814468140718140302675517405585) := by simp only [q11EdgeS005G037082P08LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G037082P08LogH3 = N3.frac (245466062635777954904277193552581496788162203615191) (1718076559066533477497761613932189440952639372200237) := by simp only [q11EdgeS005G037082P08LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4723630233758740725752241 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1718076559066533477497761613932189440952639372200237 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (8115558378318862448139106512219155097645728871162893628143628060535103481117 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (656991356660349002161 : Int) * (245466062635777954904277193552581496788162203615191 : Int) * (8115558378318862448139106512219155097645728871162893628143628060535103481117 : Int) = (161269081505153962233393421690985675908760984990787174843302283671427751 : Int) * 4723630233758740725752241 * 1718076559066533477497761613932189440952639372200237 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G037082P08LogY ^ 2) * q11EdgeS005G037082P08LogH3) = N3.frac (161269081505153962233393421690985675908760984990787174843302283671427751) (8115558378318862448139106512219155097645728871162893628143628060535103481117) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (8115558378318862448139106512219155097645728871162893628143628060535103481117 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (40577791891594312240695532561095775488228644355814468140718140302675517405585 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 8115558378318862448139106512219155097645728871162893628143628060535103481117 + (161269081505153962233393421690985675908760984990787174843302283671427751 : Int) * 5) * (40577791891594312240695532561095775488228644355814468140718140302675517405585 : Int) = (8116364723726388217950273479327610026025272676087847564017844571953460619872 : Int) * 5 * 8115558378318862448139106512219155097645728871162893628143628060535103481117 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G037082P08LogY ^ 2) * q11EdgeS005G037082P08LogH3)) = N3.frac (8116364723726388217950273479327610026025272676087847564017844571953460619872) (40577791891594312240695532561095775488228644355814468140718140302675517405585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (40577791891594312240695532561095775488228644355814468140718140302675517405585 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (40577791891594312240695532561095775488228644355814468140718140302675517405585 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8116364723726388217950273479327610026025272676087847564017844571953460619872 : Int) * 40577791891594312240695532561095775488228644355814468140718140302675517405585 = (8116364723726388217950273479327610026025272676087847564017844571953460619872 : Int) * 40577791891594312240695532561095775488228644355814468140718140302675517405585 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G037082P08LogY ^ 2) * q11EdgeS005G037082P08LogH3)) = q11EdgeS005G037082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G037082P08LogY ^ 2) 2 3 q11EdgeS005G037082P08LogH3 q11EdgeS005G037082P08LogH2 q11EdgeS005G037082P08LogH3_exact hBridge32
theorem q11EdgeS005G037082P08LogH1_exact : hsum (q11EdgeS005G037082P08LogY ^ 2) 1 5 = q11EdgeS005G037082P08LogH1 := by
  have hBridge1 : q11EdgeS005G037082P08LogY = N3.frac (-25631842631) (2173391412921) := by simp only [q11EdgeS005G037082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2173391412921 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2173391412921 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4723630233758740725752241 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-25631842631 : Int) * (-25631842631 : Int) * (4723630233758740725752241 : Int) = (656991356660349002161 : Int) * 2173391412921 * 2173391412921 := by decide +kernel
  have hBridge6 : (q11EdgeS005G037082P08LogY * q11EdgeS005G037082P08LogY) = N3.frac (656991356660349002161) (4723630233758740725752241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082P08LogY ^ 2) = (q11EdgeS005G037082P08LogY * q11EdgeS005G037082P08LogY) := pow_two q11EdgeS005G037082P08LogY
  have hBridge8 : (q11EdgeS005G037082P08LogY ^ 2) = N3.frac (656991356660349002161) (4723630233758740725752241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G037082P08LogH1 = N3.frac (63896827247572716245262467427726537127459069819260005059015473611048922378054204812644500563000765387) (191674484598305175140243059179334424618697123693397108881649937046693959928484725146793615837819665985) := by simp only [q11EdgeS005G037082P08LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G037082P08LogH2 = N3.frac (8116364723726388217950273479327610026025272676087847564017844571953460619872) (40577791891594312240695532561095775488228644355814468140718140302675517405585) := by simp only [q11EdgeS005G037082P08LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4723630233758740725752241 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (40577791891594312240695532561095775488228644355814468140718140302675517405585 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (191674484598305175140243059179334424618697123693397108881649937046693959928484725146793615837819665985 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (656991356660349002161 : Int) * (8116364723726388217950273479327610026025272676087847564017844571953460619872 : Int) * (191674484598305175140243059179334424618697123693397108881649937046693959928484725146793615837819665985 : Int) = (5332381470991198514781034615062254560028588127635431798827928817602401892629763713295283727543392 : Int) * 4723630233758740725752241 * 40577791891594312240695532561095775488228644355814468140718140302675517405585 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G037082P08LogY ^ 2) * q11EdgeS005G037082P08LogH2) = N3.frac (5332381470991198514781034615062254560028588127635431798827928817602401892629763713295283727543392) (191674484598305175140243059179334424618697123693397108881649937046693959928484725146793615837819665985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (191674484598305175140243059179334424618697123693397108881649937046693959928484725146793615837819665985 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (191674484598305175140243059179334424618697123693397108881649937046693959928484725146793615837819665985 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 191674484598305175140243059179334424618697123693397108881649937046693959928484725146793615837819665985 + (5332381470991198514781034615062254560028588127635431798827928817602401892629763713295283727543392 : Int) * 3) * (191674484598305175140243059179334424618697123693397108881649937046693959928484725146793615837819665985 : Int) = (63896827247572716245262467427726537127459069819260005059015473611048922378054204812644500563000765387 : Int) * 3 * 191674484598305175140243059179334424618697123693397108881649937046693959928484725146793615837819665985 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G037082P08LogY ^ 2) * q11EdgeS005G037082P08LogH2)) = N3.frac (63896827247572716245262467427726537127459069819260005059015473611048922378054204812644500563000765387) (191674484598305175140243059179334424618697123693397108881649937046693959928484725146793615837819665985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (191674484598305175140243059179334424618697123693397108881649937046693959928484725146793615837819665985 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (191674484598305175140243059179334424618697123693397108881649937046693959928484725146793615837819665985 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (63896827247572716245262467427726537127459069819260005059015473611048922378054204812644500563000765387 : Int) * 191674484598305175140243059179334424618697123693397108881649937046693959928484725146793615837819665985 = (63896827247572716245262467427726537127459069819260005059015473611048922378054204812644500563000765387 : Int) * 191674484598305175140243059179334424618697123693397108881649937046693959928484725146793615837819665985 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G037082P08LogY ^ 2) * q11EdgeS005G037082P08LogH2)) = q11EdgeS005G037082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G037082P08LogY ^ 2) 1 4 q11EdgeS005G037082P08LogH2 q11EdgeS005G037082P08LogH1 q11EdgeS005G037082P08LogH2_exact hBridge32
theorem q11EdgeS005G037082P08LogH0_exact : hsum (q11EdgeS005G037082P08LogY ^ 2) 0 6 = q11EdgeS005G037082P08LogH0 := by
  have hBridge1 : q11EdgeS005G037082P08LogY = N3.frac (-25631842631) (2173391412921) := by simp only [q11EdgeS005G037082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2173391412921 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2173391412921 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4723630233758740725752241 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-25631842631 : Int) * (-25631842631 : Int) * (4723630233758740725752241 : Int) = (656991356660349002161 : Int) * 2173391412921 * 2173391412921 := by decide +kernel
  have hBridge6 : (q11EdgeS005G037082P08LogY * q11EdgeS005G037082P08LogY) = N3.frac (656991356660349002161) (4723630233758740725752241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082P08LogY ^ 2) = (q11EdgeS005G037082P08LogY * q11EdgeS005G037082P08LogY) := pow_two q11EdgeS005G037082P08LogY
  have hBridge8 : (q11EdgeS005G037082P08LogY ^ 2) = N3.frac (656991356660349002161) (4723630233758740725752241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G037082P08LogH0 = N3.frac (905441370151898098157785704290119030951688913643332968905959411697314910757946741445269509876503425440198721418085227202223692) (905399390488678423405116937633785935597154915981041017084290604686322068829935129885291246402779796684015676665174042485222385) := by simp only [q11EdgeS005G037082P08LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G037082P08LogH1 = N3.frac (63896827247572716245262467427726537127459069819260005059015473611048922378054204812644500563000765387) (191674484598305175140243059179334424618697123693397108881649937046693959928484725146793615837819665985) := by simp only [q11EdgeS005G037082P08LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4723630233758740725752241 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (191674484598305175140243059179334424618697123693397108881649937046693959928484725146793615837819665985 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (905399390488678423405116937633785935597154915981041017084290604686322068829935129885291246402779796684015676665174042485222385 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (656991356660349002161 : Int) * (63896827247572716245262467427726537127459069819260005059015473611048922378054204812644500563000765387 : Int) * (905399390488678423405116937633785935597154915981041017084290604686322068829935129885291246402779796684015676665174042485222385 : Int) = (41979663219674752668766656333095354533997662291951821668807010992841928011611559978263473723628756183044752911184717001307 : Int) * 4723630233758740725752241 * 191674484598305175140243059179334424618697123693397108881649937046693959928484725146793615837819665985 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G037082P08LogY ^ 2) * q11EdgeS005G037082P08LogH1) = N3.frac (41979663219674752668766656333095354533997662291951821668807010992841928011611559978263473723628756183044752911184717001307) (905399390488678423405116937633785935597154915981041017084290604686322068829935129885291246402779796684015676665174042485222385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (905399390488678423405116937633785935597154915981041017084290604686322068829935129885291246402779796684015676665174042485222385 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (905399390488678423405116937633785935597154915981041017084290604686322068829935129885291246402779796684015676665174042485222385 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 905399390488678423405116937633785935597154915981041017084290604686322068829935129885291246402779796684015676665174042485222385 + (41979663219674752668766656333095354533997662291951821668807010992841928011611559978263473723628756183044752911184717001307 : Int) * 1) * (905399390488678423405116937633785935597154915981041017084290604686322068829935129885291246402779796684015676665174042485222385 : Int) = (905441370151898098157785704290119030951688913643332968905959411697314910757946741445269509876503425440198721418085227202223692 : Int) * 1 * 905399390488678423405116937633785935597154915981041017084290604686322068829935129885291246402779796684015676665174042485222385 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G037082P08LogY ^ 2) * q11EdgeS005G037082P08LogH1)) = N3.frac (905441370151898098157785704290119030951688913643332968905959411697314910757946741445269509876503425440198721418085227202223692) (905399390488678423405116937633785935597154915981041017084290604686322068829935129885291246402779796684015676665174042485222385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (905399390488678423405116937633785935597154915981041017084290604686322068829935129885291246402779796684015676665174042485222385 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (905399390488678423405116937633785935597154915981041017084290604686322068829935129885291246402779796684015676665174042485222385 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (905441370151898098157785704290119030951688913643332968905959411697314910757946741445269509876503425440198721418085227202223692 : Int) * 905399390488678423405116937633785935597154915981041017084290604686322068829935129885291246402779796684015676665174042485222385 = (905441370151898098157785704290119030951688913643332968905959411697314910757946741445269509876503425440198721418085227202223692 : Int) * 905399390488678423405116937633785935597154915981041017084290604686322068829935129885291246402779796684015676665174042485222385 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G037082P08LogY ^ 2) * q11EdgeS005G037082P08LogH1)) = q11EdgeS005G037082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G037082P08LogY ^ 2) 0 5 q11EdgeS005G037082P08LogH1 q11EdgeS005G037082P08LogH0 q11EdgeS005G037082P08LogH1_exact hBridge32
theorem q11EdgeS005G037082P08LogP0_exact : (q11EdgeS005G037082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G037082P08LogP0 := by
  have hBridge1 : q11EdgeS005G037082P08LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G037082P08LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G037082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G037082P08LogP1_exact : (q11EdgeS005G037082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G037082P08LogP1 := by
  have hBridge1 : q11EdgeS005G037082P08LogP1 = N3.frac (656991356660349002161) (4723630233758740725752241) := by simp only [q11EdgeS005G037082P08LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G037082P08LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G037082P08LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G037082P08LogY = N3.frac (-25631842631) (2173391412921) := by simp only [q11EdgeS005G037082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2173391412921 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2173391412921 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4723630233758740725752241 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-25631842631 : Int) * (-25631842631 : Int) * (4723630233758740725752241 : Int) = (656991356660349002161 : Int) * 2173391412921 * 2173391412921 := by decide +kernel
  have hBridge8 : (q11EdgeS005G037082P08LogY * q11EdgeS005G037082P08LogY) = N3.frac (656991356660349002161) (4723630233758740725752241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G037082P08LogY ^ 2) = (q11EdgeS005G037082P08LogY * q11EdgeS005G037082P08LogY) := pow_two q11EdgeS005G037082P08LogY
  have hBridge10 : (q11EdgeS005G037082P08LogY ^ 2) = N3.frac (656991356660349002161) (4723630233758740725752241) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4723630233758740725752241 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4723630233758740725752241 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (656991356660349002161 : Int) * (4723630233758740725752241 : Int) = (656991356660349002161 : Int) * 1 * 4723630233758740725752241 := by decide +kernel
  have hBridge15 : (q11EdgeS005G037082P08LogP0 * (q11EdgeS005G037082P08LogY ^ 2)) = N3.frac (656991356660349002161) (4723630233758740725752241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4723630233758740725752241 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4723630233758740725752241 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (656991356660349002161 : Int) * 4723630233758740725752241 = (656991356660349002161 : Int) * 4723630233758740725752241 := by decide +kernel
  have hBridge19 : (q11EdgeS005G037082P08LogP0 * (q11EdgeS005G037082P08LogY ^ 2)) = q11EdgeS005G037082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G037082P08LogY ^ 2) 0 q11EdgeS005G037082P08LogP0 q11EdgeS005G037082P08LogP1 q11EdgeS005G037082P08LogP0_exact hBridge19
theorem q11EdgeS005G037082P08LogP2_exact : (q11EdgeS005G037082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G037082P08LogP2 := by
  have hBridge1 : q11EdgeS005G037082P08LogP2 = N3.frac (431637642726405909162065445287028382669921) (22312682585279655551918981999119343388995316522081) := by simp only [q11EdgeS005G037082P08LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G037082P08LogP1 = N3.frac (656991356660349002161) (4723630233758740725752241) := by simp only [q11EdgeS005G037082P08LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G037082P08LogY = N3.frac (-25631842631) (2173391412921) := by simp only [q11EdgeS005G037082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2173391412921 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2173391412921 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4723630233758740725752241 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-25631842631 : Int) * (-25631842631 : Int) * (4723630233758740725752241 : Int) = (656991356660349002161 : Int) * 2173391412921 * 2173391412921 := by decide +kernel
  have hBridge8 : (q11EdgeS005G037082P08LogY * q11EdgeS005G037082P08LogY) = N3.frac (656991356660349002161) (4723630233758740725752241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G037082P08LogY ^ 2) = (q11EdgeS005G037082P08LogY * q11EdgeS005G037082P08LogY) := pow_two q11EdgeS005G037082P08LogY
  have hBridge10 : (q11EdgeS005G037082P08LogY ^ 2) = N3.frac (656991356660349002161) (4723630233758740725752241) := hBridge9.trans hBridge8
  have hInt11 : (4723630233758740725752241 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4723630233758740725752241 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (22312682585279655551918981999119343388995316522081 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (656991356660349002161 : Int) * (656991356660349002161 : Int) * (22312682585279655551918981999119343388995316522081 : Int) = (431637642726405909162065445287028382669921 : Int) * 4723630233758740725752241 * 4723630233758740725752241 := by decide +kernel
  have hBridge15 : (q11EdgeS005G037082P08LogP1 * (q11EdgeS005G037082P08LogY ^ 2)) = N3.frac (431637642726405909162065445287028382669921) (22312682585279655551918981999119343388995316522081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (22312682585279655551918981999119343388995316522081 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (22312682585279655551918981999119343388995316522081 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (431637642726405909162065445287028382669921 : Int) * 22312682585279655551918981999119343388995316522081 = (431637642726405909162065445287028382669921 : Int) * 22312682585279655551918981999119343388995316522081 := by decide +kernel
  have hBridge19 : (q11EdgeS005G037082P08LogP1 * (q11EdgeS005G037082P08LogY ^ 2)) = q11EdgeS005G037082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G037082P08LogY ^ 2) 1 q11EdgeS005G037082P08LogP1 q11EdgeS005G037082P08LogP2 q11EdgeS005G037082P08LogP1_exact hBridge19
theorem q11EdgeS005G037082P08LogP3_exact : (q11EdgeS005G037082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G037082P08LogP3 := by
  have hBridge1 : q11EdgeS005G037082P08LogP3 = N3.frac (283582200480496441936306562300892510769865630935843997378699281) (105396862056089122703105279379469546722671803521596021144722442344611733521) := by simp only [q11EdgeS005G037082P08LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G037082P08LogP2 = N3.frac (431637642726405909162065445287028382669921) (22312682585279655551918981999119343388995316522081) := by simp only [q11EdgeS005G037082P08LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G037082P08LogY = N3.frac (-25631842631) (2173391412921) := by simp only [q11EdgeS005G037082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2173391412921 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2173391412921 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4723630233758740725752241 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-25631842631 : Int) * (-25631842631 : Int) * (4723630233758740725752241 : Int) = (656991356660349002161 : Int) * 2173391412921 * 2173391412921 := by decide +kernel
  have hBridge8 : (q11EdgeS005G037082P08LogY * q11EdgeS005G037082P08LogY) = N3.frac (656991356660349002161) (4723630233758740725752241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G037082P08LogY ^ 2) = (q11EdgeS005G037082P08LogY * q11EdgeS005G037082P08LogY) := pow_two q11EdgeS005G037082P08LogY
  have hBridge10 : (q11EdgeS005G037082P08LogY ^ 2) = N3.frac (656991356660349002161) (4723630233758740725752241) := hBridge9.trans hBridge8
  have hInt11 : (22312682585279655551918981999119343388995316522081 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4723630233758740725752241 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (105396862056089122703105279379469546722671803521596021144722442344611733521 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (431637642726405909162065445287028382669921 : Int) * (656991356660349002161 : Int) * (105396862056089122703105279379469546722671803521596021144722442344611733521 : Int) = (283582200480496441936306562300892510769865630935843997378699281 : Int) * 22312682585279655551918981999119343388995316522081 * 4723630233758740725752241 := by decide +kernel
  have hBridge15 : (q11EdgeS005G037082P08LogP2 * (q11EdgeS005G037082P08LogY ^ 2)) = N3.frac (283582200480496441936306562300892510769865630935843997378699281) (105396862056089122703105279379469546722671803521596021144722442344611733521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (105396862056089122703105279379469546722671803521596021144722442344611733521 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (105396862056089122703105279379469546722671803521596021144722442344611733521 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (283582200480496441936306562300892510769865630935843997378699281 : Int) * 105396862056089122703105279379469546722671803521596021144722442344611733521 = (283582200480496441936306562300892510769865630935843997378699281 : Int) * 105396862056089122703105279379469546722671803521596021144722442344611733521 := by decide +kernel
  have hBridge19 : (q11EdgeS005G037082P08LogP2 * (q11EdgeS005G037082P08LogY ^ 2)) = q11EdgeS005G037082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G037082P08LogY ^ 2) 2 q11EdgeS005G037082P08LogP2 q11EdgeS005G037082P08LogP3 q11EdgeS005G037082P08LogP2_exact hBridge19
theorem q11EdgeS005G037082P08LogP4_exact : (q11EdgeS005G037082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G037082P08LogP4 := by
  have hBridge1 : q11EdgeS005G037082P08LogP4 = N3.frac (186311054618408432058825794172312763794129174532934412138825362417800605844438146241) (497855804151442013351280673193076427581031490112719763328960875445958337476583701679983417760570561) := by simp only [q11EdgeS005G037082P08LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G037082P08LogP3 = N3.frac (283582200480496441936306562300892510769865630935843997378699281) (105396862056089122703105279379469546722671803521596021144722442344611733521) := by simp only [q11EdgeS005G037082P08LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G037082P08LogY = N3.frac (-25631842631) (2173391412921) := by simp only [q11EdgeS005G037082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2173391412921 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2173391412921 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4723630233758740725752241 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-25631842631 : Int) * (-25631842631 : Int) * (4723630233758740725752241 : Int) = (656991356660349002161 : Int) * 2173391412921 * 2173391412921 := by decide +kernel
  have hBridge8 : (q11EdgeS005G037082P08LogY * q11EdgeS005G037082P08LogY) = N3.frac (656991356660349002161) (4723630233758740725752241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G037082P08LogY ^ 2) = (q11EdgeS005G037082P08LogY * q11EdgeS005G037082P08LogY) := pow_two q11EdgeS005G037082P08LogY
  have hBridge10 : (q11EdgeS005G037082P08LogY ^ 2) = N3.frac (656991356660349002161) (4723630233758740725752241) := hBridge9.trans hBridge8
  have hInt11 : (105396862056089122703105279379469546722671803521596021144722442344611733521 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4723630233758740725752241 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (497855804151442013351280673193076427581031490112719763328960875445958337476583701679983417760570561 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (283582200480496441936306562300892510769865630935843997378699281 : Int) * (656991356660349002161 : Int) * (497855804151442013351280673193076427581031490112719763328960875445958337476583701679983417760570561 : Int) = (186311054618408432058825794172312763794129174532934412138825362417800605844438146241 : Int) * 105396862056089122703105279379469546722671803521596021144722442344611733521 * 4723630233758740725752241 := by decide +kernel
  have hBridge15 : (q11EdgeS005G037082P08LogP3 * (q11EdgeS005G037082P08LogY ^ 2)) = N3.frac (186311054618408432058825794172312763794129174532934412138825362417800605844438146241) (497855804151442013351280673193076427581031490112719763328960875445958337476583701679983417760570561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (497855804151442013351280673193076427581031490112719763328960875445958337476583701679983417760570561 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (497855804151442013351280673193076427581031490112719763328960875445958337476583701679983417760570561 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (186311054618408432058825794172312763794129174532934412138825362417800605844438146241 : Int) * 497855804151442013351280673193076427581031490112719763328960875445958337476583701679983417760570561 = (186311054618408432058825794172312763794129174532934412138825362417800605844438146241 : Int) * 497855804151442013351280673193076427581031490112719763328960875445958337476583701679983417760570561 := by decide +kernel
  have hBridge19 : (q11EdgeS005G037082P08LogP3 * (q11EdgeS005G037082P08LogY ^ 2)) = q11EdgeS005G037082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G037082P08LogY ^ 2) 3 q11EdgeS005G037082P08LogP3 q11EdgeS005G037082P08LogP4 q11EdgeS005G037082P08LogP3_exact hBridge19
theorem q11EdgeS005G037082P08LogP5_exact : (q11EdgeS005G037082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G037082P08LogP5 := by
  have hBridge1 : q11EdgeS005G037082P08LogP5 = N3.frac (122404752534568537348991409013038836376227733680610534922911587389194712450592763210636887457928943026801) (2351686728542021878974329708139703728823779002548158485933222349834602776181649688013743497150077393984456303026426084377201) := by simp only [q11EdgeS005G037082P08LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G037082P08LogP4 = N3.frac (186311054618408432058825794172312763794129174532934412138825362417800605844438146241) (497855804151442013351280673193076427581031490112719763328960875445958337476583701679983417760570561) := by simp only [q11EdgeS005G037082P08LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G037082P08LogY = N3.frac (-25631842631) (2173391412921) := by simp only [q11EdgeS005G037082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2173391412921 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2173391412921 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4723630233758740725752241 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-25631842631 : Int) * (-25631842631 : Int) * (4723630233758740725752241 : Int) = (656991356660349002161 : Int) * 2173391412921 * 2173391412921 := by decide +kernel
  have hBridge8 : (q11EdgeS005G037082P08LogY * q11EdgeS005G037082P08LogY) = N3.frac (656991356660349002161) (4723630233758740725752241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G037082P08LogY ^ 2) = (q11EdgeS005G037082P08LogY * q11EdgeS005G037082P08LogY) := pow_two q11EdgeS005G037082P08LogY
  have hBridge10 : (q11EdgeS005G037082P08LogY ^ 2) = N3.frac (656991356660349002161) (4723630233758740725752241) := hBridge9.trans hBridge8
  have hInt11 : (497855804151442013351280673193076427581031490112719763328960875445958337476583701679983417760570561 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4723630233758740725752241 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2351686728542021878974329708139703728823779002548158485933222349834602776181649688013743497150077393984456303026426084377201 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (186311054618408432058825794172312763794129174532934412138825362417800605844438146241 : Int) * (656991356660349002161 : Int) * (2351686728542021878974329708139703728823779002548158485933222349834602776181649688013743497150077393984456303026426084377201 : Int) = (122404752534568537348991409013038836376227733680610534922911587389194712450592763210636887457928943026801 : Int) * 497855804151442013351280673193076427581031490112719763328960875445958337476583701679983417760570561 * 4723630233758740725752241 := by decide +kernel
  have hBridge15 : (q11EdgeS005G037082P08LogP4 * (q11EdgeS005G037082P08LogY ^ 2)) = N3.frac (122404752534568537348991409013038836376227733680610534922911587389194712450592763210636887457928943026801) (2351686728542021878974329708139703728823779002548158485933222349834602776181649688013743497150077393984456303026426084377201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2351686728542021878974329708139703728823779002548158485933222349834602776181649688013743497150077393984456303026426084377201 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2351686728542021878974329708139703728823779002548158485933222349834602776181649688013743497150077393984456303026426084377201 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (122404752534568537348991409013038836376227733680610534922911587389194712450592763210636887457928943026801 : Int) * 2351686728542021878974329708139703728823779002548158485933222349834602776181649688013743497150077393984456303026426084377201 = (122404752534568537348991409013038836376227733680610534922911587389194712450592763210636887457928943026801 : Int) * 2351686728542021878974329708139703728823779002548158485933222349834602776181649688013743497150077393984456303026426084377201 := by decide +kernel
  have hBridge19 : (q11EdgeS005G037082P08LogP4 * (q11EdgeS005G037082P08LogY ^ 2)) = q11EdgeS005G037082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G037082P08LogY ^ 2) 4 q11EdgeS005G037082P08LogP4 q11EdgeS005G037082P08LogP5 q11EdgeS005G037082P08LogP4_exact hBridge19
theorem q11EdgeS005G037082P08LogP6_exact : (q11EdgeS005G037082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G037082P08LogP6 := by
  have hBridge1 : q11EdgeS005G037082P08LogP6 = N3.frac (80418864429360476423816980336898743953001602355013719364174657876548643670224302025629496513715948524966966727545459429916961) (11108498531270279053626497890062794980539321988220741812936969268477736938033976020265745545582486810467661702800584033121307234782003444348715057441) := by simp only [q11EdgeS005G037082P08LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G037082P08LogP5 = N3.frac (122404752534568537348991409013038836376227733680610534922911587389194712450592763210636887457928943026801) (2351686728542021878974329708139703728823779002548158485933222349834602776181649688013743497150077393984456303026426084377201) := by simp only [q11EdgeS005G037082P08LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G037082P08LogY = N3.frac (-25631842631) (2173391412921) := by simp only [q11EdgeS005G037082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2173391412921 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2173391412921 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4723630233758740725752241 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-25631842631 : Int) * (-25631842631 : Int) * (4723630233758740725752241 : Int) = (656991356660349002161 : Int) * 2173391412921 * 2173391412921 := by decide +kernel
  have hBridge8 : (q11EdgeS005G037082P08LogY * q11EdgeS005G037082P08LogY) = N3.frac (656991356660349002161) (4723630233758740725752241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G037082P08LogY ^ 2) = (q11EdgeS005G037082P08LogY * q11EdgeS005G037082P08LogY) := pow_two q11EdgeS005G037082P08LogY
  have hBridge10 : (q11EdgeS005G037082P08LogY ^ 2) = N3.frac (656991356660349002161) (4723630233758740725752241) := hBridge9.trans hBridge8
  have hInt11 : (2351686728542021878974329708139703728823779002548158485933222349834602776181649688013743497150077393984456303026426084377201 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4723630233758740725752241 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (11108498531270279053626497890062794980539321988220741812936969268477736938033976020265745545582486810467661702800584033121307234782003444348715057441 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (122404752534568537348991409013038836376227733680610534922911587389194712450592763210636887457928943026801 : Int) * (656991356660349002161 : Int) * (11108498531270279053626497890062794980539321988220741812936969268477736938033976020265745545582486810467661702800584033121307234782003444348715057441 : Int) = (80418864429360476423816980336898743953001602355013719364174657876548643670224302025629496513715948524966966727545459429916961 : Int) * 2351686728542021878974329708139703728823779002548158485933222349834602776181649688013743497150077393984456303026426084377201 * 4723630233758740725752241 := by decide +kernel
  have hBridge15 : (q11EdgeS005G037082P08LogP5 * (q11EdgeS005G037082P08LogY ^ 2)) = N3.frac (80418864429360476423816980336898743953001602355013719364174657876548643670224302025629496513715948524966966727545459429916961) (11108498531270279053626497890062794980539321988220741812936969268477736938033976020265745545582486810467661702800584033121307234782003444348715057441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11108498531270279053626497890062794980539321988220741812936969268477736938033976020265745545582486810467661702800584033121307234782003444348715057441 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (11108498531270279053626497890062794980539321988220741812936969268477736938033976020265745545582486810467661702800584033121307234782003444348715057441 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (80418864429360476423816980336898743953001602355013719364174657876548643670224302025629496513715948524966966727545459429916961 : Int) * 11108498531270279053626497890062794980539321988220741812936969268477736938033976020265745545582486810467661702800584033121307234782003444348715057441 = (80418864429360476423816980336898743953001602355013719364174657876548643670224302025629496513715948524966966727545459429916961 : Int) * 11108498531270279053626497890062794980539321988220741812936969268477736938033976020265745545582486810467661702800584033121307234782003444348715057441 := by decide +kernel
  have hBridge19 : (q11EdgeS005G037082P08LogP5 * (q11EdgeS005G037082P08LogY ^ 2)) = q11EdgeS005G037082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G037082P08LogY ^ 2) 5 q11EdgeS005G037082P08LogP5 q11EdgeS005G037082P08LogP6 q11EdgeS005G037082P08LogP5_exact hBridge19
def q11EdgeS005G037082P08LogPositive : QI := ⟨((736188051137 : Rat) / 1099511627776), ((736188051139 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G037082P08LogPositive_exact : logPos q11EdgeS005G037082P08LogArgument q11EdgeS005G037082P08LogK = q11EdgeS005G037082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G037082P08LogArgument q11EdgeS005G037082P08LogK q11EdgeS005G037082P08LogDown q11EdgeS005G037082P08LogUp q11EdgeS005G037082P08LogY q11EdgeS005G037082P08LogH0 q11EdgeS005G037082P08LogP6 q11EdgeS005G037082P08LogPositive
    q11EdgeS005G037082P08LogDown_exact q11EdgeS005G037082P08LogUp_exact q11EdgeS005G037082P08LogY_exact q11EdgeS005G037082P08LogH0_exact q11EdgeS005G037082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G037082P08LogDown = N3.frac (1073879785145) (1099511627776) := by simp only [q11EdgeS005G037082P08LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G037082P08LogUp = N3.frac (536939892573) (549755813888) := by simp only [q11EdgeS005G037082P08LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G037082P08LogY = N3.frac (-25631842631) (2173391412921) := by simp only [q11EdgeS005G037082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G037082P08LogH0 = N3.frac (905441370151898098157785704290119030951688913643332968905959411697314910757946741445269509876503425440198721418085227202223692) (905399390488678423405116937633785935597154915981041017084290604686322068829935129885291246402779796684015676665174042485222385) := by simp only [q11EdgeS005G037082P08LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G037082P08LogP6 = N3.frac (80418864429360476423816980336898743953001602355013719364174657876548643670224302025629496513715948524966966727545459429916961) (11108498531270279053626497890062794980539321988220741812936969268477736938033976020265745545582486810467661702800584033121307234782003444348715057441) := by simp only [q11EdgeS005G037082P08LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (1073879785145 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G037082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2173391412921 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-25631842631 : Int) * 1 < (0 : Int) * 2173391412921 := by decide +kernel
  have hBridge16 : q11EdgeS005G037082P08LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G037082P08LogY) = N3.frac (25631842631) (2173391412921) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-25631842631) (2173391412921))
  have hInt18 : (2173391412921 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (905399390488678423405116937633785935597154915981041017084290604686322068829935129885291246402779796684015676665174042485222385 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1967787260552001007298453777065122653033958432711755778969281257072170985177156525202166794674930740977105942083436501631330761598047436585 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-25631842631 : Int) * (905441370151898098157785704290119030951688913643332968905959411697314910757946741445269509876503425440198721418085227202223692 : Int) * (1967787260552001007298453777065122653033958432711755778969281257072170985177156525202166794674930740977105942083436501631330761598047436585 : Int) = (-23208130711330472617928554179785832569611908398173259521331567878698916397797499809404393576537036045415615528755769700993278086603813652 : Int) * 2173391412921 * 905399390488678423405116937633785935597154915981041017084290604686322068829935129885291246402779796684015676665174042485222385 := by decide +kernel
  have hBridge22 : (q11EdgeS005G037082P08LogY * q11EdgeS005G037082P08LogH0) = N3.frac (-23208130711330472617928554179785832569611908398173259521331567878698916397797499809404393576537036045415615528755769700993278086603813652) (1967787260552001007298453777065122653033958432711755778969281257072170985177156525202166794674930740977105942083436501631330761598047436585) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1967787260552001007298453777065122653033958432711755778969281257072170985177156525202166794674930740977105942083436501631330761598047436585 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1967787260552001007298453777065122653033958432711755778969281257072170985177156525202166794674930740977105942083436501631330761598047436585 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-23208130711330472617928554179785832569611908398173259521331567878698916397797499809404393576537036045415615528755769700993278086603813652 : Int) * (1967787260552001007298453777065122653033958432711755778969281257072170985177156525202166794674930740977105942083436501631330761598047436585 : Int) = (-46416261422660945235857108359571665139223816796346519042663135757397832795594999618808787153074072090831231057511539401986556173207627304 : Int) * 1 * 1967787260552001007298453777065122653033958432711755778969281257072170985177156525202166794674930740977105942083436501631330761598047436585 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G037082P08LogY * q11EdgeS005G037082P08LogH0)) = N3.frac (-46416261422660945235857108359571665139223816796346519042663135757397832795594999618808787153074072090831231057511539401986556173207627304) (1967787260552001007298453777065122653033958432711755778969281257072170985177156525202166794674930740977105942083436501631330761598047436585) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2173391412921 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (11108498531270279053626497890062794980539321988220741812936969268477736938033976020265745545582486810467661702800584033121307234782003444348715057441 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (24143115318308365093295244978288603308168703714578440967657822715132384470586215366588801241210983018955158001028802114449510592793397941336142411322522664595161 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (25631842631 : Int) * (80418864429360476423816980336898743953001602355013719364174657876548643670224302025629496513715948524966966727545459429916961 : Int) * (24143115318308365093295244978288603308168703714578440967657822715132384470586215366588801241210983018955158001028802114449510592793397941336142411322522664595161 : Int) = (2061283677617091347666462500341009967584899931654550648588522209889959459971683569992749783351330325626849865633858269006226517749764391 : Int) * 2173391412921 * 11108498531270279053626497890062794980539321988220741812936969268477736938033976020265745545582486810467661702800584033121307234782003444348715057441 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G037082P08LogY) * q11EdgeS005G037082P08LogP6) = N3.frac (2061283677617091347666462500341009967584899931654550648588522209889959459971683569992749783351330325626849865633858269006226517749764391) (24143115318308365093295244978288603308168703714578440967657822715132384470586215366588801241210983018955158001028802114449510592793397941336142411322522664595161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2173391412921 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (2173391412921 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (4723630233758740725752241 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-25631842631 : Int) * (-25631842631 : Int) * (4723630233758740725752241 : Int) = (656991356660349002161 : Int) * 2173391412921 * 2173391412921 := by decide +kernel
  have hBridge37 : (q11EdgeS005G037082P08LogY * q11EdgeS005G037082P08LogY) = N3.frac (656991356660349002161) (4723630233758740725752241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G037082P08LogY ^ 2) = (q11EdgeS005G037082P08LogY * q11EdgeS005G037082P08LogY) := pow_two q11EdgeS005G037082P08LogY
  have hBridge39 : (q11EdgeS005G037082P08LogY ^ 2) = N3.frac (656991356660349002161) (4723630233758740725752241) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (4723630233758740725752241 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (4723630233758740725752241 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 4723630233758740725752241 - (656991356660349002161 : Int) * 1) * (4723630233758740725752241 : Int) = (4722973242402080376750080 : Int) * 1 * 4723630233758740725752241 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G037082P08LogY ^ 2)) = N3.frac (4722973242402080376750080) (4723630233758740725752241) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (24143115318308365093295244978288603308168703714578440967657822715132384470586215366588801241210983018955158001028802114449510592793397941336142411322522664595161 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (4723630233758740725752241 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (24139757346303354675621818955881022171903440771316620233484692783274187274865191045029994666224488948258068879259942190617440345104034648272687559473756823879680 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (4722973242402080376750080 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (2061283677617091347666462500341009967584899931654550648588522209889959459971683569992749783351330325626849865633858269006226517749764391 : Int) * 4723630233758740725752241 * (24139757346303354675621818955881022171903440771316620233484692783274187274865191045029994666224488948258068879259942190617440345104034648272687559473756823879680 : Int) = (2061283677617091347666462500341009967584899931654550648588522209889959459971683569992749783351330325626849865633858269006226517749764391 : Int) * 24143115318308365093295244978288603308168703714578440967657822715132384470586215366588801241210983018955158001028802114449510592793397941336142411322522664595161 * (4722973242402080376750080 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G037082P08LogY) * q11EdgeS005G037082P08LogP6) / ((1 : Rat) - (q11EdgeS005G037082P08LogY ^ 2))) = N3.frac (2061283677617091347666462500341009967584899931654550648588522209889959459971683569992749783351330325626849865633858269006226517749764391) (24139757346303354675621818955881022171903440771316620233484692783274187274865191045029994666224488948258068879259942190617440345104034648272687559473756823879680) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (24139757346303354675621818955881022171903440771316620233484692783274187274865191045029994666224488948258068879259942190617440345104034648272687559473756823879680 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (12069878673151677337810909477940511085951720385658310116742346391637093637432595522514997333112244474129034439629971095308720172552017324136343779736878411939840 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (2061283677617091347666462500341009967584899931654550648588522209889959459971683569992749783351330325626849865633858269006226517749764391 : Int) * (12069878673151677337810909477940511085951720385658310116742346391637093637432595522514997333112244474129034439629971095308720172552017324136343779736878411939840 : Int) = (2061283677617091347666462500341009967584899931654550648588522209889959459971683569992749783351330325626849865633858269006226517749764391 : Int) * 1 * 24139757346303354675621818955881022171903440771316620233484692783274187274865191045029994666224488948258068879259942190617440345104034648272687559473756823879680 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G037082P08LogY) * q11EdgeS005G037082P08LogP6) / ((1 : Rat) - (q11EdgeS005G037082P08LogY ^ 2)))) = N3.frac (2061283677617091347666462500341009967584899931654550648588522209889959459971683569992749783351330325626849865633858269006226517749764391) (12069878673151677337810909477940511085951720385658310116742346391637093637432595522514997333112244474129034439629971095308720172552017324136343779736878411939840) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS005G037082P08LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS005G037082P08LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS005G037082P08LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G037082P08LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((536939892573 : Int) * 1099511627776 - (1073879785145 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge71 : (q11EdgeS005G037082P08LogUp - q11EdgeS005G037082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1073879785145 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1073879785145 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 1099511627776 * (1073879785145 : Int) = (1 : Int) * 1099511627776 * (1073879785145 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G037082P08LogUp - q11EdgeS005G037082P08LogDown) / q11EdgeS005G037082P08LogDown) = N3.frac (1) (1073879785145) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1967787260552001007298453777065122653033958432711755778969281257072170985177156525202166794674930740977105942083436501631330761598047436585 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (12069878673151677337810909477940511085951720385658310116742346391637093637432595522514997333112244474129034439629971095308720172552017324136343779736878411939840 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (929380657832679155011440029801419353618282469695689878989160672156056210082309855233654794649642824507935651851507774338771453286505333958498471039739637719367680 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-46416261422660945235857108359571665139223816796346519042663135757397832795594999618808787153074072090831231057511539401986556173207627304 : Int) * 12069878673151677337810909477940511085951720385658310116742346391637093637432595522514997333112244474129034439629971095308720172552017324136343779736878411939840 - (2061283677617091347666462500341009967584899931654550648588522209889959459971683569992749783351330325626849865633858269006226517749764391 : Int) * 1967787260552001007298453777065122653033958432711755778969281257072170985177156525202166794674930740977105942083436501631330761598047436585) * (929380657832679155011440029801419353618282469695689878989160672156056210082309855233654794649642824507935651851507774338771453286505333958498471039739637719367680 : Int) = (-21922276071156756466753580605504161080827701271085275456927561128051949251657898209168265192099676985001187976978987175619972630289390426567825432927843071076539 : Int) * 1967787260552001007298453777065122653033958432711755778969281257072170985177156525202166794674930740977105942083436501631330761598047436585 * 12069878673151677337810909477940511085951720385658310116742346391637093637432595522514997333112244474129034439629971095308720172552017324136343779736878411939840 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G037082P08LogY * q11EdgeS005G037082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS005G037082P08LogY) * q11EdgeS005G037082P08LogP6) / ((1 : Rat) - (q11EdgeS005G037082P08LogY ^ 2))))) = N3.frac (-21922276071156756466753580605504161080827701271085275456927561128051949251657898209168265192099676985001187976978987175619972630289390426567825432927843071076539) (929380657832679155011440029801419353618282469695689878989160672156056210082309855233654794649642824507935651851507774338771453286505333958498471039739637719367680) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G037082P08LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (929380657832679155011440029801419353618282469695689878989160672156056210082309855233654794649642824507935651851507774338771453286505333958498471039739637719367680 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (88632646353977122784751894931928572999790427178925502680698458877187367447119699023595313515629084063333096680784966882588525131845982929086539367650951168000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-21922276071156756466753580605504161080827701271085275456927561128051949251657898209168265192099676985001187976978987175619972630289390426567825432927843071076539 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 929380657832679155011440029801419353618282469695689878989160672156056210082309855233654794649642824507935651851507774338771453286505333958498471039739637719367680) * (88632646353977122784751894931928572999790427178925502680698458877187367447119699023595313515629084063333096680784966882588525131845982929086539367650951168000000000000000000000 : Int) = (59344797761203007859278056894057513955974869734714406807023086973732356304925283136103739141431488576104082508371855230645554973588743958652745969447297911776850216010400752181 : Int) * 929380657832679155011440029801419353618282469695689878989160672156056210082309855233654794649642824507935651851507774338771453286505333958498471039739637719367680 * 1000000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G037082P08LogY * q11EdgeS005G037082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS005G037082P08LogY) * q11EdgeS005G037082P08LogP6) / ((1 : Rat) - (q11EdgeS005G037082P08LogY ^ 2))))) + ((q11EdgeS005G037082P08LogK : Rat) * L2.lo)) = N3.frac (59344797761203007859278056894057513955974869734714406807023086973732356304925283136103739141431488576104082508371855230645554973588743958652745969447297911776850216010400752181) (88632646353977122784751894931928572999790427178925502680698458877187367447119699023595313515629084063333096680784966882588525131845982929086539367650951168000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1967787260552001007298453777065122653033958432711755778969281257072170985177156525202166794674930740977105942083436501631330761598047436585 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (12069878673151677337810909477940511085951720385658310116742346391637093637432595522514997333112244474129034439629971095308720172552017324136343779736878411939840 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (61958710522178610334096001986761290241218831313045991932610711477070414005487323682243652976642854967195710123433851622584763552433688930566564735982642514624512 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-46416261422660945235857108359571665139223816796346519042663135757397832795594999618808787153074072090831231057511539401986556173207627304 : Int) * 12069878673151677337810909477940511085951720385658310116742346391637093637432595522514997333112244474129034439629971095308720172552017324136343779736878411939840 + (2061283677617091347666462500341009967584899931654550648588522209889959459971683569992749783351330325626849865633858269006226517749764391 : Int) * 1967787260552001007298453777065122653033958432711755778969281257072170985177156525202166794674930740977105942083436501631330761598047436585) * (61958710522178610334096001986761290241218831313045991932610711477070414005487323682243652976642854967195710123433851622584763552433688930566564735982642514624512 : Int) = (-1461485071410450431116884211187853869917344042390681529426170203564164963390534371783196142556189423048760606234156738049988406360672187492959898269607307157355 : Int) * 1967787260552001007298453777065122653033958432711755778969281257072170985177156525202166794674930740977105942083436501631330761598047436585 * 12069878673151677337810909477940511085951720385658310116742346391637093637432595522514997333112244474129034439629971095308720172552017324136343779736878411939840 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G037082P08LogY * q11EdgeS005G037082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS005G037082P08LogY) * q11EdgeS005G037082P08LogP6) / ((1 : Rat) - (q11EdgeS005G037082P08LogY ^ 2))))) = N3.frac (-1461485071410450431116884211187853869917344042390681529426170203564164963390534371783196142556189423048760606234156738049988406360672187492959898269607307157355) (61958710522178610334096001986761290241218831313045991932610711477070414005487323682243652976642854967195710123433851622584763552433688930566564735982642514624512) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (61958710522178610334096001986761290241218831313045991932610711477070414005487323682243652976642854967195710123433851622584763552433688930566564735982642514624512 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (1073879785145 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (309793552610893051670480009933806451206094156565229959663053557385352070027436618411218264883214274835978550617169258112923817762168444652832823679913212573122560 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-1461485071410450431116884211187853869917344042390681529426170203564164963390534371783196142556189423048760606234156738049988406360672187492959898269607307157355 : Int) * 1073879785145 + (1 : Int) * 61958710522178610334096001986761290241218831313045991932610711477070414005487323682243652976642854967195710123433851622584763552433688930566564735982642514624512) * (309793552610893051670480009933806451206094156565229959663053557385352070027436618411218264883214274835978550617169258112923817762168444652832823679913212573122560 : Int) = (-7307425356763771492388900194628774073764217755394146406950101102841426243290779828006336320946790531257764435465210413032640531974481022114702034278324871175447 : Int) * 61958710522178610334096001986761290241218831313045991932610711477070414005487323682243652976642854967195710123433851622584763552433688930566564735982642514624512 * 1073879785145 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G037082P08LogY * q11EdgeS005G037082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS005G037082P08LogY) * q11EdgeS005G037082P08LogP6) / ((1 : Rat) - (q11EdgeS005G037082P08LogY ^ 2))))) + ((q11EdgeS005G037082P08LogUp - q11EdgeS005G037082P08LogDown) / q11EdgeS005G037082P08LogDown)) = N3.frac (-7307425356763771492388900194628774073764217755394146406950101102841426243290779828006336320946790531257764435465210413032640531974481022114702034278324871175447) (309793552610893051670480009933806451206094156565229959663053557385352070027436618411218264883214274835978550617169258112923817762168444652832823679913212573122560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G037082P08LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (309793552610893051670480009933806451206094156565229959663053557385352070027436618411218264883214274835978550617169258112923817762168444652832823679913212573122560 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (29544215451325707594917298310642857666596809059641834226899486292395789149039899674531771171876361354444365560261655627529508377281994309695513122550317056000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-7307425356763771492388900194628774073764217755394146406950101102841426243290779828006336320946790531257764435465210413032640531974481022114702034278324871175447 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 309793552610893051670480009933806451206094156565229959663053557385352070027436618411218264883214274835978550617169258112923817762168444652832823679913212573122560) * (29544215451325707594917298310642857666596809059641834226899486292395789149039899674531771171876361354444365560261655627529508377281994309695513122550317056000000000000000000000 : Int) = (19781599253761847613049180937985834616138125677241744801537384820140430223106004597172306575107519178334258196138326755025352516367446994350595739999487315588058515932495099033 : Int) * 309793552610893051670480009933806451206094156565229959663053557385352070027436618411218264883214274835978550617169258112923817762168444652832823679913212573122560 * 500000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G037082P08LogY * q11EdgeS005G037082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS005G037082P08LogY) * q11EdgeS005G037082P08LogP6) / ((1 : Rat) - (q11EdgeS005G037082P08LogY ^ 2))))) + ((q11EdgeS005G037082P08LogUp - q11EdgeS005G037082P08LogDown) / q11EdgeS005G037082P08LogDown)) + ((q11EdgeS005G037082P08LogK : Rat) * L2.hi)) = N3.frac (19781599253761847613049180937985834616138125677241744801537384820140430223106004597172306575107519178334258196138326755025352516367446994350595739999487315588058515932495099033) (29544215451325707594917298310642857666596809059641834226899486292395789149039899674531771171876361354444365560261655627529508377281994309695513122550317056000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (88632646353977122784751894931928572999790427178925502680698458877187367447119699023595313515629084063333096680784966882588525131845982929086539367650951168000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (736188051137 : Int) * 88632646353977122784751894931928572999790427178925502680698458877187367447119699023595313515629084063333096680784966882588525131845982929086539367650951168000000000000000000000 ≤ (59344797761203007859278056894057513955974869734714406807023086973732356304925283136103739141431488576104082508371855230645554973588743958652745969447297911776850216010400752181 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (59344797761203007859278056894057513955974869734714406807023086973732356304925283136103739141431488576104082508371855230645554973588743958652745969447297911776850216010400752181 : Int) * 1099511627776 < ((736188051137 : Int)+1) * 88632646353977122784751894931928572999790427178925502680698458877187367447119699023595313515629084063333096680784966882588525131845982929086539367650951168000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G037082P08LogY * q11EdgeS005G037082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS005G037082P08LogY) * q11EdgeS005G037082P08LogP6) / ((1 : Rat) - (q11EdgeS005G037082P08LogY ^ 2))))) + ((q11EdgeS005G037082P08LogK : Rat) * L2.lo))) = N3.frac (736188051137) 1099511627776 := root129_rdn_cert (736188051137 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (29544215451325707594917298310642857666596809059641834226899486292395789149039899674531771171876361354444365560261655627529508377281994309695513122550317056000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((736188051139 : Int)-1) * 29544215451325707594917298310642857666596809059641834226899486292395789149039899674531771171876361354444365560261655627529508377281994309695513122550317056000000000000000000000 < (19781599253761847613049180937985834616138125677241744801537384820140430223106004597172306575107519178334258196138326755025352516367446994350595739999487315588058515932495099033 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (19781599253761847613049180937985834616138125677241744801537384820140430223106004597172306575107519178334258196138326755025352516367446994350595739999487315588058515932495099033 : Int) * 1099511627776 ≤ (736188051139 : Int) * 29544215451325707594917298310642857666596809059641834226899486292395789149039899674531771171876361354444365560261655627529508377281994309695513122550317056000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G037082P08LogY * q11EdgeS005G037082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS005G037082P08LogY) * q11EdgeS005G037082P08LogP6) / ((1 : Rat) - (q11EdgeS005G037082P08LogY ^ 2))))) + ((q11EdgeS005G037082P08LogUp - q11EdgeS005G037082P08LogDown) / q11EdgeS005G037082P08LogDown)) + ((q11EdgeS005G037082P08LogK : Rat) * L2.hi))) = N3.frac (736188051139) 1099511627776 := root129_rup_cert (736188051139 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G037082P08LogPositive.lo = N3.frac (736188051137) (1099511627776) := by simp only [q11EdgeS005G037082P08LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G037082P08LogPositive.hi = N3.frac (736188051139) (1099511627776) := by simp only [q11EdgeS005G037082P08LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (736188051137 : Int) * 1099511627776 = (736188051137 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G037082P08LogY * q11EdgeS005G037082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS005G037082P08LogY) * q11EdgeS005G037082P08LogP6) / ((1 : Rat) - (q11EdgeS005G037082P08LogY ^ 2))))) + ((q11EdgeS005G037082P08LogK : Rat) * L2.lo))) = q11EdgeS005G037082P08LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (736188051139 : Int) * 1099511627776 = (736188051139 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G037082P08LogY * q11EdgeS005G037082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS005G037082P08LogY) * q11EdgeS005G037082P08LogP6) / ((1 : Rat) - (q11EdgeS005G037082P08LogY ^ 2))))) + ((q11EdgeS005G037082P08LogUp - q11EdgeS005G037082P08LogDown) / q11EdgeS005G037082P08LogDown)) + ((q11EdgeS005G037082P08LogK : Rat) * L2.hi))) = q11EdgeS005G037082P08LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G037082P08LogValue : QI := ⟨((736188051137 : Rat) / 1099511627776), ((736188051139 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G037082P08LogValue_exact : logI q11EdgeS005G037082P08LogArgument = q11EdgeS005G037082P08LogValue := by
  refine q11LogI082_exact q11EdgeS005G037082P08LogArgument q11EdgeS005G037082P08LogK q11EdgeS005G037082P08LogPositive q11EdgeS005G037082P08LogValue q11EdgeS005G037082P08LogK_exact q11EdgeS005G037082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G037082P08LogArgument = N3.frac (1349138189562972380112320236948754708353201) (690670011401458990954349657763480025000000) := by simp only [q11EdgeS005G037082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (690670011401458990954349657763480025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 690670011401458990954349657763480025000000 < (1349138189562972380112320236948754708353201 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G037082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G037082P08LogPositive.lo = N3.frac (736188051137) (1099511627776) := by simp only [q11EdgeS005G037082P08LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G037082P08LogPositive.hi = N3.frac (736188051139) (1099511627776) := by simp only [q11EdgeS005G037082P08LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G037082P08LogValue.lo = N3.frac (736188051137) (1099511627776) := by simp only [q11EdgeS005G037082P08LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G037082P08LogValue.hi = N3.frac (736188051139) (1099511627776) := by simp only [q11EdgeS005G037082P08LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (736188051137 : Int) * 1099511627776 = (736188051137 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G037082P08LogPositive.lo = q11EdgeS005G037082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (736188051139 : Int) * 1099511627776 = (736188051139 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G037082P08LogPositive.hi = q11EdgeS005G037082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G037082P08AtanMagnitude : Rat := ((1155668661185908396601 : Rat) / 116482338213750000000)
def q11EdgeS005G037082P08AtanReduced : Rat := ((116482338213750000000 : Rat) / 1155668661185908396601)
def q11EdgeS005G037082P08AtanRatio : Rat := ((116482338213750000000 : Rat) / 1155668661185908396601)
def q11EdgeS005G037082P08AtanDown : Rat := ((110822149633 : Rat) / 1099511627776)
def q11EdgeS005G037082P08AtanUp : Rat := ((55411074817 : Rat) / 549755813888)
def q11EdgeS005G037082P08AtanIndex : Nat := 0
theorem q11EdgeS005G037082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G037082P08AtanArgument = q11EdgeS005G037082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS005G037082P08AtanArgument = N3.frac (-1155668661185908396601) (116482338213750000000) := by simp only [q11EdgeS005G037082P08AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (116482338213750000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-1155668661185908396601 : Int) * 1 < (0 : Int) * 116482338213750000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G037082P08AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G037082P08AtanArgument) = N3.frac (1155668661185908396601) (116482338213750000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-1155668661185908396601) (116482338213750000000))
  have hBridge8 : q11EdgeS005G037082P08AtanMagnitude = N3.frac (1155668661185908396601) (116482338213750000000) := by simp only [q11EdgeS005G037082P08AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (116482338213750000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (116482338213750000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1155668661185908396601 : Int) * 116482338213750000000 = (1155668661185908396601 : Int) * 116482338213750000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G037082P08AtanArgument) = q11EdgeS005G037082P08AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G037082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS005G037082P08AtanMagnitude = q11EdgeS005G037082P08AtanReduced := by
  have hBridge1 : q11EdgeS005G037082P08AtanMagnitude = N3.frac (1155668661185908396601) (116482338213750000000) := by simp only [q11EdgeS005G037082P08AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (116482338213750000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 116482338213750000000 < (1155668661185908396601 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G037082P08AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (116482338213750000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1155668661185908396601 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1155668661185908396601 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 116482338213750000000 * (1155668661185908396601 : Int) = (116482338213750000000 : Int) * 1 * (1155668661185908396601 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G037082P08AtanMagnitude) = N3.frac (116482338213750000000) (1155668661185908396601) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G037082P08AtanReduced = N3.frac (116482338213750000000) (1155668661185908396601) := by simp only [q11EdgeS005G037082P08AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (1155668661185908396601 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1155668661185908396601 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (116482338213750000000 : Int) * 1155668661185908396601 = (116482338213750000000 : Int) * 1155668661185908396601 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G037082P08AtanMagnitude) = q11EdgeS005G037082P08AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G037082P08AtanIndex_exact : atIdx q11EdgeS005G037082P08AtanReduced = q11EdgeS005G037082P08AtanIndex := by
  have hBridge1 : q11EdgeS005G037082P08AtanReduced = N3.frac (116482338213750000000) (1155668661185908396601) := by simp only [q11EdgeS005G037082P08AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (1155668661185908396601 : Int) := by decide +kernel
  have hInt11 : 0 < (8 : Int) := by decide +kernel
  have hInt12 : (116482338213750000000 : Int) * 8 < (1 : Int) * 1155668661185908396601 := by decide +kernel
  have hBridge13 : q11EdgeS005G037082P08AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS005G037082P08AtanIndex]
theorem q11EdgeS005G037082P08AtanRatio_exact : (q11EdgeS005G037082P08AtanReduced - (q11EdgeS005G037082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS005G037082P08AtanReduced * ((q11EdgeS005G037082P08AtanIndex : Rat) / 4)) = q11EdgeS005G037082P08AtanRatio := by
  have hBridge1 : q11EdgeS005G037082P08AtanReduced = N3.frac (116482338213750000000) (1155668661185908396601) := by simp only [q11EdgeS005G037082P08AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS005G037082P08AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS005G037082P08AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS005G037082P08AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G037082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1155668661185908396601 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1155668661185908396601 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((116482338213750000000 : Int) * 1 - (0 : Int) * 1155668661185908396601) * (1155668661185908396601 : Int) = (116482338213750000000 : Int) * 1155668661185908396601 * 1 := by decide +kernel
  have hBridge16 : (q11EdgeS005G037082P08AtanReduced - ((q11EdgeS005G037082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (116482338213750000000) (1155668661185908396601) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1155668661185908396601 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (116482338213750000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1155668661185908396601 * 1 := by decide +kernel
  have hBridge22 : (q11EdgeS005G037082P08AtanReduced * ((q11EdgeS005G037082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G037082P08AtanReduced * ((q11EdgeS005G037082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1155668661185908396601 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1155668661185908396601 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (116482338213750000000 : Int) * 1 * (1155668661185908396601 : Int) = (116482338213750000000 : Int) * 1155668661185908396601 * (1 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G037082P08AtanReduced - ((q11EdgeS005G037082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G037082P08AtanReduced * ((q11EdgeS005G037082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (116482338213750000000) (1155668661185908396601) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G037082P08AtanRatio = N3.frac (116482338213750000000) (1155668661185908396601) := by simp only [q11EdgeS005G037082P08AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (1155668661185908396601 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (1155668661185908396601 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (116482338213750000000 : Int) * 1155668661185908396601 = (116482338213750000000 : Int) * 1155668661185908396601 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G037082P08AtanReduced - ((q11EdgeS005G037082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G037082P08AtanReduced * ((q11EdgeS005G037082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G037082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G037082P08AtanDown_exact : rdn q11EdgeS005G037082P08AtanRatio = q11EdgeS005G037082P08AtanDown := by
  have hBridge1 : q11EdgeS005G037082P08AtanRatio = N3.frac (116482338213750000000) (1155668661185908396601) := by simp only [q11EdgeS005G037082P08AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1155668661185908396601 : Nat) := by decide +kernel
  have hInt3 : (110822149633 : Int) * 1155668661185908396601 ≤ (116482338213750000000 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (116482338213750000000 : Int) * 1099511627776 < ((110822149633 : Int)+1) * 1155668661185908396601 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G037082P08AtanRatio) = N3.frac (110822149633) 1099511627776 := root129_rdn_cert (110822149633 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G037082P08AtanDown = N3.frac (110822149633) (1099511627776) := by simp only [q11EdgeS005G037082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (110822149633 : Int) * 1099511627776 = (110822149633 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G037082P08AtanRatio) = q11EdgeS005G037082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G037082P08AtanUp_exact : rup q11EdgeS005G037082P08AtanRatio = q11EdgeS005G037082P08AtanUp := by
  have hBridge1 : q11EdgeS005G037082P08AtanRatio = N3.frac (116482338213750000000) (1155668661185908396601) := by simp only [q11EdgeS005G037082P08AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1155668661185908396601 : Nat) := by decide +kernel
  have hInt3 : ((110822149634 : Int)-1) * 1155668661185908396601 < (116482338213750000000 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (116482338213750000000 : Int) * 1099511627776 ≤ (110822149634 : Int) * 1155668661185908396601 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G037082P08AtanRatio) = N3.frac (110822149634) 1099511627776 := root129_rup_cert (110822149634 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G037082P08AtanUp = N3.frac (55411074817) (549755813888) := by simp only [q11EdgeS005G037082P08AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (110822149634 : Int) * 549755813888 = (55411074817 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G037082P08AtanRatio) = q11EdgeS005G037082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G037082P08AtanH0 : Rat := ((8917379806166005026262297809233698869267146846274641541348454694710549013635364120241733208651002446654904780743807666961093 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS005G037082P08AtanH1 : Rat := ((2452135457402111256146467731708308354262326229957606715285907716275921889261436473749858737509880123 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS005G037082P08AtanH2 : Rat := ((1215609632771707981053047833532055137248908184294236772394580273864331567813 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS005G037082P08AtanH3 : Rat := ((143554908715440147806223721221420293276925679814719 : Rat) / (693 * 2 ^ 160))
def q11EdgeS005G037082P08AtanH4 : Rat := ((13187650076117409543455735 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G037082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G037082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G037082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G037082P08AtanP1 : Rat := ((12281548849279042034689 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G037082P08AtanP2 : Rat := ((150836442137227361560992476503045377079326721 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G037082P08AtanP3 : Rat := ((1852505132359809510149935531816618903681006877517604701386046624769 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G037082P08AtanP4 : Rat := ((22751632276617137944646691049967289183835398515045070668451504654384401549530362664611841 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G037082P08AtanP5 : Rat := ((279425283206107121900712965626306362089197826178659188621745583298237390833871419207240685675638376809042152449 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G037082P08AtanP6 : Rat := ((3431775265419435352319786207913208164406092641938849160705402174550198776278935975824305334820199810331593569546266874633537084303361 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G037082P08AtanH6_exact : hsum (-q11EdgeS005G037082P08AtanDown ^ 2) 6 0 = q11EdgeS005G037082P08AtanH6 := by
  have hBridge1 : q11EdgeS005G037082P08AtanDown = N3.frac (110822149633) (1099511627776) := by simp only [q11EdgeS005G037082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (110822149633 : Int) * (110822149633 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12281548849279042034689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G037082P08AtanDown * q11EdgeS005G037082P08AtanDown) = N3.frac (12281548849279042034689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082P08AtanDown ^ 2) = (q11EdgeS005G037082P08AtanDown * q11EdgeS005G037082P08AtanDown) := pow_two q11EdgeS005G037082P08AtanDown
  have hBridge8 : (q11EdgeS005G037082P08AtanDown ^ 2) = N3.frac (12281548849279042034689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G037082P08AtanDown ^ 2)) = N3.frac (-12281548849279042034689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12281548849279042034689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G037082P08AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G037082P08AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G037082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G037082P08AtanH5_exact : hsum (-q11EdgeS005G037082P08AtanDown ^ 2) 5 1 = q11EdgeS005G037082P08AtanH5 := by
  have hBridge1 : q11EdgeS005G037082P08AtanDown = N3.frac (110822149633) (1099511627776) := by simp only [q11EdgeS005G037082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (110822149633 : Int) * (110822149633 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12281548849279042034689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G037082P08AtanDown * q11EdgeS005G037082P08AtanDown) = N3.frac (12281548849279042034689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082P08AtanDown ^ 2) = (q11EdgeS005G037082P08AtanDown * q11EdgeS005G037082P08AtanDown) := pow_two q11EdgeS005G037082P08AtanDown
  have hBridge8 : (q11EdgeS005G037082P08AtanDown ^ 2) = N3.frac (12281548849279042034689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G037082P08AtanDown ^ 2)) = N3.frac (-12281548849279042034689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12281548849279042034689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G037082P08AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G037082P08AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G037082P08AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G037082P08AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-12281548849279042034689 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G037082P08AtanDown ^ 2)) * q11EdgeS005G037082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G037082P08AtanDown ^ 2)) * q11EdgeS005G037082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G037082P08AtanDown ^ 2)) * q11EdgeS005G037082P08AtanH6)) = q11EdgeS005G037082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G037082P08AtanDown ^ 2) 5 0 q11EdgeS005G037082P08AtanH6 q11EdgeS005G037082P08AtanH5 q11EdgeS005G037082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_92a270528bb19011 : q11EdgeS005G037082P08AtanH4 = N3.frac (13187650076117409543455735) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G037082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082P08AtanH4_exact : hsum (-q11EdgeS005G037082P08AtanDown ^ 2) 4 2 = q11EdgeS005G037082P08AtanH4 := by
  have hBridge1 : q11EdgeS005G037082P08AtanDown = N3.frac (110822149633) (1099511627776) := by simp only [q11EdgeS005G037082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (110822149633 : Int) * (110822149633 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12281548849279042034689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G037082P08AtanDown * q11EdgeS005G037082P08AtanDown) = N3.frac (12281548849279042034689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082P08AtanDown ^ 2) = (q11EdgeS005G037082P08AtanDown * q11EdgeS005G037082P08AtanDown) := pow_two q11EdgeS005G037082P08AtanDown
  have hBridge8 : (q11EdgeS005G037082P08AtanDown ^ 2) = N3.frac (12281548849279042034689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G037082P08AtanDown ^ 2)) = N3.frac (-12281548849279042034689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12281548849279042034689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G037082P08AtanH4 = N3.frac (13187650076117409543455735) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_92a270528bb19011
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G037082P08AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G037082P08AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-12281548849279042034689 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-12281548849279042034689 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G037082P08AtanDown ^ 2)) * q11EdgeS005G037082P08AtanH5) = N3.frac (-12281548849279042034689) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-12281548849279042034689 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13187650076117409543455735 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G037082P08AtanDown ^ 2)) * q11EdgeS005G037082P08AtanH5)) = N3.frac (13187650076117409543455735) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13187650076117409543455735 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13187650076117409543455735 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G037082P08AtanDown ^ 2)) * q11EdgeS005G037082P08AtanH5)) = q11EdgeS005G037082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G037082P08AtanDown ^ 2) 4 1 q11EdgeS005G037082P08AtanH5 q11EdgeS005G037082P08AtanH4 q11EdgeS005G037082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_42ec5d60529b86ee : q11EdgeS005G037082P08AtanH3 = N3.frac (143554908715440147806223721221420293276925679814719) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G037082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082P08AtanH3_exact : hsum (-q11EdgeS005G037082P08AtanDown ^ 2) 3 3 = q11EdgeS005G037082P08AtanH3 := by
  have hBridge1 : q11EdgeS005G037082P08AtanDown = N3.frac (110822149633) (1099511627776) := by simp only [q11EdgeS005G037082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (110822149633 : Int) * (110822149633 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12281548849279042034689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G037082P08AtanDown * q11EdgeS005G037082P08AtanDown) = N3.frac (12281548849279042034689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082P08AtanDown ^ 2) = (q11EdgeS005G037082P08AtanDown * q11EdgeS005G037082P08AtanDown) := pow_two q11EdgeS005G037082P08AtanDown
  have hBridge8 : (q11EdgeS005G037082P08AtanDown ^ 2) = N3.frac (12281548849279042034689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G037082P08AtanDown ^ 2)) = N3.frac (-12281548849279042034689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12281548849279042034689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G037082P08AtanH3 = N3.frac (143554908715440147806223721221420293276925679814719) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_42ec5d60529b86ee
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G037082P08AtanH4 = N3.frac (13187650076117409543455735) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_92a270528bb19011
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-12281548849279042034689 : Int) * (13187650076117409543455735 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-161964768617034442277296745355960809858805991415 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G037082P08AtanDown ^ 2)) * q11EdgeS005G037082P08AtanH4) = N3.frac (-161964768617034442277296745355960809858805991415) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-161964768617034442277296745355960809858805991415 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143554908715440147806223721221420293276925679814719 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G037082P08AtanDown ^ 2)) * q11EdgeS005G037082P08AtanH4)) = N3.frac (143554908715440147806223721221420293276925679814719) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143554908715440147806223721221420293276925679814719 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143554908715440147806223721221420293276925679814719 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G037082P08AtanDown ^ 2)) * q11EdgeS005G037082P08AtanH4)) = q11EdgeS005G037082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G037082P08AtanDown ^ 2) 3 2 q11EdgeS005G037082P08AtanH4 q11EdgeS005G037082P08AtanH3 q11EdgeS005G037082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_905df52d9bd719af : q11EdgeS005G037082P08AtanH2 = N3.frac (1215609632771707981053047833532055137248908184294236772394580273864331567813) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G037082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082P08AtanH2_exact : hsum (-q11EdgeS005G037082P08AtanDown ^ 2) 2 4 = q11EdgeS005G037082P08AtanH2 := by
  have hBridge1 : q11EdgeS005G037082P08AtanDown = N3.frac (110822149633) (1099511627776) := by simp only [q11EdgeS005G037082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (110822149633 : Int) * (110822149633 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12281548849279042034689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G037082P08AtanDown * q11EdgeS005G037082P08AtanDown) = N3.frac (12281548849279042034689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082P08AtanDown ^ 2) = (q11EdgeS005G037082P08AtanDown * q11EdgeS005G037082P08AtanDown) := pow_two q11EdgeS005G037082P08AtanDown
  have hBridge8 : (q11EdgeS005G037082P08AtanDown ^ 2) = N3.frac (12281548849279042034689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G037082P08AtanDown ^ 2)) = N3.frac (-12281548849279042034689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12281548849279042034689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G037082P08AtanH2 = N3.frac (1215609632771707981053047833532055137248908184294236772394580273864331567813) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_905df52d9bd719af
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G037082P08AtanH3 = N3.frac (143554908715440147806223721221420293276925679814719) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_42ec5d60529b86ee
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-12281548849279042034689 : Int) * (143554908715440147806223721221420293276925679814719 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1763076623942471869635466896557478843907631248113433116738564726290787391 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G037082P08AtanDown ^ 2)) * q11EdgeS005G037082P08AtanH3) = N3.frac (-1763076623942471869635466896557478843907631248113433116738564726290787391) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1763076623942471869635466896557478843907631248113433116738564726290787391 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1215609632771707981053047833532055137248908184294236772394580273864331567813 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G037082P08AtanDown ^ 2)) * q11EdgeS005G037082P08AtanH3)) = N3.frac (1215609632771707981053047833532055137248908184294236772394580273864331567813) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1215609632771707981053047833532055137248908184294236772394580273864331567813 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1215609632771707981053047833532055137248908184294236772394580273864331567813 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G037082P08AtanDown ^ 2)) * q11EdgeS005G037082P08AtanH3)) = q11EdgeS005G037082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G037082P08AtanDown ^ 2) 2 3 q11EdgeS005G037082P08AtanH3 q11EdgeS005G037082P08AtanH2 q11EdgeS005G037082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_8199498d20cc8589 : q11EdgeS005G037082P08AtanH1 = N3.frac (2452135457402111256146467731708308354262326229957606715285907716275921889261436473749858737509880123) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G037082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082P08AtanH1_exact : hsum (-q11EdgeS005G037082P08AtanDown ^ 2) 1 5 = q11EdgeS005G037082P08AtanH1 := by
  have hBridge1 : q11EdgeS005G037082P08AtanDown = N3.frac (110822149633) (1099511627776) := by simp only [q11EdgeS005G037082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (110822149633 : Int) * (110822149633 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12281548849279042034689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G037082P08AtanDown * q11EdgeS005G037082P08AtanDown) = N3.frac (12281548849279042034689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082P08AtanDown ^ 2) = (q11EdgeS005G037082P08AtanDown * q11EdgeS005G037082P08AtanDown) := pow_two q11EdgeS005G037082P08AtanDown
  have hBridge8 : (q11EdgeS005G037082P08AtanDown ^ 2) = N3.frac (12281548849279042034689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G037082P08AtanDown ^ 2)) = N3.frac (-12281548849279042034689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12281548849279042034689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G037082P08AtanH1 = N3.frac (2452135457402111256146467731708308354262326229957606715285907716275921889261436473749858737509880123) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8199498d20cc8589
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G037082P08AtanH2 = N3.frac (1215609632771707981053047833532055137248908184294236772394580273864331567813) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_905df52d9bd719af
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-12281548849279042034689 : Int) * (1215609632771707981053047833532055137248908184294236772394580273864331567813 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-14929569086539889019782338917524338103797493364327234002925340758741894015203361526662472901865157 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G037082P08AtanDown ^ 2)) * q11EdgeS005G037082P08AtanH2) = N3.frac (-14929569086539889019782338917524338103797493364327234002925340758741894015203361526662472901865157) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-14929569086539889019782338917524338103797493364327234002925340758741894015203361526662472901865157 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2452135457402111256146467731708308354262326229957606715285907716275921889261436473749858737509880123 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G037082P08AtanDown ^ 2)) * q11EdgeS005G037082P08AtanH2)) = N3.frac (2452135457402111256146467731708308354262326229957606715285907716275921889261436473749858737509880123) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2452135457402111256146467731708308354262326229957606715285907716275921889261436473749858737509880123 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2452135457402111256146467731708308354262326229957606715285907716275921889261436473749858737509880123 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G037082P08AtanDown ^ 2)) * q11EdgeS005G037082P08AtanH2)) = q11EdgeS005G037082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G037082P08AtanDown ^ 2) 1 4 q11EdgeS005G037082P08AtanH2 q11EdgeS005G037082P08AtanH1 q11EdgeS005G037082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_489d906bfdcc5cab : q11EdgeS005G037082P08AtanH0 = N3.frac (8917379806166005026262297809233698869267146846274641541348454694710549013635364120241733208651002446654904780743807666961093) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G037082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082P08AtanH0_exact : hsum (-q11EdgeS005G037082P08AtanDown ^ 2) 0 6 = q11EdgeS005G037082P08AtanH0 := by
  have hBridge1 : q11EdgeS005G037082P08AtanDown = N3.frac (110822149633) (1099511627776) := by simp only [q11EdgeS005G037082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (110822149633 : Int) * (110822149633 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12281548849279042034689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G037082P08AtanDown * q11EdgeS005G037082P08AtanDown) = N3.frac (12281548849279042034689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082P08AtanDown ^ 2) = (q11EdgeS005G037082P08AtanDown * q11EdgeS005G037082P08AtanDown) := pow_two q11EdgeS005G037082P08AtanDown
  have hBridge8 : (q11EdgeS005G037082P08AtanDown ^ 2) = N3.frac (12281548849279042034689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G037082P08AtanDown ^ 2)) = N3.frac (-12281548849279042034689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12281548849279042034689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G037082P08AtanH0 = N3.frac (8917379806166005026262297809233698869267146846274641541348454694710549013635364120241733208651002446654904780743807666961093) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_489d906bfdcc5cab
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G037082P08AtanH1 = N3.frac (2452135457402111256146467731708308354262326229957606715285907716275921889261436473749858737509880123) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8199498d20cc8589
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-12281548849279042034689 : Int) * (2452135457402111256146467731708308354262326229957606715285907716275921889261436473749858737509880123 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-30116021405133236895462121756737275285283725878617930609779975702794996652990619149987940464675139270499710141762397586747 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G037082P08AtanDown ^ 2)) * q11EdgeS005G037082P08AtanH1) = N3.frac (-30116021405133236895462121756737275285283725878617930609779975702794996652990619149987940464675139270499710141762397586747) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-30116021405133236895462121756737275285283725878617930609779975702794996652990619149987940464675139270499710141762397586747 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8917379806166005026262297809233698869267146846274641541348454694710549013635364120241733208651002446654904780743807666961093 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G037082P08AtanDown ^ 2)) * q11EdgeS005G037082P08AtanH1)) = N3.frac (8917379806166005026262297809233698869267146846274641541348454694710549013635364120241733208651002446654904780743807666961093) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8917379806166005026262297809233698869267146846274641541348454694710549013635364120241733208651002446654904780743807666961093 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8917379806166005026262297809233698869267146846274641541348454694710549013635364120241733208651002446654904780743807666961093 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G037082P08AtanDown ^ 2)) * q11EdgeS005G037082P08AtanH1)) = q11EdgeS005G037082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G037082P08AtanDown ^ 2) 0 5 q11EdgeS005G037082P08AtanH1 q11EdgeS005G037082P08AtanH0 q11EdgeS005G037082P08AtanH1_exact hBridge33
theorem q11EdgeS005G037082P08AtanP0_exact : (q11EdgeS005G037082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G037082P08AtanP0 := by
  have hBridge1 : q11EdgeS005G037082P08AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G037082P08AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G037082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_7d000604c7a0ac06 : q11EdgeS005G037082P08AtanP1 = N3.frac (12281548849279042034689) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G037082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082P08AtanP1_exact : (q11EdgeS005G037082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G037082P08AtanP1 := by
  have hBridge1 : q11EdgeS005G037082P08AtanP1 = N3.frac (12281548849279042034689) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7d000604c7a0ac06
  have hBridge2 : q11EdgeS005G037082P08AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G037082P08AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G037082P08AtanDown = N3.frac (110822149633) (1099511627776) := by simp only [q11EdgeS005G037082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (110822149633 : Int) * (110822149633 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12281548849279042034689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G037082P08AtanDown * q11EdgeS005G037082P08AtanDown) = N3.frac (12281548849279042034689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G037082P08AtanDown ^ 2) = (q11EdgeS005G037082P08AtanDown * q11EdgeS005G037082P08AtanDown) := pow_two q11EdgeS005G037082P08AtanDown
  have hBridge10 : (q11EdgeS005G037082P08AtanDown ^ 2) = N3.frac (12281548849279042034689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (12281548849279042034689 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12281548849279042034689 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G037082P08AtanP0 * (q11EdgeS005G037082P08AtanDown ^ 2)) = N3.frac (12281548849279042034689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12281548849279042034689 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (12281548849279042034689 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G037082P08AtanP0 * (q11EdgeS005G037082P08AtanDown ^ 2)) = q11EdgeS005G037082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G037082P08AtanDown ^ 2) 0 q11EdgeS005G037082P08AtanP0 q11EdgeS005G037082P08AtanP1 q11EdgeS005G037082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_85d0412063869fbc : q11EdgeS005G037082P08AtanP2 = N3.frac (150836442137227361560992476503045377079326721) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G037082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082P08AtanP2_exact : (q11EdgeS005G037082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G037082P08AtanP2 := by
  have hBridge1 : q11EdgeS005G037082P08AtanP2 = N3.frac (150836442137227361560992476503045377079326721) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_85d0412063869fbc
  have hBridge2 : q11EdgeS005G037082P08AtanP1 = N3.frac (12281548849279042034689) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7d000604c7a0ac06
  have hBridge3 : q11EdgeS005G037082P08AtanDown = N3.frac (110822149633) (1099511627776) := by simp only [q11EdgeS005G037082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (110822149633 : Int) * (110822149633 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12281548849279042034689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G037082P08AtanDown * q11EdgeS005G037082P08AtanDown) = N3.frac (12281548849279042034689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G037082P08AtanDown ^ 2) = (q11EdgeS005G037082P08AtanDown * q11EdgeS005G037082P08AtanDown) := pow_two q11EdgeS005G037082P08AtanDown
  have hBridge10 : (q11EdgeS005G037082P08AtanDown ^ 2) = N3.frac (12281548849279042034689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12281548849279042034689 : Int) * (12281548849279042034689 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (150836442137227361560992476503045377079326721 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G037082P08AtanP1 * (q11EdgeS005G037082P08AtanDown ^ 2)) = N3.frac (150836442137227361560992476503045377079326721) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (150836442137227361560992476503045377079326721 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (150836442137227361560992476503045377079326721 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G037082P08AtanP1 * (q11EdgeS005G037082P08AtanDown ^ 2)) = q11EdgeS005G037082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G037082P08AtanDown ^ 2) 1 q11EdgeS005G037082P08AtanP1 q11EdgeS005G037082P08AtanP2 q11EdgeS005G037082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_1eca75e437dc1588 : q11EdgeS005G037082P08AtanP3 = N3.frac (1852505132359809510149935531816618903681006877517604701386046624769) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G037082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082P08AtanP3_exact : (q11EdgeS005G037082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G037082P08AtanP3 := by
  have hBridge1 : q11EdgeS005G037082P08AtanP3 = N3.frac (1852505132359809510149935531816618903681006877517604701386046624769) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1eca75e437dc1588
  have hBridge2 : q11EdgeS005G037082P08AtanP2 = N3.frac (150836442137227361560992476503045377079326721) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_85d0412063869fbc
  have hBridge3 : q11EdgeS005G037082P08AtanDown = N3.frac (110822149633) (1099511627776) := by simp only [q11EdgeS005G037082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (110822149633 : Int) * (110822149633 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12281548849279042034689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G037082P08AtanDown * q11EdgeS005G037082P08AtanDown) = N3.frac (12281548849279042034689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G037082P08AtanDown ^ 2) = (q11EdgeS005G037082P08AtanDown * q11EdgeS005G037082P08AtanDown) := pow_two q11EdgeS005G037082P08AtanDown
  have hBridge10 : (q11EdgeS005G037082P08AtanDown ^ 2) = N3.frac (12281548849279042034689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (150836442137227361560992476503045377079326721 : Int) * (12281548849279042034689 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1852505132359809510149935531816618903681006877517604701386046624769 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G037082P08AtanP2 * (q11EdgeS005G037082P08AtanDown ^ 2)) = N3.frac (1852505132359809510149935531816618903681006877517604701386046624769) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1852505132359809510149935531816618903681006877517604701386046624769 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1852505132359809510149935531816618903681006877517604701386046624769 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G037082P08AtanP2 * (q11EdgeS005G037082P08AtanDown ^ 2)) = q11EdgeS005G037082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G037082P08AtanDown ^ 2) 2 q11EdgeS005G037082P08AtanP2 q11EdgeS005G037082P08AtanP3 q11EdgeS005G037082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_6e7d098543838049 : q11EdgeS005G037082P08AtanP4 = N3.frac (22751632276617137944646691049967289183835398515045070668451504654384401549530362664611841) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G037082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082P08AtanP4_exact : (q11EdgeS005G037082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G037082P08AtanP4 := by
  have hBridge1 : q11EdgeS005G037082P08AtanP4 = N3.frac (22751632276617137944646691049967289183835398515045070668451504654384401549530362664611841) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6e7d098543838049
  have hBridge2 : q11EdgeS005G037082P08AtanP3 = N3.frac (1852505132359809510149935531816618903681006877517604701386046624769) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1eca75e437dc1588
  have hBridge3 : q11EdgeS005G037082P08AtanDown = N3.frac (110822149633) (1099511627776) := by simp only [q11EdgeS005G037082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (110822149633 : Int) * (110822149633 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12281548849279042034689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G037082P08AtanDown * q11EdgeS005G037082P08AtanDown) = N3.frac (12281548849279042034689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G037082P08AtanDown ^ 2) = (q11EdgeS005G037082P08AtanDown * q11EdgeS005G037082P08AtanDown) := pow_two q11EdgeS005G037082P08AtanDown
  have hBridge10 : (q11EdgeS005G037082P08AtanDown ^ 2) = N3.frac (12281548849279042034689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1852505132359809510149935531816618903681006877517604701386046624769 : Int) * (12281548849279042034689 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (22751632276617137944646691049967289183835398515045070668451504654384401549530362664611841 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G037082P08AtanP3 * (q11EdgeS005G037082P08AtanDown ^ 2)) = N3.frac (22751632276617137944646691049967289183835398515045070668451504654384401549530362664611841) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (22751632276617137944646691049967289183835398515045070668451504654384401549530362664611841 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (22751632276617137944646691049967289183835398515045070668451504654384401549530362664611841 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G037082P08AtanP3 * (q11EdgeS005G037082P08AtanDown ^ 2)) = q11EdgeS005G037082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G037082P08AtanDown ^ 2) 3 q11EdgeS005G037082P08AtanP3 q11EdgeS005G037082P08AtanP4 q11EdgeS005G037082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_4e0d160fc09271ed : q11EdgeS005G037082P08AtanP5 = N3.frac (279425283206107121900712965626306362089197826178659188621745583298237390833871419207240685675638376809042152449) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G037082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082P08AtanP5_exact : (q11EdgeS005G037082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G037082P08AtanP5 := by
  have hBridge1 : q11EdgeS005G037082P08AtanP5 = N3.frac (279425283206107121900712965626306362089197826178659188621745583298237390833871419207240685675638376809042152449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4e0d160fc09271ed
  have hBridge2 : q11EdgeS005G037082P08AtanP4 = N3.frac (22751632276617137944646691049967289183835398515045070668451504654384401549530362664611841) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6e7d098543838049
  have hBridge3 : q11EdgeS005G037082P08AtanDown = N3.frac (110822149633) (1099511627776) := by simp only [q11EdgeS005G037082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (110822149633 : Int) * (110822149633 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12281548849279042034689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G037082P08AtanDown * q11EdgeS005G037082P08AtanDown) = N3.frac (12281548849279042034689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G037082P08AtanDown ^ 2) = (q11EdgeS005G037082P08AtanDown * q11EdgeS005G037082P08AtanDown) := pow_two q11EdgeS005G037082P08AtanDown
  have hBridge10 : (q11EdgeS005G037082P08AtanDown ^ 2) = N3.frac (12281548849279042034689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (22751632276617137944646691049967289183835398515045070668451504654384401549530362664611841 : Int) * (12281548849279042034689 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (279425283206107121900712965626306362089197826178659188621745583298237390833871419207240685675638376809042152449 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G037082P08AtanP4 * (q11EdgeS005G037082P08AtanDown ^ 2)) = N3.frac (279425283206107121900712965626306362089197826178659188621745583298237390833871419207240685675638376809042152449) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (279425283206107121900712965626306362089197826178659188621745583298237390833871419207240685675638376809042152449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (279425283206107121900712965626306362089197826178659188621745583298237390833871419207240685675638376809042152449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G037082P08AtanP4 * (q11EdgeS005G037082P08AtanDown ^ 2)) = q11EdgeS005G037082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G037082P08AtanDown ^ 2) 4 q11EdgeS005G037082P08AtanP4 q11EdgeS005G037082P08AtanP5 q11EdgeS005G037082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_eb5de6533cc50e40 : q11EdgeS005G037082P08AtanP6 = N3.frac (3431775265419435352319786207913208164406092641938849160705402174550198776278935975824305334820199810331593569546266874633537084303361) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G037082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082P08AtanP6_exact : (q11EdgeS005G037082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G037082P08AtanP6 := by
  have hBridge1 : q11EdgeS005G037082P08AtanP6 = N3.frac (3431775265419435352319786207913208164406092641938849160705402174550198776278935975824305334820199810331593569546266874633537084303361) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_eb5de6533cc50e40
  have hBridge2 : q11EdgeS005G037082P08AtanP5 = N3.frac (279425283206107121900712965626306362089197826178659188621745583298237390833871419207240685675638376809042152449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4e0d160fc09271ed
  have hBridge3 : q11EdgeS005G037082P08AtanDown = N3.frac (110822149633) (1099511627776) := by simp only [q11EdgeS005G037082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (110822149633 : Int) * (110822149633 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12281548849279042034689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G037082P08AtanDown * q11EdgeS005G037082P08AtanDown) = N3.frac (12281548849279042034689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G037082P08AtanDown ^ 2) = (q11EdgeS005G037082P08AtanDown * q11EdgeS005G037082P08AtanDown) := pow_two q11EdgeS005G037082P08AtanDown
  have hBridge10 : (q11EdgeS005G037082P08AtanDown ^ 2) = N3.frac (12281548849279042034689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (279425283206107121900712965626306362089197826178659188621745583298237390833871419207240685675638376809042152449 : Int) * (12281548849279042034689 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (3431775265419435352319786207913208164406092641938849160705402174550198776278935975824305334820199810331593569546266874633537084303361 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G037082P08AtanP5 * (q11EdgeS005G037082P08AtanDown ^ 2)) = N3.frac (3431775265419435352319786207913208164406092641938849160705402174550198776278935975824305334820199810331593569546266874633537084303361) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3431775265419435352319786207913208164406092641938849160705402174550198776278935975824305334820199810331593569546266874633537084303361 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (3431775265419435352319786207913208164406092641938849160705402174550198776278935975824305334820199810331593569546266874633537084303361 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G037082P08AtanP5 * (q11EdgeS005G037082P08AtanDown ^ 2)) = q11EdgeS005G037082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G037082P08AtanDown ^ 2) 5 q11EdgeS005G037082P08AtanP5 q11EdgeS005G037082P08AtanP6 q11EdgeS005G037082P08AtanP5_exact hBridge19
def q11EdgeS005G037082P08AtanSeries : QI := ⟨((1194712719587325744898122305084419348231911668960827238909692895050091767763938397447946029540685104344542235802417978785903816141914866226152106252864394008979 : Rat) / (3465 * 2 ^ 520)), ((1194712719598345341687579526383001935956694489865849140904408460511677202634215907353176126390883171014102828539050123390520056787779556573777861757263477040749 : Rat) / (3465 * 2 ^ 520))⟩
def q11EdgeS005G037082P08AtanShifted : QI := ⟨((1194712719587325744898122305084419348231911668960827238909692895050091767763938397447946029540685104344542235802417978785903816141914866226152106252864394008979 : Rat) / (3465 * 2 ^ 520)), ((1194712719598345341687579526383001935956694489865849140904408460511677202634215907353176126390883171014102828539050123390520056787779556573777861757263477040749 : Rat) / (3465 * 2 ^ 520))⟩
def q11EdgeS005G037082P08AtanPositive : QI := ⟨((333541478329942337691226110717108587641048931789044305936197255095084055998023063080517587308255840553198006885187584010148040126005181798607577170178422539303488264715557639 : Rat) / (66089630126953125 * 2 ^ 520)), ((333541478330152519821065503017322668344418330603761874729290212567867656194463894257664973185414582737285231189841934189574368211776616454376397450738851701496718369544807673 : Rat) / (66089630126953125 * 2 ^ 520))⟩
def q11EdgeS005G037082P08AtanValue : QI := ⟨((-1616659688425 : Rat) / 1099511627776), ((-1616659688423 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_d1bc6cd06d0d1b20 : q11EdgeS005G037082P08AtanSeries.lo = N3.frac (1194712719587325744898122305084419348231911668960827238909692895050091767763938397447946029540685104344542235802417978785903816141914866226152106252864394008979) (((3465 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G037082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_046d86418f295860 : q11EdgeS005G037082P08AtanSeries.hi = N3.frac (1194712719598345341687579526383001935956694489865849140904408460511677202634215907353176126390883171014102828539050123390520056787779556573777861757263477040749) (((3465 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G037082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082P08AtanSeries_exact : atser q11EdgeS005G037082P08AtanRatio = q11EdgeS005G037082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G037082P08AtanRatio q11EdgeS005G037082P08AtanDown q11EdgeS005G037082P08AtanUp q11EdgeS005G037082P08AtanH0 q11EdgeS005G037082P08AtanP6 q11EdgeS005G037082P08AtanSeries
    q11EdgeS005G037082P08AtanDown_exact q11EdgeS005G037082P08AtanUp_exact q11EdgeS005G037082P08AtanH0_exact q11EdgeS005G037082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G037082P08AtanDown = N3.frac (110822149633) (1099511627776) := by simp only [q11EdgeS005G037082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G037082P08AtanUp = N3.frac (55411074817) (549755813888) := by simp only [q11EdgeS005G037082P08AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G037082P08AtanH0 = N3.frac (8917379806166005026262297809233698869267146846274641541348454694710549013635364120241733208651002446654904780743807666961093) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_489d906bfdcc5cab
  have hBridge7 : q11EdgeS005G037082P08AtanP6 = N3.frac (3431775265419435352319786207913208164406092641938849160705402174550198776278935975824305334820199810331593569546266874633537084303361) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_eb5de6533cc50e40
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1099511627776 ≤ (110822149633 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G037082P08AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (110822149633 : Int) * (8917379806166005026262297809233698869267146846274641541348454694710549013635364120241733208651002446654904780743807666961093 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (988243199213221545058270462521305065155986652848832373508756202770533796412678879833868761780386603218638957924957310306134878835228869 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G037082P08AtanDown * q11EdgeS005G037082P08AtanH0) = N3.frac (988243199213221545058270462521305065155986652848832373508756202770533796412678879833868761780386603218638957924957310306134878835228869) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (110822149633 : Int) * (3431775265419435352319786207913208164406092641938849160705402174550198776278935975824305334820199810331593569546266874633537084303361 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (380316711971140955121153420799927203872889263341807432923510543619445713254677733658828036333724348531526081911596979497189098796721608306816513 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G037082P08AtanDown * q11EdgeS005G037082P08AtanP6) = N3.frac (380316711971140955121153420799927203872889263341807432923510543619445713254677733658828036333724348531526081911596979497189098796721608306816513) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (380316711971140955121153420799927203872889263341807432923510543619445713254677733658828036333724348531526081911596979497189098796721608306816513 : Int) * 1 * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (29255131690087765778550263138455938759453020257062110224885426432265054865744441050679079717978796040886621685507459961322238368978585254370501 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G037082P08AtanDown * q11EdgeS005G037082P08AtanP6) / (13 : Rat)) = N3.frac (29255131690087765778550263138455938759453020257062110224885426432265054865744441050679079717978796040886621685507459961322238368978585254370501) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : ((988243199213221545058270462521305065155986652848832373508756202770533796412678879833868761780386603218638957924957310306134878835228869 : Int) * ((1 * 2 ^ 520 : Nat) : Int) - (29255131690087765778550263138455938759453020257062110224885426432265054865744441050679079717978796040886621685507459961322238368978585254370501 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (1194712719587325744898122305084419348231911668960827238909692895050091767763938397447946029540685104344542235802417978785903816141914866226152106252864394008979 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G037082P08AtanDown * q11EdgeS005G037082P08AtanH0) - ((q11EdgeS005G037082P08AtanDown * q11EdgeS005G037082P08AtanP6) / (13 : Rat))) = N3.frac (1194712719587325744898122305084419348231911668960827238909692895050091767763938397447946029540685104344542235802417978785903816141914866226152106252864394008979) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt37 : ((988243199213221545058270462521305065155986652848832373508756202770533796412678879833868761780386603218638957924957310306134878835228869 : Int) * ((1 * 2 ^ 520 : Nat) : Int) + (29255131690087765778550263138455938759453020257062110224885426432265054865744441050679079717978796040886621685507459961322238368978585254370501 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (1194712719587528482960734613301264701555461168616430248340074335473950223769113994278165638517166310366987828858981323074184382839446829338049127848677181580909 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G037082P08AtanDown * q11EdgeS005G037082P08AtanH0) + ((q11EdgeS005G037082P08AtanDown * q11EdgeS005G037082P08AtanP6) / (13 : Rat))) = N3.frac (1194712719587528482960734613301264701555461168616430248340074335473950223769113994278165638517166310366987828858981323074184382839446829338049127848677181580909) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((55411074817 : Int) * 1099511627776 - (110822149633 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge43 : (q11EdgeS005G037082P08AtanUp - q11EdgeS005G037082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt47 : ((1194712719587528482960734613301264701555461168616430248340074335473950223769113994278165638517166310366987828858981323074184382839446829338049127848677181580909 : Int) * 1099511627776 + (1 : Int) * ((3465 * 2 ^ 520 : Nat) : Int)) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (1194712719598345341687579526383001935956694489865849140904408460511677202634215907353176126390883171014102828539050123390520056787779556573777861757263477040749 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G037082P08AtanDown * q11EdgeS005G037082P08AtanH0) + ((q11EdgeS005G037082P08AtanDown * q11EdgeS005G037082P08AtanP6) / (13 : Rat))) + (q11EdgeS005G037082P08AtanUp - q11EdgeS005G037082P08AtanDown)) = N3.frac (1194712719598345341687579526383001935956694489865849140904408460511677202634215907353176126390883171014102828539050123390520056787779556573777861757263477040749) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G037082P08AtanSeries.lo = N3.frac (1194712719587325744898122305084419348231911668960827238909692895050091767763938397447946029540685104344542235802417978785903816141914866226152106252864394008979) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d1bc6cd06d0d1b20
  have hBridge52 : q11EdgeS005G037082P08AtanSeries.hi = N3.frac (1194712719598345341687579526383001935956694489865849140904408460511677202634215907353176126390883171014102828539050123390520056787779556573777861757263477040749) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_046d86418f295860
  have hInt53 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt54 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt55 : (1194712719587325744898122305084419348231911668960827238909692895050091767763938397447946029540685104344542235802417978785903816141914866226152106252864394008979 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) = (1194712719587325744898122305084419348231911668960827238909692895050091767763938397447946029540685104344542235802417978785903816141914866226152106252864394008979 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G037082P08AtanDown * q11EdgeS005G037082P08AtanH0) - ((q11EdgeS005G037082P08AtanDown * q11EdgeS005G037082P08AtanP6) / (13 : Rat))) = q11EdgeS005G037082P08AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt58 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt59 : (1194712719598345341687579526383001935956694489865849140904408460511677202634215907353176126390883171014102828539050123390520056787779556573777861757263477040749 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) = (1194712719598345341687579526383001935956694489865849140904408460511677202634215907353176126390883171014102828539050123390520056787779556573777861757263477040749 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G037082P08AtanDown * q11EdgeS005G037082P08AtanH0) + ((q11EdgeS005G037082P08AtanDown * q11EdgeS005G037082P08AtanP6) / (13 : Rat))) + (q11EdgeS005G037082P08AtanUp - q11EdgeS005G037082P08AtanDown)) = q11EdgeS005G037082P08AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_97a099e0c0085ec5 : q11EdgeS005G037082P08AtanShifted.lo = N3.frac (1194712719587325744898122305084419348231911668960827238909692895050091767763938397447946029540685104344542235802417978785903816141914866226152106252864394008979) (((3465 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G037082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_cc834e50f9af018e : q11EdgeS005G037082P08AtanShifted.hi = N3.frac (1194712719598345341687579526383001935956694489865849140904408460511677202634215907353176126390883171014102828539050123390520056787779556573777861757263477040749) (((3465 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G037082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082P08AtanShifted_exact : atanS q11EdgeS005G037082P08AtanReduced = q11EdgeS005G037082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G037082P08AtanReduced q11EdgeS005G037082P08AtanRatio q11EdgeS005G037082P08AtanIndex q11EdgeS005G037082P08AtanSeries q11EdgeS005G037082P08AtanShifted
    q11EdgeS005G037082P08AtanIndex_exact q11EdgeS005G037082P08AtanRatio_exact q11EdgeS005G037082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G037082P08AtanSeries.lo = N3.frac (1194712719587325744898122305084419348231911668960827238909692895050091767763938397447946029540685104344542235802417978785903816141914866226152106252864394008979) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d1bc6cd06d0d1b20
  have hBridge5 : q11EdgeS005G037082P08AtanSeries.hi = N3.frac (1194712719598345341687579526383001935956694489865849140904408460511677202634215907353176126390883171014102828539050123390520056787779556573777861757263477040749) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_046d86418f295860
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt8 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt9 : ((0 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) + (1194712719587325744898122305084419348231911668960827238909692895050091767763938397447946029540685104344542235802417978785903816141914866226152106252864394008979 : Int) * 1) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (1194712719587325744898122305084419348231911668960827238909692895050091767763938397447946029540685104344542235802417978785903816141914866226152106252864394008979 : Int) * 1 * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS005G037082P08AtanSeries.lo) = N3.frac (1194712719587325744898122305084419348231911668960827238909692895050091767763938397447946029540685104344542235802417978785903816141914866226152106252864394008979) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt13 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : ((0 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) + (1194712719598345341687579526383001935956694489865849140904408460511677202634215907353176126390883171014102828539050123390520056787779556573777861757263477040749 : Int) * 1) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (1194712719598345341687579526383001935956694489865849140904408460511677202634215907353176126390883171014102828539050123390520056787779556573777861757263477040749 : Int) * 1 * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS005G037082P08AtanSeries.hi) = N3.frac (1194712719598345341687579526383001935956694489865849140904408460511677202634215907353176126390883171014102828539050123390520056787779556573777861757263477040749) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS005G037082P08AtanShifted.lo = N3.frac (1194712719587325744898122305084419348231911668960827238909692895050091767763938397447946029540685104344542235802417978785903816141914866226152106252864394008979) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_97a099e0c0085ec5
  have hBridge17 : q11EdgeS005G037082P08AtanShifted.hi = N3.frac (1194712719598345341687579526383001935956694489865849140904408460511677202634215907353176126390883171014102828539050123390520056787779556573777861757263477040749) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cc834e50f9af018e
  have hInt18 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt19 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt20 : (1194712719587325744898122305084419348231911668960827238909692895050091767763938397447946029540685104344542235802417978785903816141914866226152106252864394008979 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) = (1194712719587325744898122305084419348231911668960827238909692895050091767763938397447946029540685104344542235802417978785903816141914866226152106252864394008979 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS005G037082P08AtanSeries.lo) = q11EdgeS005G037082P08AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt24 : (1194712719598345341687579526383001935956694489865849140904408460511677202634215907353176126390883171014102828539050123390520056787779556573777861757263477040749 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) = (1194712719598345341687579526383001935956694489865849140904408460511677202634215907353176126390883171014102828539050123390520056787779556573777861757263477040749 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS005G037082P08AtanSeries.hi) = q11EdgeS005G037082P08AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS005G037082P08AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_dac22d1f281eee43 : q11EdgeS005G037082P08AtanPositive.lo = N3.frac (333541478329942337691226110717108587641048931789044305936197255095084055998023063080517587308255840553198006885187584010148040126005181798607577170178422539303488264715557639) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G037082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f145fd7a4b57ca17 : q11EdgeS005G037082P08AtanPositive.hi = N3.frac (333541478330152519821065503017322668344418330603761874729290212567867656194463894257664973185414582737285231189841934189574368211776616454376397450738851701496718369544807673) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G037082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082P08AtanPositive_exact : atanP q11EdgeS005G037082P08AtanMagnitude = q11EdgeS005G037082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G037082P08AtanMagnitude q11EdgeS005G037082P08AtanReduced q11EdgeS005G037082P08AtanShifted q11EdgeS005G037082P08AtanPositive
    q11EdgeS005G037082P08AtanReduced_exact q11EdgeS005G037082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G037082P08AtanMagnitude = N3.frac (1155668661185908396601) (116482338213750000000) := by simp only [q11EdgeS005G037082P08AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (116482338213750000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 116482338213750000000 < (1155668661185908396601 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G037082P08AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G037082P08AtanShifted.lo = N3.frac (1194712719587325744898122305084419348231911668960827238909692895050091767763938397447946029540685104344542235802417978785903816141914866226152106252864394008979) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_97a099e0c0085ec5
  have hBridge24 : q11EdgeS005G037082P08AtanShifted.hi = N3.frac (1194712719598345341687579526383001935956694489865849140904408460511677202634215907353176126390883171014102828539050123390520056787779556573777861757263477040749) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cc834e50f9af018e
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt33 : ((157079632679489661923 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) - (1194712719598345341687579526383001935956694489865849140904408460511677202634215907353176126390883171014102828539050123390520056787779556573777861757263477040749 : Int) * 100000000000000000000) * (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) = (333541478329942337691226110717108587641048931789044305936197255095084055998023063080517587308255840553198006885187584010148040126005181798607577170178422539303488264715557639 : Int) * 100000000000000000000 * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G037082P08AtanShifted.hi) = N3.frac (333541478329942337691226110717108587641048931789044305936197255095084055998023063080517587308255840553198006885187584010148040126005181798607577170178422539303488264715557639) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt42 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt43 : ((314159265358979323847 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) - (1194712719587325744898122305084419348231911668960827238909692895050091767763938397447946029540685104344542235802417978785903816141914866226152106252864394008979 : Int) * 200000000000000000000) * (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) = (333541478330152519821065503017322668344418330603761874729290212567867656194463894257664973185414582737285231189841934189574368211776616454376397450738851701496718369544807673 : Int) * 200000000000000000000 * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G037082P08AtanShifted.lo) = N3.frac (333541478330152519821065503017322668344418330603761874729290212567867656194463894257664973185414582737285231189841934189574368211776616454376397450738851701496718369544807673) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G037082P08AtanPositive.lo = N3.frac (333541478329942337691226110717108587641048931789044305936197255095084055998023063080517587308255840553198006885187584010148040126005181798607577170178422539303488264715557639) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dac22d1f281eee43
  have hBridge46 : q11EdgeS005G037082P08AtanPositive.hi = N3.frac (333541478330152519821065503017322668344418330603761874729290212567867656194463894257664973185414582737285231189841934189574368211776616454376397450738851701496718369544807673) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f145fd7a4b57ca17
  have hInt47 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt48 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt49 : (333541478329942337691226110717108587641048931789044305936197255095084055998023063080517587308255840553198006885187584010148040126005181798607577170178422539303488264715557639 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) = (333541478329942337691226110717108587641048931789044305936197255095084055998023063080517587308255840553198006885187584010148040126005181798607577170178422539303488264715557639 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G037082P08AtanShifted.hi) = q11EdgeS005G037082P08AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt52 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt53 : (333541478330152519821065503017322668344418330603761874729290212567867656194463894257664973185414582737285231189841934189574368211776616454376397450738851701496718369544807673 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) = (333541478330152519821065503017322668344418330603761874729290212567867656194463894257664973185414582737285231189841934189574368211776616454376397450738851701496718369544807673 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G037082P08AtanShifted.lo) = q11EdgeS005G037082P08AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G037082P08AtanValue_exact : atanI q11EdgeS005G037082P08AtanArgument = q11EdgeS005G037082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G037082P08AtanArgument q11EdgeS005G037082P08AtanMagnitude q11EdgeS005G037082P08AtanPositive q11EdgeS005G037082P08AtanValue
    q11EdgeS005G037082P08AtanMagnitude_exact q11EdgeS005G037082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G037082P08AtanArgument = N3.frac (-1155668661185908396601) (116482338213750000000) := by simp only [q11EdgeS005G037082P08AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (116482338213750000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-1155668661185908396601 : Int) * 1 < (0 : Int) * 116482338213750000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G037082P08AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G037082P08AtanPositive.lo = N3.frac (333541478329942337691226110717108587641048931789044305936197255095084055998023063080517587308255840553198006885187584010148040126005181798607577170178422539303488264715557639) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dac22d1f281eee43
  have hBridge10 : q11EdgeS005G037082P08AtanPositive.hi = N3.frac (333541478330152519821065503017322668344418330603761874729290212567867656194463894257664973185414582737285231189841934189574368211776616454376397450738851701496718369544807673) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f145fd7a4b57ca17
  have hBridge11 : (-q11EdgeS005G037082P08AtanPositive.hi) = N3.frac (-333541478330152519821065503017322668344418330603761874729290212567867656194463894257664973185414582737285231189841934189574368211776616454376397450738851701496718369544807673) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (333541478330152519821065503017322668344418330603761874729290212567867656194463894257664973185414582737285231189841934189574368211776616454376397450738851701496718369544807673) (((66089630126953125 * 2 ^ 520 : Nat) : Int)))
  have hInt12 : 0 < ((66089630126953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt13 : (-1616659688425 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) ≤ (-333541478330152519821065503017322668344418330603761874729290212567867656194463894257664973185414582737285231189841934189574368211776616454376397450738851701496718369544807673 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 51148170415987862524570689185016317087743177490239598761064522151737117094976354582322112258039568710495817655799776115585076935127647694448592464250969979547811290915274752 rfl
  have hInt14 : (-333541478330152519821065503017322668344418330603761874729290212567867656194463894257664973185414582737285231189841934189574368211776616454376397450738851701496718369544807673 : Int) * 1099511627776 < ((-1616659688425 : Int)+1) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 175697798711214769067343356805136304160870116300544791150127569657324954995867592071088505140145589380060629554240136805353678943502210044147074497692786820452188709084725247 rfl
  have hBridge15 : (rdn (-q11EdgeS005G037082P08AtanPositive.hi)) = N3.frac (-1616659688425) 1099511627776 := root129_rdn_cert (-1616659688425 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G037082P08AtanPositive.lo) = N3.frac (-333541478329942337691226110717108587641048931789044305936197255095084055998023063080517587308255840553198006885187584010148040126005181798607577170178422539303488264715557639) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (333541478329942337691226110717108587641048931789044305936197255095084055998023063080517587308255840553198006885187584010148040126005181798607577170178422539303488264715557639) (((66089630126953125 * 2 ^ 520 : Nat) : Int)))
  have hInt17 : 0 < ((66089630126953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt18 : ((-1616659688423 : Int)-1) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) < (-333541478329942337691226110717108587641048931789044305936197255095084055998023063080517587308255840553198006885187584010148040126005181798607577170178422539303488264715557639 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 55399896997922040387681390631982394435768973098352625432111900128926694259864865986913691634315850596073669266319522651822584103691605382051403158525563987683634711558619135 rfl
  have hInt19 : (-333541478329942337691226110717108587641048931789044305936197255095084055998023063080517587308255840553198006885187584010148040126005181798607577170178422539303488264715557639 : Int) * 1099511627776 ≤ (-1616659688423 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 171446072129280591204232655358170226812844320692431764479080191680135377830979080666496925763869307494482777943720390269116171774938252356544263803418192812316365288441380864 rfl
  have hBridge20 : (rup (-q11EdgeS005G037082P08AtanPositive.lo)) = N3.frac (-1616659688423) 1099511627776 := root129_rup_cert (-1616659688423 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G037082P08AtanValue.lo = N3.frac (-1616659688425) (1099511627776) := by simp only [q11EdgeS005G037082P08AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G037082P08AtanValue.hi = N3.frac (-1616659688423) (1099511627776) := by simp only [q11EdgeS005G037082P08AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-1616659688425 : Int) * 1099511627776 = (-1616659688425 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G037082P08AtanPositive.hi)) = q11EdgeS005G037082P08AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-1616659688423 : Int) * 1099511627776 = (-1616659688423 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G037082P08AtanPositive.lo)) = q11EdgeS005G037082P08AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G037082P08 : EV := ⟨⟨((790508126033 : Rat) / 1099511627776), ((790508126035 : Rat) / 1099511627776)⟩, ⟨((736188051137 : Rat) / 2199023255552), ((736188051139 : Rat) / 2199023255552)⟩, ⟨((-1616659688425 : Rat) / 1099511627776), ((-1616659688423 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G037082P08AtU_exact : edge q11EdgeS005G037082P08U q11EdgeS005G037082Y = q11EdgeS005G037082P08 := by
  refine q11Edge082_exact q11EdgeS005G037082P08U q11EdgeS005G037082Y q11EdgeS005G037082P08LogArgument q11EdgeS005G037082P08AtanArgument q11EdgeS005G037082P08LogValue q11EdgeS005G037082P08AtanValue q11EdgeS005G037082P08
    q11EdgeS005G037082P08LogArgument_exact q11EdgeS005G037082P08AtanArgument_exact q11EdgeS005G037082P08LogValue_exact q11EdgeS005G037082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G037082P08U = N3.frac (-1155668661185908396601) (831065587905948005000) := by simp only [q11EdgeS005G037082P08U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (-1155668661185908396601 : Int) * 1 < (0 : Int) * 831065587905948005000 := by decide +kernel
  have hBridge19 : q11EdgeS005G037082P08U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (166213117581189601 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 166213117581189601 ≤ (23296467642750000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G037082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G037082P08LogValue.lo = N3.frac (736188051137) (1099511627776) := by simp only [q11EdgeS005G037082P08LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G037082P08LogValue.hi = N3.frac (736188051139) (1099511627776) := by simp only [q11EdgeS005G037082P08LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (736188051137 : Int) * (2199023255552 : Int) = (736188051137 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082P08LogValue.lo) = N3.frac (736188051137) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (736188051139 : Int) * (2199023255552 : Int) = (736188051139 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082P08LogValue.hi) = N3.frac (736188051139) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G037082P08AtanValue.lo = N3.frac (-1616659688425) (1099511627776) := by simp only [q11EdgeS005G037082P08AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G037082P08AtanValue.hi = N3.frac (-1616659688423) (1099511627776) := by simp only [q11EdgeS005G037082P08AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((736188051139 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1462835204413 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082P08LogValue.hi) - (1 : Rat)) = N3.frac (-1462835204413) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (831065587905948005000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (1827532554694174620339939573760000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-1155668661185908396601 : Int) * (-1462835204413 : Int) * (1827532554694174620339939573760000 : Int) = (1690552802219586348336916909400213 : Int) * 831065587905948005000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G037082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082P08LogValue.hi) - (1 : Rat))) = N3.frac (1690552802219586348336916909400213) (1827532554694174620339939573760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (166213117581189601 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (11422078466838591377124622336 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (23296467642750000 : Int) * (-1616659688425 : Int) * (11422078466838591377124622336 : Int) = (-2353903757545706825635546875 : Int) * 166213117581189601 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G037082Y * q11EdgeS005G037082P08AtanValue.lo) = N3.frac (-2353903757545706825635546875) (11422078466838591377124622336) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1827532554694174620339939573760000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (11422078466838591377124622336 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (140579427284167278487687659520000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((1690552802219586348336916909400213 : Int) * 11422078466838591377124622336 + (-2353903757545706825635546875 : Int) * 1827532554694174620339939573760000) * (140579427284167278487687659520000 : Int) = (101071400077867173556556108415401 : Int) * 1827532554694174620339939573760000 * 11422078466838591377124622336 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G037082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS005G037082Y * q11EdgeS005G037082P08AtanValue.lo)) = N3.frac (101071400077867173556556108415401) (140579427284167278487687659520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((736188051137 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1462835204415 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082P08LogValue.lo) - (1 : Rat)) = N3.frac (-1462835204415) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (831065587905948005000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (28115885456833455697537531904000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-1155668661185908396601 : Int) * (-1462835204415 : Int) * (28115885456833455697537531904000 : Int) = (26008504649567656702450595787591 : Int) * 831065587905948005000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G037082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082P08LogValue.lo) - (1 : Rat))) = N3.frac (26008504649567656702450595787591) (28115885456833455697537531904000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (166213117581189601 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (878621420526045490548047872 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (23296467642750000 : Int) * (-1616659688423 : Int) * (878621420526045490548047872 : Int) = (-181069519810984212860015625 : Int) * 166213117581189601 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G037082Y * q11EdgeS005G037082P08AtanValue.hi) = N3.frac (-181069519810984212860015625) (878621420526045490548047872) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (28115885456833455697537531904000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (878621420526045490548047872 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (28115885456833455697537531904000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((26008504649567656702450595787591 : Int) * 878621420526045490548047872 + (-181069519810984212860015625 : Int) * 28115885456833455697537531904000) * (28115885456833455697537531904000 : Int) = (20214280015616161890930095787591 : Int) * 28115885456833455697537531904000 * 878621420526045490548047872 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G037082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS005G037082Y * q11EdgeS005G037082P08AtanValue.hi)) = N3.frac (20214280015616161890930095787591) (28115885456833455697537531904000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (140579427284167278487687659520000 : Nat) := by decide +kernel
  have hInt79 : (790508126033 : Int) * 140579427284167278487687659520000 ≤ (101071400077867173556556108415401 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (101071400077867173556556108415401 : Int) * 1099511627776 < ((790508126033 : Int)+1) * 140579427284167278487687659520000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G037082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS005G037082Y * q11EdgeS005G037082P08AtanValue.lo))) = N3.frac (790508126033) 1099511627776 := root129_rdn_cert (790508126033 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (28115885456833455697537531904000 : Nat) := by decide +kernel
  have hInt83 : ((790508126035 : Int)-1) * 28115885456833455697537531904000 < (20214280015616161890930095787591 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (20214280015616161890930095787591 : Int) * 1099511627776 ≤ (790508126035 : Int) * 28115885456833455697537531904000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G037082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS005G037082Y * q11EdgeS005G037082P08AtanValue.hi))) = N3.frac (790508126035) 1099511627776 := root129_rup_cert (790508126035 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G037082P08.g.lo = N3.frac (790508126033) (1099511627776) := by simp only [q11EdgeS005G037082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (790508126033 : Int) * 1099511627776 = (790508126033 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G037082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS005G037082Y * q11EdgeS005G037082P08AtanValue.lo))) = q11EdgeS005G037082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G037082P08.g.hi = N3.frac (790508126035) (1099511627776) := by simp only [q11EdgeS005G037082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (790508126035 : Int) * 1099511627776 = (790508126035 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G037082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS005G037082Y * q11EdgeS005G037082P08AtanValue.hi))) = q11EdgeS005G037082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G037082P08.l.lo = N3.frac (736188051137) (2199023255552) := by simp only [q11EdgeS005G037082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (736188051137 : Int) * 2199023255552 = (736188051137 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082P08LogValue.lo) = q11EdgeS005G037082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G037082P08.l.hi = N3.frac (736188051139) (2199023255552) := by simp only [q11EdgeS005G037082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (736188051139 : Int) * 2199023255552 = (736188051139 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082P08LogValue.hi) = q11EdgeS005G037082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G037082P08.a.lo = N3.frac (-1616659688425) (1099511627776) := by simp only [q11EdgeS005G037082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-1616659688425 : Int) * 1099511627776 = (-1616659688425 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G037082P08AtanValue.lo = q11EdgeS005G037082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G037082P08.a.hi = N3.frac (-1616659688423) (1099511627776) := by simp only [q11EdgeS005G037082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-1616659688423 : Int) * 1099511627776 = (-1616659688423 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G037082P08AtanValue.hi = q11EdgeS005G037082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G037082P08_exact : edge (q11EdgeS005G037082X - pinnedEdge 8) q11EdgeS005G037082Y = q11EdgeS005G037082P08 := by
  rw [q11EdgeS005G037082P08U_exact]
  exact q11EdgeS005G037082P08AtU_exact

end Li2Lean.P0.Q11Data
end
